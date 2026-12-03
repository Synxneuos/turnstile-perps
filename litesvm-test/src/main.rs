//! End-to-end test of `perps_kernel.so` — the Lean program compiled by lean-svm —
//! running in LiteSVM with Pyth-format price accounts and a moving clock.
//!
//! 1. Scenarios: open/close with gain and loss, liquidation, admin ops, and every
//!    rejection path we care about (wrong signer, stale/wrong oracle, margin, OI cap...).
//! 2. Fuzz: thousands of random operations with a random price walk; after EVERY
//!    transaction (accepted or rejected) the on-chain state must satisfy the
//!    invariants proven in Lean:  lamports = base + V,  V = Csum + H + F,
//!    Csum = Σ position collateral,  oiL / oiS = Σ long / short notional.

use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
};

const SYSTEM: Address = address!("11111111111111111111111111111111");
const PYTH_RECEIVER: Address = address!("rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ");
const MSIZE: usize = 272;
const PSIZE: usize = 128;
const SOL: u64 = 1_000_000_000;
const FEED: [u8; 32] = [0xEF; 32];
const EXPO: i32 = -8;

struct Ctx {
    svm: LiteSVM,
    prog: Address,
    market: Address,
    oracle: Address,
    admin: Keypair,
    now: i64,
    price: i64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
struct M { v: u64, csum: u64, h: u64, f: u64, oil: u64, ois: u64, base: u64, price: u64 }
#[derive(Debug, Clone, Copy, PartialEq)]
struct P { c: u64, side: u64, q: u64, entry: u64 }

fn rd(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }

impl Ctx {
    fn new() -> Ctx {
        let path = std::env::var("SO").unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../build/perps_kernel.cert.so").to_string());
        let so = std::fs::read(&path)
            .expect("build/perps_kernel.so missing — compile with lean-svm first");
        let mut svm = LiteSVM::new();
        let prog = Address::new_unique();
        svm.add_program(prog, &so).unwrap();
        let admin = Keypair::new();
        svm.airdrop(&admin.pubkey(), 1_000 * SOL).unwrap();
        let mut c = Ctx { svm, prog, market: Address::new_unique(), oracle: Address::new_unique(), admin, now: 1_800_000_000, price: 70_00000000 };
        c.set_clock();
        c.write_oracle(c.price, c.now, 1, FEED, EXPO, PYTH_RECEIVER);
        let rent = c.svm.minimum_balance_for_rent_exemption(MSIZE);
        c.svm.set_account(c.market, Account { lamports: rent, data: vec![0; MSIZE], owner: prog, ..Default::default() }).unwrap();
        c
    }
    fn set_clock(&mut self) {
        let mut clk: Clock = self.svm.get_sysvar();
        clk.unix_timestamp = self.now;
        clk.slot += 1;
        self.svm.set_sysvar(&clk);
        self.svm.expire_blockhash();
    }
    fn write_oracle(&mut self, price: i64, publish: i64, level: u8, feed: [u8; 32], expo: i32, owner: Address) {
        let mut d = vec![0u8; 134];
        d[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
        d[40] = level;
        d[41..73].copy_from_slice(&feed);
        d[73..81].copy_from_slice(&price.to_le_bytes());
        d[81..89].copy_from_slice(&1000u64.to_le_bytes());
        d[89..93].copy_from_slice(&expo.to_le_bytes());
        d[93..101].copy_from_slice(&publish.to_le_bytes());
        self.svm.set_account(self.oracle, Account { lamports: 10_000_000, data: d, owner, ..Default::default() }).unwrap();
    }
    fn tick(&mut self, secs: i64, price: i64) {
        self.now += secs;
        self.price = price;
        self.set_clock();
        self.write_oracle(price, self.now, 1, FEED, EXPO, PYTH_RECEIVER);
    }
    fn send(&mut self, signers: &[&Keypair], ix: Instruction) -> Result<u64, String> {
        let bh = self.svm.latest_blockhash();
        let msg = Message::new(&[ix], Some(&signers[0].pubkey()));
        let tx = Transaction::new(&signers.to_vec(), msg, bh);
        let r = self.svm.send_transaction(tx);
        self.svm.expire_blockhash();
        match r {
            Ok(m) => Ok(m.compute_units_consumed),
            Err(e) => Err(format!("{:?} {:?}", e.err, e.meta.logs)),
        }
    }
    fn ix(&self, accts: Vec<AccountMeta>, data: Vec<u8>) -> Instruction {
        Instruction { program_id: self.prog, accounts: accts, data }
    }
    fn init_market(&mut self, im: u32, mm: u32, fee: u32, liq: u32, cap: u32, age: u32) -> Result<u64, String> {
        let mut d = vec![0u8];
        for x in [im, mm, fee, liq, cap, age] { d.extend_from_slice(&x.to_le_bytes()); }
        let ix = self.ix(vec![AccountMeta::new(self.market, false), AccountMeta::new_readonly(self.admin.pubkey(), true),
                              AccountMeta::new_readonly(self.oracle, false)], d);
        let a = self.admin.insecure_clone();
        self.send(&[&a], ix)
    }
    fn new_trader(&mut self, sol: u64) -> (Keypair, Address) {
        let k = Keypair::new();
        self.svm.airdrop(&k.pubkey(), sol * SOL).unwrap();
        let pos = Address::new_unique();
        let rent = self.svm.minimum_balance_for_rent_exemption(PSIZE);
        self.svm.set_account(pos, Account { lamports: rent, data: vec![0; PSIZE], owner: self.prog, ..Default::default() }).unwrap();
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new_readonly(k.pubkey(), true),
                              AccountMeta::new_readonly(self.market, false)], vec![1]);
        self.send(&[&k], ix).expect("init position");
        (k, pos)
    }
    fn deposit(&mut self, k: &Keypair, pos: Address, amt: u64) -> Result<u64, String> {
        let mut d = vec![2u8]; d.extend_from_slice(&amt.to_le_bytes());
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new(k.pubkey(), true),
                              AccountMeta::new(self.market, false), AccountMeta::new_readonly(SYSTEM, false)], d);
        self.send(&[k], ix)
    }
    fn withdraw(&mut self, k: &Keypair, pos: Address, amt: u64) -> Result<u64, String> {
        let mut d = vec![3u8]; d.extend_from_slice(&amt.to_le_bytes());
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new(k.pubkey(), true),
                              AccountMeta::new(self.market, false), AccountMeta::new_readonly(self.oracle, false)], d);
        self.send(&[k], ix)
    }
    fn open(&mut self, k: &Keypair, pos: Address, side: u8, q: u64) -> Result<u64, String> {
        let mut d = vec![4u8, side]; d.extend_from_slice(&q.to_le_bytes());
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new_readonly(k.pubkey(), true),
                              AccountMeta::new(self.market, false), AccountMeta::new_readonly(self.oracle, false)], d);
        self.send(&[k], ix)
    }
    fn close(&mut self, k: &Keypair, pos: Address) -> Result<u64, String> {
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new_readonly(k.pubkey(), true),
                              AccountMeta::new(self.market, false), AccountMeta::new_readonly(self.oracle, false)], vec![5]);
        self.send(&[k], ix)
    }
    fn liquidate(&mut self, liqr: &Keypair, pos: Address) -> Result<u64, String> {
        let ix = self.ix(vec![AccountMeta::new(pos, false), AccountMeta::new(liqr.pubkey(), true),
                              AccountMeta::new(self.market, false), AccountMeta::new_readonly(self.oracle, false)], vec![6]);
        self.send(&[liqr], ix)
    }
    fn admin_op(&mut self, tag: u8, amt: u64) -> Result<u64, String> {
        let mut d = vec![tag]; d.extend_from_slice(&amt.to_le_bytes());
        let mut accts = vec![AccountMeta::new(self.market, false), AccountMeta::new(self.admin.pubkey(), true)];
        if tag == 7 { accts.push(AccountMeta::new_readonly(SYSTEM, false)); }
        let ix = self.ix(accts, d);
        let a = self.admin.insecure_clone();
        self.send(&[&a], ix)
    }
    fn m(&self) -> M {
        let d = self.svm.get_account(&self.market).unwrap().data;
        M { v: rd(&d, 160), csum: rd(&d, 168), h: rd(&d, 176), f: rd(&d, 184), oil: rd(&d, 192), ois: rd(&d, 200),
            base: rd(&d, 256), price: rd(&d, 152) }
    }
    fn p(&self, pos: Address) -> P {
        let d = self.svm.get_account(&pos).unwrap().data;
        P { c: rd(&d, 72), side: rd(&d, 80), q: rd(&d, 88), entry: rd(&d, 96) }
    }
    fn lamports(&self, a: Address) -> u64 { self.svm.get_account(&a).map(|x| x.lamports).unwrap_or(0) }
    /// The invariants proven in Lean, checked on the real on-chain bytes.
    fn check(&self, positions: &[Address], ctx: &str) {
        let m = self.m();
        assert_eq!(self.lamports(self.market), m.base + m.v, "{ctx}: lamports != base + V  {m:?}");
        assert_eq!(m.v, m.csum + m.h + m.f, "{ctx}: V != Csum + H + F  {m:?}");
        let (mut c, mut l, mut s) = (0u64, 0u64, 0u64);
        for &p in positions {
            let x = self.p(p);
            c += x.c;
            if x.side == 1 { l += x.q } else { s += x.q }
            if x.side == 0 { assert_eq!(x.q, 0, "{ctx}: flat position with notional") }
        }
        assert_eq!(m.csum, c, "{ctx}: Csum != Σ C");
        assert_eq!(m.oil, l, "{ctx}: oiL != Σ long q");
        assert_eq!(m.ois, s, "{ctx}: oiS != Σ short q");
    }
}

/// Lean `Kernel.pnl`, for checking the on-chain result.
fn pnl(side: u64, q: u64, entry: u64, price: u64) -> (u64, u64) {
    if entry == 0 { return (0, 0) }
    let (q, e, p) = (q as u128, entry as u128, price as u128);
    if (side == 1 && e <= p) || (side == 2 && p <= e) {
        let d = if side == 1 { p - e } else { e - p };
        ((q * d / e) as u64, 0)
    } else {
        let d = if side == 1 { e - p } else { p - e };
        (0, ((q * d + e - 1) / e) as u64)
    }
}

fn expect_err(r: Result<u64, String>, what: &str) {
    assert!(r.is_err(), "expected rejection: {what}");
    println!("  [reject ok] {what}");
}

fn scenarios() {
    println!("== scenarios ==");
    let mut c = Ctx::new();
    // im 10%, mm 5%, fee 0.10%, liq 2%, OI cap 3x house pool, oracle max age 60 s
    let cu = c.init_market(1000, 500, 10, 200, 30000, 60).expect("init market");
    println!("  init market: {cu} CU");
    expect_err(c.init_market(1000, 500, 10, 200, 30000, 60), "market initialised twice");
    let (a, pa) = c.new_trader(100);
    let (b, pb) = c.new_trader(100);
    let (liqr, _) = c.new_trader(1);
    let all = [pa, pb];
    c.check(&all, "start");

    expect_err(c.open(&a, pa, 1, 10 * SOL), "trading before the house pool is funded (OI cap)");
    let cu = c.admin_op(7, 50 * SOL).expect("house deposit"); println!("  house deposit: {cu} CU");
    expect_err(c.admin_op(7, 0), "zero house deposit");
    let cu = c.deposit(&a, pa, 5 * SOL).expect("deposit"); println!("  deposit: {cu} CU");
    c.check(&all, "deposit");
    expect_err(c.deposit(&b, pa, SOL), "deposit into someone else's position");
    expect_err(c.withdraw(&a, pa, 6 * SOL), "withdraw more than collateral");

    // A: long 20 SOL notional at $70 (needs 2 SOL im + 0.02 fee)
    let cu = c.open(&a, pa, 1, 20 * SOL).expect("open long"); println!("  open: {cu} CU");
    c.check(&all, "open");
    let p = c.p(pa); assert_eq!((p.side, p.q, p.entry), (1, 20 * SOL, 70_00000000));
    assert_eq!(p.c, 5 * SOL - 20 * SOL / 1000);
    expect_err(c.open(&a, pa, 2, SOL), "open a second position on a non-flat account");
    expect_err(c.withdraw(&a, pa, 3 * SOL), "withdraw that breaks initial margin");
    expect_err(c.close(&b, pa), "close someone else's position");
    expect_err(c.open(&b, pb, 2, 400 * SOL), "position above the OI cap / margin");

    // stale oracle
    c.now += 120; c.set_clock();
    expect_err(c.close(&a, pa), "stale oracle (published 120 s ago, max age 60)");
    // wrong feed / partial verification / wrong owner / changed exponent
    c.write_oracle(77_00000000, c.now, 1, [1; 32], EXPO, PYTH_RECEIVER);
    expect_err(c.close(&a, pa), "oracle with the wrong feed id");
    c.write_oracle(77_00000000, c.now, 0, FEED, EXPO, PYTH_RECEIVER);
    expect_err(c.close(&a, pa), "oracle with partial verification");
    c.write_oracle(77_00000000, c.now, 1, FEED, EXPO, Address::new_unique());
    expect_err(c.close(&a, pa), "price account not owned by Pyth");
    c.write_oracle(77_00000000, c.now, 1, FEED, -6, PYTH_RECEIVER);
    expect_err(c.close(&a, pa), "oracle exponent changed");
    c.write_oracle(-5, c.now, 1, FEED, EXPO, PYTH_RECEIVER);
    expect_err(c.close(&a, pa), "negative price");

    // price +10% → close long with a gain of 2 SOL
    c.tick(1, 77_00000000);
    let before = c.p(pa).c;
    let (g, l) = pnl(1, 20 * SOL, 70_00000000, 77_00000000);
    let cu = c.close(&a, pa).expect("close"); println!("  close (gain): {cu} CU");
    c.check(&all, "close gain");
    assert_eq!(l, 0); assert_eq!(c.p(pa).c, before + g);
    println!("  long +10% on 20 SOL notional → +{} lamports", g);

    // withdraw everything back to the wallet
    let bal = c.lamports(a.pubkey());
    let all_c = c.p(pa).c;
    c.withdraw(&a, pa, all_c).expect("withdraw all");
    c.check(&all, "withdraw all");
    assert_eq!(c.lamports(a.pubkey()), bal + all_c - 5000, "wallet receives exactly the withdrawal (minus tx fee)");

    // B: short 30 SOL notional, then price +8% → B is below maintenance
    c.deposit(&b, pb, 3 * SOL + 100_000_000).unwrap();
    c.open(&b, pb, 2, 30 * SOL).expect("open short");
    c.check(&all, "open short");
    expect_err(c.liquidate(&liqr, pb), "liquidating a healthy position");
    c.tick(1, 83_16000000);
    let liq_bal = c.lamports(liqr.pubkey());
    let h_before = c.m().h;
    let cu = c.liquidate(&liqr, pb).expect("liquidate"); println!("  liquidate: {cu} CU");
    c.check(&all, "liquidate");
    let reward = c.lamports(liqr.pubkey()) + 5000 - liq_bal;
    assert!(reward > 0 && 2 * reward <= 30 * SOL * 200 / 10000, "liquidator reward within half the penalty");
    assert_eq!(c.p(pb).side, 0);
    println!("  short liquidated at +8%: liquidator +{} lamports, house +{}", reward, c.m().h - h_before);

    // admin
    expect_err(c.admin_op(9, c.m().f + 1), "take more fees than collected");
    let f = c.m().f; c.admin_op(9, f).expect("take fees"); c.check(&all, "fees");
    let h = c.m().h; c.admin_op(8, h).expect("house withdraw all (no open interest)");
    c.check(&all, "house withdraw");
    let bad = Keypair::new(); c.svm.airdrop(&bad.pubkey(), SOL).unwrap();
    let mut d = vec![9u8]; d.extend_from_slice(&1u64.to_le_bytes());
    let ix = c.ix(vec![AccountMeta::new(c.market, false), AccountMeta::new(bad.pubkey(), true)], d);
    expect_err(c.send(&[&bad], ix), "non-admin taking fees");
    println!("  final market: {:?}", c.m());
    println!("== scenarios: PASS ==");
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn fuzz(seed: u64, steps: usize) -> [u32; 9] {
    let mut c = Ctx::new();
    c.init_market(1000, 500, 10, 200, 30000, 60).unwrap();
    c.admin_op(7, 40 * SOL).unwrap();
    let mut r = Rng(seed | 1);
    let traders: Vec<(Keypair, Address)> = (0..6).map(|_| c.new_trader(200)).collect();
    let liqr = Keypair::new(); c.svm.airdrop(&liqr.pubkey(), SOL).unwrap();
    let ps: Vec<Address> = traders.iter().map(|t| t.1).collect();
    let mut ok = [0u32; 9];
    let mut price = c.price;
    for step in 0..steps {
        // price random walk, ±3% per step, kept in a sane range
        let mv = (r.below(601) as i64 - 300) * price / 10000;
        price = (price + mv).clamp(20_00000000, 300_00000000);
        c.tick(1 + r.below(5) as i64, price);
        let t = r.below(6) as usize;
        let (k, p) = (&traders[t].0, traders[t].1);
        let op = r.below(9);
        let res = match op {
            0 => c.deposit(k, p, 1 + r.below(8 * SOL)),
            1 => { let cc = c.p(p).c; c.withdraw(k, p, 1 + r.below(cc.max(1) + SOL / 10)) }
            2 | 3 => c.open(k, p, 1 + (op as u8 - 2), 1 + r.below(60 * SOL)),
            4 => c.close(k, p),
            5 => c.liquidate(&liqr, p),
            6 => c.admin_op(7, 1 + r.below(10 * SOL)),
            7 => c.admin_op(8, 1 + r.below(c.m().h.max(1))),
            _ => c.admin_op(9, 1 + r.below(c.m().f.max(1))),
        };
        if res.is_ok() { ok[op as usize] += 1; }
        c.check(&ps, &format!("seed {seed} step {step} op {op}"));
    }
    ok
}

fn main() {
    scenarios();
    let seeds: u64 = std::env::var("SEEDS").ok().and_then(|s| s.parse().ok()).unwrap_or(4);
    let steps: usize = std::env::var("STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(1500);
    println!("== fuzz: {seeds} seeds × {steps} steps, invariants checked after every transaction ==");
    let mut tot = [0u32; 9];
    for s in 0..seeds {
        let ok = fuzz(0x9E3779B97F4A7C15 ^ (s * 7919 + 1), steps);
        for i in 0..9 { tot[i] += ok[i]; }
    }
    let names = ["deposit", "withdraw", "open long", "open short", "close", "liquidate", "house in", "house out", "fees"];
    for i in 0..9 { println!("  accepted {:>10}: {}", names[i], tot[i]); }
    println!("== fuzz: PASS ({} transactions, {} accepted) ==", seeds as usize * steps, tot.iter().sum::<u32>());
}

// Turnstile client: instruction builders and account decoders.
// Works in Node and in the browser (pass the web3 module in).

export const MSIZE = 272;
export const PSIZE = 128;
export const MAGIC_MKT = 0x3130304b4d4b5250n;
export const MAGIC_POS = 0x313030534f4b5250n;
export const LAMPORTS = 1_000_000_000;

export const MARKETS = [
  { seed: "pk-sol-usd-v2", name: "SOL/USD", oracle: "7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE",
    im: 1000, mm: 500, fee: 10, liq: 200, cap: 30000, maxAge: 300, hours: "24/7" },
  { seed: "pk-xau-usd", name: "XAU/USD", oracle: "2uPQGpm8X4ZkxMHxrAW1QuhXcse1AHEgPih6Xp9NuEWW",
    im: 500, mm: 250, fee: 5, liq: 100, cap: 30000, maxAge: 3600, hours: "metals hours, closed weekends; devnet feed updates slowly" },
];

const u64 = (d, o) => d.readBigUInt64LE ? d.readBigUInt64LE(o) : new DataView(d.buffer, d.byteOffset).getBigUint64(o, true);
const u32 = (d, o) => new DataView(d.buffer, d.byteOffset).getUint32(o, true);

function le64(v) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(v), true); return b; }
function le32(v) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, v, true); return b; }
function cat(...xs) { const n = xs.reduce((a, x) => a + x.length, 0); const o = new Uint8Array(n); let i = 0; for (const x of xs) { o.set(x, i); i += x.length; } return o; }

export function decodeMarket(data) {
  const d = data instanceof Uint8Array ? data : new Uint8Array(data);
  const key = (o, w3) => new w3.PublicKey(d.slice(o, o + 32));
  return {
    magic: u64(d, 0),
    adminBytes: d.slice(8, 40), oracleBytes: d.slice(40, 72), feed: d.slice(72, 104),
    expo: (u32(d, 136) | 0), maxAge: u64(d, 144), price: u64(d, 152),
    V: u64(d, 160), Csum: u64(d, 168), H: u64(d, 176), F: u64(d, 184), oiL: u64(d, 192), oiS: u64(d, 200),
    im: u64(d, 208), mm: u64(d, 216), fee: u64(d, 224), liq: u64(d, 232), cap: u64(d, 240),
    publish: u64(d, 248), base: u64(d, 256),
  };
}

export function decodePos(data) {
  const d = data instanceof Uint8Array ? data : new Uint8Array(data);
  return {
    magic: u64(d, 0), ownerBytes: d.slice(8, 40), marketBytes: d.slice(40, 72),
    C: u64(d, 72), side: u64(d, 80), q: u64(d, 88), entry: u64(d, 96), opened: u64(d, 104),
  };
}

/** Pyth PriceUpdateV2 → { price, expo, publish, level } */
export function decodePyth(data) {
  const d = data instanceof Uint8Array ? data : new Uint8Array(data);
  const dv = new DataView(d.buffer, d.byteOffset);
  return { level: d[40], price: dv.getBigInt64(73, true), expo: dv.getInt32(89, true), publish: dv.getBigInt64(93, true) };
}

/** Same rounding as Lean `Kernel.pnl`: gain rounded down, loss rounded up. */
export function pnl(side, q, entry, price) {
  side = BigInt(side); q = BigInt(q); entry = BigInt(entry); price = BigInt(price);
  if (entry === 0n) return { gain: 0n, loss: 0n };
  if ((side === 1n && entry <= price) || (side === 2n && price <= entry)) {
    const d = side === 1n ? price - entry : entry - price;
    return { gain: q * d / entry, loss: 0n };
  }
  const d = side === 1n ? entry - price : price - entry;
  return { gain: 0n, loss: (q * d + entry - 1n) / entry };
}

export const bpsOf = (q, bps) => BigInt(q) * BigInt(bps) / 10000n;

/** Health in the same terms as `Kernel.liquidate`: liquidatable iff C + gain < loss + mm. */
export function health(pos, mkt, price) {
  const { gain, loss } = pnl(pos.side, pos.q, pos.entry, price);
  const mm = bpsOf(pos.q, mkt.mm);
  const equity = pos.C + gain - loss;
  return { gain, loss, mm, equity, liquidatable: pos.side !== 0n && pos.C + gain < loss + mm };
}

export function makeKernel(w3, programId) {
  const PID = new w3.PublicKey(programId);
  const SYS = w3.SystemProgram.programId;
  const ix = (keys, data) => new w3.TransactionInstruction({ programId: PID, keys, data: Buffer.from(data) });
  const W = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: true });
  const R = (pubkey, isSigner = false) => ({ pubkey, isSigner, isWritable: false });

  const marketAddress = async (admin, seed) => w3.PublicKey.createWithSeed(admin, seed, PID);
  const posSeed = (market) => "p" + market.toBase58().slice(0, 30);
  const posAddress = async (owner, market) => w3.PublicKey.createWithSeed(owner, posSeed(market), PID);

  return {
    PID, marketAddress, posSeed, posAddress,
    createWithSeed: (from, seed, newPk, lamports, space) =>
      w3.SystemProgram.createAccountWithSeed({ fromPubkey: from, basePubkey: from, seed, newAccountPubkey: newPk, lamports, space, programId: PID }),
    initMarket: (market, admin, oracle, p) =>
      ix([W(market), R(admin, true), R(oracle)], cat([0], le32(p.im), le32(p.mm), le32(p.fee), le32(p.liq), le32(p.cap), le32(p.maxAge))),
    initPos: (pos, owner, market) => ix([W(pos), R(owner, true), R(market)], [1]),
    deposit: (pos, owner, market, amt) => ix([W(pos), W(owner, true), W(market), R(SYS)], cat([2], le64(amt))),
    withdraw: (pos, owner, market, oracle, amt) => ix([W(pos), W(owner, true), W(market), R(oracle)], cat([3], le64(amt))),
    open: (pos, owner, market, oracle, side, q) => ix([W(pos), R(owner, true), W(market), R(oracle)], cat([4, side], le64(q))),
    close: (pos, owner, market, oracle) => ix([W(pos), R(owner, true), W(market), R(oracle)], [5]),
    liquidate: (pos, liqr, market, oracle) => ix([W(pos), W(liqr, true), W(market), R(oracle)], [6]),
    houseDeposit: (market, admin, amt) => ix([W(market), W(admin, true), R(SYS)], cat([7], le64(amt))),
    houseWithdraw: (market, admin, amt) => ix([W(market), W(admin, true)], cat([8], le64(amt))),
    takeFees: (market, admin, amt) => ix([W(market), W(admin, true)], cat([9], le64(amt))),
    crank: (market, oracle) => ix([W(market), R(oracle)], [10]),
  };
}

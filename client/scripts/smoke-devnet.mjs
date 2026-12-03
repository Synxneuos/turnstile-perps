// A full trade cycle on devnet with real Pyth prices:
// init position → deposit → open long → close → withdraw everything.
//   KEYPAIR=<trader.json> node scripts/smoke-devnet.mjs [market index]
import { devnet, loadKeypair, send, deployed, w3, makeKernel } from "./common.mjs";
import { PSIZE, LAMPORTS, decodeMarket, decodePos } from "../kernel.js";

const me = loadKeypair(process.env.KEYPAIR);
const d = deployed();
const conn = await devnet();
const K = makeKernel(w3, d.programId);
const m = d.markets[Number(process.argv[2] || 0)];
const market = new w3.PublicKey(m.address), oracle = new w3.PublicKey(m.oracle);
const pos = await K.posAddress(me.publicKey, market);
const log = (s, sig) => console.log(`${s.padEnd(26)} ${sig ?? ""}`);

if (!(await conn.getAccountInfo(pos))) {
  const rent = await conn.getMinimumBalanceForRentExemption(PSIZE);
  log("init position", await send(conn, [K.createWithSeed(me.publicKey, K.posSeed(market), pos, rent, PSIZE),
                                          K.initPos(pos, me.publicKey, market)], [me]));
}
const amt = BigInt(Math.round(0.05 * LAMPORTS)), q = BigInt(Math.round(0.2 * LAMPORTS));
log("deposit 0.05 SOL", await send(conn, [K.deposit(pos, me.publicKey, market, amt)], [me]));
log("open long 0.2 SOL notional", await send(conn, [K.open(pos, me.publicKey, market, oracle, 1, q)], [me]));
console.log("  position:", decodePos((await conn.getAccountInfo(pos)).data));
log("close", await send(conn, [K.close(pos, me.publicKey, market, oracle)], [me]));
const p = decodePos((await conn.getAccountInfo(pos)).data);
log(`withdraw ${Number(p.C) / LAMPORTS} SOL`, await send(conn, [K.withdraw(pos, me.publicKey, market, oracle, p.C)], [me]));
const mk = decodeMarket((await conn.getAccountInfo(market)).data);
const lam = BigInt((await conn.getAccountInfo(market)).lamports);
console.log("market:", { V: mk.V, Csum: mk.Csum, H: mk.H, F: mk.F, oiL: mk.oiL, oiS: mk.oiS });
console.log("lamports = base + V ?", lam === mk.base + mk.V, " V = Csum + H + F ?", mk.V === mk.Csum + mk.H + mk.F);

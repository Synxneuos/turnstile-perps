// Create the markets on devnet and fund each house pool.
//   KEYPAIR=<admin.json> PROGRAM_ID=<id> HOUSE_SOL=0.3 node scripts/setup-devnet.mjs
import { devnet, loadKeypair, send, saveDeployed, w3, makeKernel } from "./common.mjs";
import { MARKETS, MSIZE, LAMPORTS, decodeMarket } from "../kernel.js";

const admin = loadKeypair(process.env.KEYPAIR);
const programId = process.env.PROGRAM_ID;
const house = Math.round(Number(process.env.HOUSE_SOL || "0.3") * LAMPORTS);
const conn = await devnet();
const K = makeKernel(w3, programId);
const out = { cluster: "devnet", programId, admin: admin.publicKey.toBase58(), markets: [] };

// local test validators only hold a frozen copy of the Pyth accounts
const ageOverride = process.env.MAX_AGE_OVERRIDE ? Number(process.env.MAX_AGE_OVERRIDE) : null;
for (const m0 of MARKETS) {
  const m = ageOverride ? { ...m0, maxAge: ageOverride } : m0;
  const market = await K.marketAddress(admin.publicKey, m.seed);
  const oracle = new w3.PublicKey(m.oracle);
  const info = await conn.getAccountInfo(market);
  if (!info) {
    const rent = await conn.getMinimumBalanceForRentExemption(MSIZE);
    const sig = await send(conn, [
      K.createWithSeed(admin.publicKey, m.seed, market, rent, MSIZE),
      K.initMarket(market, admin.publicKey, oracle, m),
    ], [admin]);
    console.log(`${m.name}: market ${market.toBase58()} created  (tx ${sig})`);
  } else {
    console.log(`${m.name}: market ${market.toBase58()} exists`);
  }
  const st = decodeMarket((await conn.getAccountInfo(market)).data);
  if (st.H < BigInt(house)) {
    const sig = await send(conn, [K.houseDeposit(market, admin.publicKey, BigInt(house) - st.H)], [admin]);
    console.log(`${m.name}: house pool funded to ${house / LAMPORTS} SOL  (tx ${sig})`);
  }
  out.markets.push({ name: m.name, seed: m.seed, address: market.toBase58(), oracle: m.oracle, hours: m.hours,
                     im: m.im, mm: m.mm, fee: m.fee, liq: m.liq, cap: m.cap, maxAge: m.maxAge });
}
saveDeployed(out);
console.log("wrote deployed.json");

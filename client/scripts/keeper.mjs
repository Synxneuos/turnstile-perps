// Liquidation keeper: every few seconds, find positions below maintenance and liquidate them.
// The program re-checks everything; a wrong guess here just fails.
//   KEYPAIR=<liquidator.json> node scripts/keeper.mjs
import { devnet, loadKeypair, send, deployed, w3, makeKernel } from "./common.mjs";
import { PSIZE, decodeMarket, decodePos, decodePyth, health } from "../kernel.js";

const me = loadKeypair(process.env.KEYPAIR);
const d = deployed();
const conn = await devnet();
const K = makeKernel(w3, d.programId);

async function round() {
  const accts = await conn.getProgramAccounts(K.PID, { filters: [{ dataSize: PSIZE }] });
  for (const m of d.markets) {
    const market = new w3.PublicKey(m.address), oracle = new w3.PublicKey(m.oracle);
    const mk = decodeMarket((await conn.getAccountInfo(market)).data);
    const px = decodePyth((await conn.getAccountInfo(oracle)).data).price;
    for (const a of accts) {
      const p = decodePos(a.account.data);
      if (new w3.PublicKey(p.marketBytes).toBase58() !== m.address || p.side === 0n) continue;
      if (!health(p, mk, px).liquidatable) continue;
      try {
        const sig = await send(conn, [K.liquidate(a.pubkey, me.publicKey, market, oracle)], [me]);
        console.log(new Date().toISOString(), m.name, "liquidated", a.pubkey.toBase58(), sig);
      } catch (e) { console.log("liquidation failed", a.pubkey.toBase58(), e.message.slice(0, 120)); }
    }
  }
}
for (;;) { try { await round(); } catch (e) { console.log("round error", e.message); } await new Promise(r => setTimeout(r, 5000)); }

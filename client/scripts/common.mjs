import fs from "node:fs";
import * as w3 from "@solana/web3.js";
import { makeKernel } from "../kernel.js";

export const RPC = process.env.RPC || "https://api.devnet.solana.com";
const DEVNET_GENESIS = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";

export function loadKeypair(path) {
  return w3.Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(path, "utf8"))));
}

/** Connection that refuses to run on anything but devnet. */
export async function devnet() {
  const conn = new w3.Connection(RPC, "confirmed");
  const g = await conn.getGenesisHash();
  const local = /^http:\/\/(127\.0\.0\.1|localhost)/.test(RPC);
  if (g !== DEVNET_GENESIS && !local) throw new Error(`refusing to run: ${RPC} is not devnet (genesis ${g})`);
  return conn;
}

export function deployed() {
  const p = new URL("../deployed.json", import.meta.url);
  return JSON.parse(fs.readFileSync(p, "utf8"));
}

export function saveDeployed(obj) {
  fs.writeFileSync(new URL("../deployed.json", import.meta.url), JSON.stringify(obj, null, 2) + "\n");
}

export async function send(conn, ixs, signers) {
  const tx = new w3.Transaction().add(...ixs);
  return w3.sendAndConfirmTransaction(conn, tx, signers, { commitment: "confirmed" });
}

export { w3, makeKernel };

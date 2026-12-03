// Build web/dist/index.html: inject deployment config, the theorem list from
// Kernel/Proofs.lean, and the client library into the template. No bundler needed.
//   node web/build.mjs [path/to/deployed.json]
import fs from "node:fs";
import path from "node:path";

const root = path.dirname(new URL(import.meta.url).pathname);
const deployedPath = process.argv[2] || path.join(root, "../client/deployed.json");
const deployed = JSON.parse(fs.readFileSync(deployedPath, "utf8"));
const config = {
  rpc: process.env.RPC || "https://api.devnet.solana.com",
  programId: deployed.programId,
  markets: deployed.markets,
  bounty: process.env.BOUNTY || deployed.bounty || "",
  numbers: deployed.numbers || [],
};

// theorems: docstring + statement up to `:= by`
const src = fs.readFileSync(path.join(root, "../Kernel/Proofs.lean"), "utf8");
const thms = [];
const re = /(\/--((?:(?!-\/)[\s\S])*)-\/\s*)?^theorem\s+(\S+)((?:(?!:=)[\s\S])*):=/gm;
let m;
while ((m = re.exec(src))) {
  const doc = (m[2] || "").replace(/\s+/g, " ").trim();
  const stmt = ("theorem " + m[3] + m[4]).replace(/\n\s*\n/g, "\n").trimEnd();
  thms.push({ name: m[3], doc, stmt });
}

let kernel = fs.readFileSync(path.join(root, "../client/kernel.js"), "utf8").replace(/^export /gm, "");
let html = fs.readFileSync(path.join(root, "index.template.html"), "utf8");
html = html.replace("/*CONFIG*/{}/*END*/", JSON.stringify(config))
           .replace("/*THEOREMS*/[]/*END*/", JSON.stringify(thms))
           .replace("/*KERNEL_JS*/", kernel);
fs.mkdirSync(path.join(root, "dist"), { recursive: true });
fs.writeFileSync(path.join(root, "dist/index.html"), html);
console.log(`dist/index.html: ${thms.length} theorems, program ${config.programId}, ${config.markets.length} markets`);

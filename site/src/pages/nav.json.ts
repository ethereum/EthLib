// The list of modules that the tree of every page loads once.
import { readSite } from "../lib/model";

export function GET(): Response {
  const nav = readSite().nav.map((p) => [p.module.split(".").slice(1).join("/"), p.title, p.proof ? 1 : 0, p.defs, p.theorems, p.covered]);
  return new Response(JSON.stringify(nav));
}

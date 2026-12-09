// The symbols that the hovers of one page show, which the page loads on its first hover.
import { readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { readSite } from "../../lib/model";

const MODEL = resolve(process.env.SITE_MODEL ?? ".build/model");

export function getStaticPaths() {
  return readSite().nav.map((p) => ({ params: { module: p.module } }));
}

export function GET({ params }: { params: { module: string } }): Response {
  return new Response(readFileSync(join(MODEL, "symbols", `${params.module}.json`), "utf8"));
}

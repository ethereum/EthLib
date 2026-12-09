// On a missing page, a preview falls back to the page of its base branch, which it shares.
import { $, escape, root } from "./dom";

interface Version {
  id: string;
  label: string;
  kind: string;
  path: string;
  base: string | null;
}

export async function fallBack(): Promise<void> {
  const top = root();
  if (!top || !location.pathname.startsWith(top)) return;
  const versions = (await fetch(`${top}versions.json`, { cache: "no-cache" }).then((r) => r.json())) as Version[];
  const rest = location.pathname.slice(top.length);
  // The version whose directory holds the address: the longest path that is a prefix of it.
  const here = versions
    .filter((v) => rest.startsWith(v.path))
    .sort((a, b) => b.path.length - a.path.length)[0];
  if (!here) return;
  const base = versions.find((v) => v.id === here.base);
  // A page never starts with a slash, so the address stays on this site, as `//host` would not.
  const page = rest.slice(here.path.length).replace(/^\/+/, "");
  if (here.kind === "pr" && base) {
    // The preview left this page out because its base shows it the same.
    location.replace(`${top}${base.path}${page}?via=${encodeURIComponent(here.id)}${location.hash}`);
    return;
  }
  const missing = $("#missing");
  if (missing) {
    missing.innerHTML = `<b>${escape(here.label)}</b> has no page at <code>${escape(page)}</code>. The module may have moved, or it may exist only on another branch.`;
  }
}

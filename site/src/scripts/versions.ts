// The versions of the published site: the branches and the pull requests that have a build.
import { $, base, escape, root } from "./dom";

/** An entry of `versions.json`, which the publishing workflow writes at the root of the site. */
interface Version {
  /** `master`, `pq` or `pr-123`. */
  id: string;
  label: string;
  /** The directory from the root of the site, such as `` or `branch/pq/`. */
  path: string;
  sha: string;
  date: string;
  kind: "branch" | "pr";
  title?: string;
}

/** Open the same page in another version, or the home page of that version if it has no such page. */
async function go(v: Version): Promise<void> {
  const here = location.pathname.startsWith(base()) ? location.pathname.slice(base().length) : "";
  const target = `${root()}${v.path}${here}`;
  const found = await fetch(target, { method: "HEAD" }).then((r) => r.ok, () => false);
  location.href = found ? `${target}${location.hash}` : `${root()}${v.path}`;
}

export function setupVersions(): void {
  const btn = $("#version-btn");
  const menu = $("#version-menu");
  const list = $("#version-list");
  if (!btn || !menu || !list) return;
  const current = document.documentElement.dataset["version"] ?? "";
  const close = (): void => {
    menu.hidden = true;
    btn.setAttribute("aria-expanded", "false");
  };
  btn.addEventListener("click", () => {
    menu.hidden = !menu.hidden;
    btn.setAttribute("aria-expanded", String(!menu.hidden));
  });
  document.addEventListener("click", (e) => {
    if (!(e.target as Element).closest("#version")) close();
  });
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape") close();
  });
  if (!root()) {
    list.innerHTML = `<p class="muted">A local build has no other version.</p>`;
    return;
  }
  fetch(`${root()}versions.json`, { cache: "no-cache" })
    .then((r) => r.json() as Promise<Version[]>)
    .then((versions) => {
      const group = (kind: Version["kind"], title: string): string => {
        const vs = versions.filter((v) => v.kind === kind);
        if (!vs.length) return "";
        return `<div class="version-group">${title}</div>${vs
          .map(
            (v) => `<button role="menuitem" data-id="${escape(v.id)}" class="${v.id === current ? "current" : ""}">
              <span class="version-label">${escape(v.label)}</span>
              ${v.title ? `<span class="version-title">${escape(v.title)}</span>` : ""}
              <code>${escape(v.sha.slice(0, 7))}</code></button>`,
          )
          .join("")}`;
      };
      list.innerHTML = group("branch", "Branches") + group("pr", "Pull requests");
      list.addEventListener("click", (e) => {
        const id = (e.target as Element).closest<HTMLElement>("[data-id]")?.dataset["id"];
        const v = versions.find((x) => x.id === id);
        if (v && v.id !== current) void go(v);
      });
    })
    .catch(() => {
      list.innerHTML = `<p class="muted">The list of versions did not load.</p>`;
    });
}

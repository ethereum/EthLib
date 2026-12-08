// The tree of modules in the sidebar, loaded once from `nav.json` and opened at the current page.
import { $, base, escape } from "./dom";

/** A module of `nav.json`: path, title, proof module, definitions, theorems, covered definitions. */
type Entry = [string, string, 0 | 1, number, number, number];

interface Node {
  name: string;
  path: string;
  page: Entry | null;
  children: Map<string, Node>;
}

function build(entries: Entry[]): Node {
  const top: Node = { name: "", path: "", page: null, children: new Map() };
  for (const e of entries) {
    let node = top;
    for (const part of e[0].split("/")) {
      let child = node.children.get(part);
      if (!child) {
        child = { name: part, path: `${node.path}${part}/`, page: null, children: new Map() };
        node.children.set(part, child);
      }
      node = child;
    }
    node.page = e;
  }
  return top;
}

function render(node: Node, current: string): string {
  const kids = [...node.children.values()].sort((a, b) => a.name.localeCompare(b.name));
  return kids
    .map((k) => {
      const here = current === k.path;
      const open = current.startsWith(k.path);
      const count = k.page && k.page[4] ? `<span class="count">${k.page[4]}</span>` : "";
      const proof = k.page?.[2] ? " proof" : "";
      const link = `<a href="${base()}${k.path}" class="${here ? "here" : ""}${proof}"${here ? ' aria-current="page"' : ""} data-name="${escape(k.path.toLowerCase())}">${escape(k.name)}${count}</a>`;
      if (!k.children.size) return `<li>${link}</li>`;
      return `<li><details${open ? " open" : ""}><summary>${link}</summary><ul>${render(k, current)}</ul></details></li>`;
    })
    .join("");
}

export function setupTree(): void {
  const nav = $("#tree");
  const side = $("#sidebar");
  if (!nav || !side) return;
  const current = side.dataset["current"] ?? "";
  fetch(nav.dataset["src"]!)
    .then((r) => r.json() as Promise<Entry[]>)
    .then((entries) => {
      nav.innerHTML = `<ul>${render(build(entries), current)}</ul>`;
      // Scroll the tree to the current module, never the page.
      const here = $(".here", nav);
      if (here) nav.scrollTop = here.offsetTop - nav.offsetTop - nav.clientHeight / 2;
    })
    .catch(() => {
      nav.textContent = "The list of modules did not load.";
    });
  // The filter shows the modules whose path contains the text, and the folders above them.
  $<HTMLInputElement>("#tree-filter")?.addEventListener("input", (e) => {
    const q = (e.target as HTMLInputElement).value.trim().toLowerCase();
    nav.querySelectorAll("li").forEach((li) => {
      const hit = !q || [...li.querySelectorAll<HTMLElement>("a")].some((a) => a.dataset["name"]!.includes(q));
      li.hidden = !hit;
      const d = li.querySelector(":scope > details") as HTMLDetailsElement | null;
      if (d && q) d.open = hit;
    });
  });
  // On a narrow screen, the tree is a drawer.
  const menu = $("#menu");
  menu?.addEventListener("click", () => {
    const open = side.classList.toggle("open");
    menu.setAttribute("aria-expanded", String(open));
  });
}

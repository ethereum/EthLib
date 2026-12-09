// Search over every page with Pagefind, opened by `/`, Ctrl+K or Cmd+K.
import { $, base, escape } from "./dom";

interface SubResult {
  title: string;
  url: string;
  excerpt: string;
}
interface ResultData {
  url: string;
  meta: { title?: string };
  excerpt: string;
  sub_results: SubResult[];
}
interface Pagefind {
  options(o: object): Promise<void>;
  debouncedSearch(q: string, o?: object, ms?: number): Promise<{ results: { data(): Promise<ResultData> }[] } | null>;
}

let pagefind: Promise<Pagefind> | null = null;
const load = (): Promise<Pagefind> =>
  (pagefind ??= import(/* @vite-ignore */ `${base()}pagefind/pagefind.js`).then(async (pf: Pagefind) => {
    await pf.options({ excerptLength: 18 });
    return pf;
  }));

/**
 * An excerpt without the heading that starts it, since the row already shows the heading.
 *
 * The excerpt is HTML with `<mark>` around the matches, so the heading is matched on its text.
 */
function withoutHeading(excerpt: string, title: string): string {
  let seen = 0;
  let i = 0;
  while (i < excerpt.length && seen <= title.length) {
    if (excerpt[i] === "<") {
      i = excerpt.indexOf(">", i) + 1;
      continue;
    }
    if (seen === title.length) break;
    if (excerpt[i] !== title[seen]) return excerpt;
    seen++;
    i++;
  }
  // The heading ends with a period, and maybe the end of a mark.
  const rest = excerpt.slice(i).replace(/^(<\/mark>)?\.?(<\/mark>)?\s*/, "");
  // The words of the name, which the card holds for search only.
  const words = title.replace(/_/g, " ").replace(/([a-z])([A-Z])/g, "$1 $2");
  return withoutWords(rest, words);
}

function withoutWords(excerpt: string, words: string): string {
  const plain = excerpt.replace(/<[^>]+>/g, "");
  if (!plain.startsWith(words)) return excerpt;
  let seen = 0;
  let i = 0;
  while (i < excerpt.length && seen < words.length) {
    if (excerpt[i] === "<") {
      i = excerpt.indexOf(">", i) + 1;
      continue;
    }
    seen++;
    i++;
  }
  return excerpt.slice(i).replace(/^(<\/mark>)?\s*/, "");
}

export function setupPalette(): void {
  const dialog = $<HTMLDialogElement>("#palette");
  const input = $<HTMLInputElement>("#palette-q");
  const list = $("#palette-results");
  if (!dialog || !input || !list) return;
  let active = 0;
  const items = (): HTMLAnchorElement[] => [...list.querySelectorAll<HTMLAnchorElement>("a")];
  const mark = (i: number): void => {
    const all = items();
    if (!all.length) return;
    active = (i + all.length) % all.length;
    all.forEach((a, k) => a.setAttribute("aria-selected", String(k === active)));
    all[active]!.scrollIntoView({ block: "nearest" });
  };
  const open = (): void => {
    dialog.showModal();
    input.select();
    void load();
  };
  $("#search-open")?.addEventListener("click", open);
  document.addEventListener("keydown", (e) => {
    const typing = (e.target as HTMLElement).matches("input, textarea");
    if ((e.key === "k" && (e.metaKey || e.ctrlKey)) || (e.key === "/" && !typing)) {
      e.preventDefault();
      open();
    }
  });
  dialog.addEventListener("click", (e) => {
    if (e.target === dialog) dialog.close();
  });
  input.addEventListener("keydown", (e) => {
    if (e.key === "ArrowDown" || e.key === "ArrowUp") {
      e.preventDefault();
      mark(active + (e.key === "ArrowDown" ? 1 : -1));
    } else if (e.key === "Enter") {
      items()[active]?.click();
    }
  });
  input.addEventListener("input", async () => {
    const q = input.value.trim();
    if (!q) {
      list.innerHTML = "";
      return;
    }
    const search = await (await load()).debouncedSearch(q, {}, 120);
    if (!search) return;
    const data = await Promise.all(search.results.slice(0, 8).map((r) => r.data()));
    if (input.value.trim() !== q) return;
    list.innerHTML = data.length
      ? data
          .map((d) => {
            const module = escape(d.meta.title ?? d.url);
            const subs = d.sub_results.filter((s) => s.url.includes("#")).slice(0, 4);
            const rows = subs.length ? subs : [{ title: module, url: d.url, excerpt: d.excerpt }];
            return `<div class="pal-group"><div class="pal-module">${module}</div>${rows
              .map((s) => `<a href="${escape(s.url)}" role="option"><span class="pal-title">${escape(s.title)}</span><span class="pal-excerpt">${withoutHeading(s.excerpt, s.title)}</span></a>`)
              .join("")}</div>`;
          })
          .join("")
      : `<p class="pal-empty">Nothing matches “${escape(q)}”.</p>`;
    mark(0);
  });
}

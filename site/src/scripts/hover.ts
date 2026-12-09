// The card that a hover on a name shows: its signature, its doc comment and its module.
import { $, base, escape, inlineDoc } from "./dom";

/** A symbol of `symbols/<module>.json`: kind, signature, doc, module, link. */
type Symbol = [string, string, string | null, string, string | null];

let symbols: Promise<Record<string, Symbol>> | null = null;

const load = (module: string): Promise<Record<string, Symbol>> =>
  (symbols ??= fetch(`${base()}symbols/${module}.json`)
    .then((r) => (r.ok ? (r.json() as Promise<Record<string, Symbol>>) : {}))
    .catch(() => ({})));

/** The signature, with the name of the constant in bold. */
function signature(sig: string, name: string): string {
  const head = escape(sig);
  const shortName = escape(name);
  return head.startsWith(shortName) ? `<b>${shortName}</b>${head.slice(shortName.length)}` : head;
}

export function setupHover(): void {
  const box = $("#hover");
  const module = $("#main")?.dataset["module"];
  if (!box || !module) return;
  let shownFor: Element | null = null;
  let timer = 0;
  const hide = (): void => {
    box.hidden = true;
    shownFor = null;
  };
  const show = async (el: HTMLElement): Promise<void> => {
    const name = el.dataset["c"]!;
    const sym = (await load(module))[name];
    if (!sym || shownFor !== el) return;
    const [kind, sig, doc, mod] = sym;
    box.innerHTML =
      `<pre class="sig">${signature(sig, name)}</pre>` +
      (doc ? `<div class="hd">${inlineDoc(doc)}</div>` : "") +
      `<div class="meta"><span class="kind k-${escape(kind)}">${escape(kind)}</span>${escape(mod)}</div>`;
    box.hidden = false;
    const r = el.getBoundingClientRect();
    const w = Math.min(620, window.innerWidth - 24);
    box.style.maxWidth = `${w}px`;
    box.style.left = `${Math.max(12, Math.min(r.left, window.innerWidth - box.offsetWidth - 12))}px`;
    const below = r.bottom + 8;
    box.style.top = `${below + box.offsetHeight > window.innerHeight ? Math.max(8, r.top - box.offsetHeight - 8) : below}px`;
  };
  document.addEventListener("pointerover", (e) => {
    const el = (e.target as Element).closest<HTMLElement>("[data-c]");
    if (el === shownFor) return;
    window.clearTimeout(timer);
    if (!el) {
      if (!(e.target as Element).closest("#hover")) timer = window.setTimeout(hide, 120);
      return;
    }
    shownFor = el;
    timer = window.setTimeout(() => void show(el), 140);
  });
  // A keyboard reader gets the same card on focus.
  document.addEventListener("focusin", (e) => {
    const el = (e.target as Element).closest<HTMLElement>("[data-c]");
    if (el) {
      shownFor = el;
      void show(el);
    }
  });
  window.addEventListener("scroll", hide, { passive: true });
  document.addEventListener("keydown", (e) => {
    if (e.key === "Escape") hide();
  });
}

// The outline follows the definition that the reader is in.
import { $ } from "./dom";

export function setupOutline(): void {
  const outline = $("#outline");
  if (!outline) return;
  const links = new Map([...outline.querySelectorAll<HTMLAnchorElement>("a")].map((a) => [a.dataset["target"]!, a]));
  const heads = [...links.keys()].map((id) => document.getElementById(id)).filter((h): h is HTMLElement => !!h);
  let current: HTMLAnchorElement | undefined;
  const update = (): void => {
    // The last heading above the top quarter of the window.
    const line = window.innerHeight * 0.25;
    let best: HTMLElement | undefined;
    for (const h of heads) {
      if (h.getBoundingClientRect().top <= line) best = h;
      else break;
    }
    const a = links.get((best ?? heads[0])?.id ?? "");
    if (a === current) return;
    current?.classList.remove("active");
    a?.classList.add("active");
    // Scroll the outline, never the page.
    if (a) {
      const box = outline.closest<HTMLElement>(".outline")!;
      const top = a.offsetTop - box.clientHeight / 2;
      if (a.offsetTop < box.scrollTop || a.offsetTop > box.scrollTop + box.clientHeight - 40) box.scrollTop = top;
    }
    current = a;
  };
  let queued = false;
  window.addEventListener(
    "scroll",
    () => {
      if (queued) return;
      queued = true;
      requestAnimationFrame(() => {
        queued = false;
        update();
      });
    },
    { passive: true },
  );
  update();
}

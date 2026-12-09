// A link to a theorem opens what hides it and marks it; long definitions unfold on demand.
export function setupAnchors(): void {
  const reveal = (): void => {
    const id = decodeURIComponent(location.hash.slice(1));
    const el = id && document.getElementById(id);
    if (!el) return;
    for (let d = el.closest("details"); d; d = d.parentElement?.closest("details") ?? null) d.open = true;
    const card = el.closest(".thm, .def") ?? el;
    card.classList.remove("flash");
    void (card as HTMLElement).offsetWidth;
    card.classList.add("flash");
    el.scrollIntoView({ block: "start" });
  };
  window.addEventListener("hashchange", reveal);
  if (location.hash) reveal();
  document.addEventListener("click", (e) => {
    const btn = (e.target as Element).closest(".expand");
    if (!btn) return;
    btn.parentElement?.classList.remove("long");
    btn.remove();
  });
}

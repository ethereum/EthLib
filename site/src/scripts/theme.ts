// The light and dark themes, which the reader can switch with a button or the key `t`.
import { $ } from "./dom";

export function setupTheme(): void {
  const toggle = (): void => {
    const next = document.documentElement.dataset["theme"] === "dark" ? "light" : "dark";
    document.documentElement.dataset["theme"] = next;
    localStorage.setItem("ethlib-theme", next);
  };
  $("#theme")?.addEventListener("click", toggle);
  document.addEventListener("keydown", (e) => {
    if (e.key === "t" && !e.metaKey && !e.ctrlKey && !(e.target as HTMLElement).matches("input, textarea")) toggle();
  });
}

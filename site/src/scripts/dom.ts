// Small helpers that every script shares.

export const $ = <T extends Element = HTMLElement>(sel: string, root: ParentNode = document): T | null =>
  root.querySelector<T>(sel);

export const escape = (s: string): string =>
  s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]!);

/** The base path of this build, such as `/EthLib/pr/12/`. */
export const base = (): string => document.documentElement.dataset["base"] ?? "/";

/** The root of the published site, which holds `versions.json`, or the empty string locally. */
export const root = (): string => document.documentElement.dataset["root"] ?? "";

/** Inline Markdown of a doc comment: code spans and links, the rest as text. */
export const inlineDoc = (s: string): string =>
  escape(s)
    .replace(/`([^`]+)`/g, "<code>$1</code>")
    .replace(/\[([^\]]+)\]\((https?:[^)\s]+)\)/g, '<a href="$2" target="_blank" rel="noopener">$1</a>')
    .replace(/\[([^\]]+)\]\[[^\]]*\]/g, "$1");

// Lean code as HTML: Shiki's Lean grammar for the syntax, and the `.ilean` references on top.
import { createHighlighter, type ThemeRegistration } from "shiki";
import type { Code } from "./model";

// A theme whose colors only name a class, so the page carries short classes and the CSS sets
// the colors of both the light and the dark theme.
const CLASSES = ["", "kw", "fn", "com", "dc", "str", "num"] as const;
const theme: ThemeRegistration = {
  name: "ethlib",
  type: "light",
  colors: { "editor.foreground": "#000000", "editor.background": "#ffffff" },
  tokenColors: [
    { scope: ["keyword", "storage"], settings: { foreground: "#000001" } },
    { scope: ["entity.name.function"], settings: { foreground: "#000002" } },
    { scope: ["comment"], settings: { foreground: "#000003" } },
    { scope: ["comment.block.documentation"], settings: { foreground: "#000004" } },
    { scope: ["string"], settings: { foreground: "#000005" } },
    { scope: ["constant"], settings: { foreground: "#000006" } },
  ],
};

const highlighter = await createHighlighter({ themes: [theme], langs: ["lean4"] });

/** The class of a reference, from the kind of what it names. */
const REF_CLASS: Record<string, string> = {
  def: "d",
  constant: "d",
  opaque: "d",
  instance: "d",
  type: "t",
  inductive: "t",
  structure: "t",
  theorem: "th",
  axiom: "th",
  constructor: "c",
  field: "f",
  recursor: "d",
  var: "v",
};

const escape = (s: string): string =>
  s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]!);

/** A link from the model, which is either absolute or from the root of the site. */
export const resolve = (href: string): string =>
  /^https?:/.test(href) ? href : `${import.meta.env.BASE_URL}${href}`;

/**
 * The HTML of a snippet: one `<span class="l">` per line, inside a `<pre>`.
 *
 * Each reference becomes a link, or a span when it names nothing that a page shows.
 */
export function highlight(code: Code): string {
  const lines = highlighter.codeToTokensBase(code.text, { lang: "lean4", theme });
  const refs = code.refs;
  let next = 0;
  let out = "";
  for (const tokens of lines) {
    out += '<span class="l">';
    for (const token of tokens) {
      const cls = CLASSES[parseInt((token.color ?? "#000000").slice(1), 16)] ?? "";
      let at = token.offset;
      const end = token.offset + token.content.length;
      while (at < end) {
        while (next < refs.length && refs[next]![1] <= at) next++;
        const ref = refs[next];
        if (ref && ref[0] <= at) {
          // A reference covers this part of the token; it may span several tokens.
          const stop = Math.min(end, ref[1]);
          out += refSpan(ref, code.text.slice(at, stop), at === ref[0], stop === ref[1]);
          at = stop;
          continue;
        }
        const stop = Math.min(end, ref ? ref[0] : end);
        const text = escape(code.text.slice(at, stop));
        out += cls ? `<span class="${cls}">${text}</span>` : text;
        at = stop;
      }
    }
    out += "</span>\n";
  }
  return `<pre class="code"><code style="counter-reset:line ${code.line - 1}">${out.trimEnd()}</code></pre>`;
}

/** One part of a reference; only the part that starts it carries the link and the name. */
function refSpan(ref: Code["refs"][number], text: string, first: boolean, last: boolean): string {
  const [, , name, kind, href] = ref;
  const cls = `r ${REF_CLASS[kind] ?? "d"}${first ? "" : " cont"}${last ? "" : " open"}`;
  if (!name) return `<span class="${cls}">${escape(text)}</span>`;
  const data = first ? ` data-c="${escape(name)}"` : "";
  return href
    ? `<a class="${cls}" href="${escape(resolve(href))}"${data}>${escape(text)}</a>`
    : `<span class="${cls}"${data}>${escape(text)}</span>`;
}

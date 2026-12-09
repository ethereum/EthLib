// Doc comments as HTML: Markdown with its links, and never raw HTML.
import { Marked, type Tokens } from "marked";

const escape = (s: string): string =>
  s.replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]!);

/** A link with the scheme of the web or of mail, or none: a path or an anchor. */
const SAFE_LINK = /^(?:https?:|mailto:|[^:]*(?:[/?#]|$))/i;

const marked = new Marked({
  gfm: true,
  renderer: {
    // A doc comment is text: an HTML tag in it shows as written.
    html: ({ text }: Tokens.HTML | Tokens.Tag) => escape(text),
    // Only a link to the web or within the site: a `javascript:` link would run on a click.
    link({ href, tokens }: Tokens.Link) {
      const text = this.parser.parseInline(tokens);
      if (!SAFE_LINK.test(href)) return text;
      return `<a href="${escape(href)}" target="_blank" rel="noopener">${text}</a>`;
    },
  },
});

/** The definitions `[label]: url` of a module doc, which the doc comments of the module may use. */
export const linkDefinitions = (doc: string): string =>
  (doc.match(/^\[[^\]]+\]:\s*\S+.*$/gm) ?? []).join("\n");

/** A doc comment as HTML, with the link definitions of its module. */
export const markdown = (doc: string | null, links = ""): string =>
  doc ? (marked.parse(`${doc}\n\n${links}`, { async: false }) as string) : "";

/** One line of a doc comment as inline HTML, for a title. */
export const inline = (text: string): string => marked.parseInline(text, { async: false }) as string;

/** A heading from inline Markdown, which never breaks a hyphenated word such as `64-bit`. */
export const heading = (text: string): string =>
  inline(text)
    .split(/(<[^>]*>)/)
    .map((part, i) =>
      i % 2 === 1 ? part : part.replace(/\w+(?:-\w+)+/g, '<span class="nw">$&</span>'),
    )
    .join("");

/** The first paragraph of a doc comment. */
export const firstParagraph = (doc: string | null): string => (doc ?? "").split(/\n\s*\n/)[0] ?? "";

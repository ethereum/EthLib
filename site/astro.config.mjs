// The site is static: one page per module, built from the JSON that `model.py` writes.
import { defineConfig } from "astro/config";

// CI names the directory of the build on GitHub Pages: the root, a branch or a pull request.
const base = process.env.SITE_BASE ?? "/";

export default defineConfig({
  site: process.env.SITE_ORIGIN ?? "https://ethereum.github.io",
  base,
  trailingSlash: "always",
  build: { format: "directory", inlineStylesheets: "never" },
  compressHTML: true,
  // The pages link to each other directly, so no prefetch is needed.
  prefetch: false,
  devToolbar: { enabled: false },
});

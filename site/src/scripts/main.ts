// Every script of the pages; each part does nothing on a page without its elements.
import { setupTheme } from "./theme";
import { setupTree } from "./tree";
import { setupHover } from "./hover";
import { setupPalette } from "./palette";
import { setupVersions } from "./versions";
import { setupOutline } from "./outline";
import { setupAnchors } from "./anchors";
import { setupVia } from "./via";

setupTheme();
setupTree();
setupHover();
setupPalette();
setupVersions();
setupOutline();
setupAnchors();
setupVia();

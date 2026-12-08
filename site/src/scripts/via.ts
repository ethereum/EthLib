// A reader who came from a preview sees which page of the base branch they are on.
import { $, escape } from "./dom";

export function setupVia(): void {
  const via = new URLSearchParams(location.search).get("via");
  const main = $("#main");
  if (!via || !main) return;
  const note = document.createElement("div");
  note.className = "via";
  note.innerHTML = `This page is the same in <b>${escape(via.replace(/^pr-/, "#"))}</b>, so it shows the version of <b>${escape(document.documentElement.dataset["label"] ?? "the base")}</b>.`;
  const back = document.createElement("button");
  back.type = "button";
  back.textContent = "Back to the preview";
  back.addEventListener("click", () => history.back());
  note.append(" ", back);
  main.prepend(note);
}

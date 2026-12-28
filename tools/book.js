(() => {
  const theme = document.querySelector("#theme");
  const select = theme.querySelector("select");
  const setTheme = (choice) => {
    document.documentElement.dataset.theme = choice;
    select.value = choice;
  };
  try {
    const saved = localStorage.getItem("canonicalisation-theme");
    if (saved === "light" || saved === "dark") setTheme(saved);
  } catch {
    // Some browsers restrict storage for local files.
  }
  select.addEventListener("change", () => {
    setTheme(select.value);
    try {
      localStorage.setItem("canonicalisation-theme", select.value);
    } catch {
      // The selected theme still applies to the open page.
    }
  });
  theme.hidden = false;

  if ("ResizeObserver" in window) {
    const observer = new ResizeObserver((entries) => {
      for (const { target } of entries) {
        target.tabIndex = target.scrollWidth > target.clientWidth + 1 ? 0 : -1;
      }
    });
    document.querySelectorAll(".scrollable, .source-code").forEach((item) => observer.observe(item));
  }

  const search = document.querySelector("#book-search");
  if (!search || typeof bookSearchIndex === "undefined") return;
  const root = document.querySelector("#book-home").href;
  const chapters = document.querySelector("#chapter-list");
  const query = document.querySelector("#search-query");
  const count = document.querySelector("#search-count");
  const results = document.querySelector("#search-results");
  const limit = 15;

  for (const [selector, desktop] of [
    [".contents-panel", "(min-width: 58rem)"],
    [".section-panel", "(min-width: 80rem)"],
  ]) {
    const panel = document.querySelector(selector);
    if (!panel) continue;
    const viewport = matchMedia(desktop);
    panel.open = viewport.matches;
    viewport.addEventListener("change", (event) => {
      panel.open = event.matches;
    });
  }

  const entries = bookSearchIndex.map(([url, chapter, section, text]) => ({
    url, chapter, section,
    titleText: `${chapter} ${section}`.toLowerCase(),
    bodyText: text.toLowerCase(),
  }));

  const relevance = (entry, term, shortName) => {
    if (entry.titleText.includes(term)) return 4;
    if (entry.bodyText.includes(term)) return 3;
    if (entry.titleText.includes(shortName)) return 2;
    return Number(entry.bodyText.includes(shortName));
  };

  const updateResults = () => {
    const terms = query.value.toLowerCase().trim().split(/\s+/).filter(Boolean);
    // A chapter often uses the final component of a qualified Lean name.
    const needles = terms.map((term) => [term, term.replace(/^(?:\w+\.)+(\w+'*)$/, "$1")]);
    const matches = [];
    if (terms.length) {
      for (const entry of entries) {
        const scores = needles.map(([term, shortName]) => relevance(entry, term, shortName));
        if (scores.every(Boolean)) {
          matches.push({ entry, score: scores.reduce((sum, score) => sum + score, 0) });
        }
      }
      matches.sort((a, b) => b.score - a.score);
    }
    const items = matches.slice(0, limit).map(({ entry }) => {
      const row = document.createElement("li");
      const link = document.createElement("a");
      link.href = new URL(entry.url, root).href;
      link.textContent = entry.chapter;
      if (entry.section) {
        const detail = document.createElement("span");
        detail.className = "result-section";
        detail.textContent = entry.section;
        link.append(" ", detail);
      }
      row.append(link);
      return row;
    });
    chapters.hidden = terms.length > 0;
    results.replaceChildren(...items);
    count.textContent = !terms.length ? "" : matches.length > limit
      ? `Showing ${limit} of ${matches.length} matches`
      : `${matches.length} ${matches.length === 1 ? "match" : "matches"}`;
  };
  search.hidden = false;
  query.addEventListener("input", updateResults);
  window.addEventListener("pageshow", updateResults);
  updateResults();
})();

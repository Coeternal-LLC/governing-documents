// Keep Verso's highlighted terms, hover information and cross-references intact.
const content = document.querySelector("section.code-content");

function definitions(open) {
  const details = document.createElement("details");
  details.open = open;
  const summary = document.createElement("summary");
  summary.textContent = "Lean definitions";
  details.append(summary);
  return details;
}

// A Proviso document has its headings and sentences in the code. Show them as
// headings and prose, and keep the highlighted source under the definitions.
function layOutProviso() {
  const source = block => block.matches("code.lean.block") ? block.textContent.trim() : "";
  const isArticle = /^article (\w+) "([^"]+)"/;
  if (!Array.from(content.querySelectorAll("code.lean.block")).some(block => isArticle.test(source(block)))) return;
  for (const box of Array.from(content.querySelectorAll(":scope > .code-box"))) box.replaceWith(...box.childNodes);
  const blocks = Array.from(content.children);
  let part;      // the element that takes the prose
  let details;   // the element that takes the source
  function heading(level, text, block) {
    part = document.createElement("div");
    part.className = "mod-doc";
    const title = document.createElement(level);
    title.textContent = text;
    part.append(title);
    block.before(part);
    details = undefined;
  }
  function keep(block) {
    if (!details) {
      details = definitions(false);
      if (part) part.append(details); else block.before(details);
    }
    details.append(block);
  }
  // What comes before the preamble supports the text. Fold it in below the preamble.
  const opening = blocks.findIndex(block => block.querySelector("h2"));
  if (opening > 0) {
    details = definitions(false);
    blocks[opening].after(details);
    details.append(...blocks.splice(0, opening + 1).slice(0, -1));
  }
  for (const block of blocks) {
    const text = source(block);
    const article = text.match(isArticle);
    const clause = text.match(/^clause ([\d.]+) "([^"]+)"/);
    const sentence = text.match(/^"([^"]+)"$/);
    if (article) {
      heading("h3", `${article[1]}. ${article[2]}`, block);
      keep(block);
    } else if (clause) {
      heading("h4", `${clause[1]} ${clause[2]}`, block);
      keep(block);
    } else if (sentence) {
      const item = /^(\d+\.|\(\w+\)) /.test(sentence[1]);
      const last = details ? details.previousElementSibling : part?.lastElementChild;
      if (!item && last?.matches("p.sentences") && !sentence[1].endsWith(":")) {
        last.append(" " + sentence[1]);
      } else {
        const line = document.createElement("p");
        line.className = item ? "list-item" : "sentences";
        line.textContent = sentence[1];
        if (details) details.before(line); else if (part) part.append(line); else block.before(line);
      }
      keep(block);
    } else {
      keep(block);
    }
  }
}

if (content) {
  layOutProviso();
  const clauses = [];
  const articles = [];
  let article;
  let clause;
  for (const child of Array.from(content.children)) {
    const heading = child.querySelector("h4");
    const number = heading?.textContent.match(/^(\d+\.\d+)\s/);
    if (number) {
      clause = document.createElement("section");
      clause.id = "clause-" + number[1].replace(".", "-");
      child.before(clause);
      clause.append(child);
      let details = child.querySelector("details");
      if (!details) {
        details = definitions(true);
        clause.append(details);
      }
      clauses.push({ clause, heading, details, article });
    } else if (child.querySelector("h3")) {
      article = child;
      articles.push(article);
      clause = undefined;
    } else if (clause) {
      clauses.at(-1).details.append(child);
    }
  }

  if (clauses.length) {
    const nav = document.createElement("nav");
    nav.className = "clause-nav";
    nav.setAttribute("aria-label", "Charter clauses");
    const select = document.createElement("select");
    select.setAttribute("aria-label", "Choose a clause");
    for (const {clause, heading} of clauses)
      select.add(new Option(heading.textContent, clause.id));
    select.add(new Option("Full charter", "full-charter"));
    const previous = document.createElement("a");
    const next = document.createElement("a");
    previous.textContent = "Previous";
    next.textContent = "Next";
    nav.append(previous, select, next);
    articles[0].before(nav);
    select.addEventListener("change", () => { location.hash = select.value; });

    function display() {
      let id;
      try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
      const target = document.getElementById(id);
      const index = Math.max(0, clauses.findIndex(({clause, article}) =>
        target && (clause.contains(target) || article.contains(target))));
      const full = id === "full-charter";
      for (const [i, item] of clauses.entries()) {
        item.clause.hidden = !full && i !== index;
        if (target && item.details.contains(target)) item.details.open = true;
      }
      for (const item of articles) item.hidden = !full && item !== clauses[index].article;
      select.value = full ? id : clauses[index].clause.id;
      for (const [link, neighbor] of [[previous, index - 1], [next, index + 1]]) {
        link.hidden = full || !clauses[neighbor];
        if (!link.hidden) link.href = "#" + clauses[neighbor].clause.id;
      }
      if (target && id) target.scrollIntoView({block: "nearest"});
    }
    window.addEventListener("hashchange", display);
    display();
  }
}

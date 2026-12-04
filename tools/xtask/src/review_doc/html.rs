//! The review document as static HTML: one page per top theorem and an
//! index, readable from the file system without a server.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::model::{Page, Unit};
use super::quotes::{Shown, section_key};
use super::requirements::Row;
use super::walk::{Surface, Walk};
use crate::rfc_quotes::cite::Source;

/// The counts a page (or the index) shows for its units.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Source units.
    pub units: usize,
    /// Units that are rules.
    pub rules: usize,
    /// Rules with a quote.
    pub quoted: usize,
    /// Rules without one.
    pub unquoted: usize,
    /// Units that are helpers.
    pub helpers: usize,
    /// Rules with a positive and a negative witness.
    pub witnessed: usize,
    /// Quotes that do not pass the check.
    pub failing: usize,
    /// Lines shown.
    pub lines: usize,
    /// Missing map rows listed.
    pub missing: usize,
}

impl Counts {
    /// The counts of a page.
    pub fn of(page: &Page) -> Self {
        let mut c = Self {
            units: page.units.len(),
            missing: page.missing.len(),
            ..Self::default()
        };
        for unit in &page.units {
            c.lines += unit.end - unit.start + 1;
            c.failing += unit.quotes.iter().filter(|q| !q.ok).count();
            if !unit.is_rule() {
                c.helpers += 1;
                continue;
            }
            c.rules += 1;
            if unit.quotes.is_empty() {
                c.unquoted += 1;
            } else {
                c.quoted += 1;
            }
            if !unit.positive.is_empty() && !unit.negative.is_empty() {
                c.witnessed += 1;
            }
        }
        c
    }
}

/// What every page needs besides its own content.
pub struct Context<'a> {
    /// The tree's top.
    pub top: &'a std::path::Path,
    /// The walk.
    pub walk: &'a Walk,
    /// The requirement map's rows.
    pub rows: &'a [Row],
    /// The pages' labels and slugs, by index.
    pub pages: Vec<(String, String)>,
    /// The tree's commit, as `git describe` would name it, or empty.
    pub commit: String,
}

/// Escapes text for HTML.
pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(c),
        }
    }
    out
}

/// An anchor id from any text.
pub fn anchor(text: &str) -> String {
    text.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect()
}

/// The style of every page: tokens, light and dark.
const STYLE: &str = r"
:root{--bg:#ffffff;--fg:#1b1b1f;--muted:#5b5b66;--border:#d6d6de;--code:#f5f5f8;--rfc:#f3f7ff;--rfc-edge:#3b6fd8;--flag:#8a4b00;--flag-bg:#fff4e0;--bad:#b00020;--link:#1f55c4}
@media (prefers-color-scheme: dark){:root:not([data-theme=light]){--bg:#151518;--fg:#e6e6ea;--muted:#a3a3ae;--border:#3a3a44;--code:#1f1f25;--rfc:#1a2233;--rfc-edge:#7aa2ff;--flag:#ffc46b;--flag-bg:#33270f;--bad:#ff7a8a;--link:#8fb0ff}}
:root[data-theme=dark]{--bg:#151518;--fg:#e6e6ea;--muted:#a3a3ae;--border:#3a3a44;--code:#1f1f25;--rfc:#1a2233;--rfc-edge:#7aa2ff;--flag:#ffc46b;--flag-bg:#33270f;--bad:#ff7a8a;--link:#8fb0ff}
body{background:var(--bg);color:var(--fg);font:15px/1.5 system-ui,sans-serif;margin:0 auto;max-width:1500px;padding:16px}
a{color:var(--link)}
code,pre{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:13px}
pre{background:var(--code);border:1px solid var(--border);border-radius:4px;margin:4px 0;overflow-x:auto;padding:6px 8px;white-space:pre}
pre.rfc{background:var(--rfc);border-left:3px solid var(--rfc-edge);white-space:pre-wrap}
table{border-collapse:collapse;margin:8px 0}
td,th{border:1px solid var(--border);padding:3px 8px;text-align:left;vertical-align:top}
td.n{text-align:right}
.unit{border-top:1px solid var(--border);margin:14px 0;padding-top:8px}
.unit h4{font-size:15px;margin:0 0 4px}
.muted,.where{color:var(--muted);font-size:13px}
.flag{background:var(--flag-bg);border-radius:3px;color:var(--flag);font-size:12px;margin-left:6px;padding:1px 6px}
.bad{color:var(--bad)}
.side{display:grid;gap:12px;grid-template-columns:minmax(0,1fr) minmax(0,1fr)}
@media (max-width:1100px){.side{grid-template-columns:minmax(0,1fr)}}
.ln{color:var(--muted);user-select:none}
";

/// The start of a page.
fn head(out: &mut String, title: &str) {
    let _ = write!(
        out,
        "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\
         <meta name=\"robots\" content=\"noindex, nofollow\">\
         <title>{}</title><style>{STYLE}</style></head><body>\n",
        escape(title)
    );
}

/// Lines of Lean with their line numbers.
fn lean_block(out: &mut String, first: usize, lines: &[String]) {
    out.push_str("<pre class=\"lean\">");
    let width = (first + lines.len()).to_string().len();
    for (k, line) in lines.iter().enumerate() {
        let _ = writeln!(
            out,
            "<span class=\"ln\">{:>width$}  </span>{}",
            first + k,
            escape(line)
        );
    }
    out.push_str("</pre>\n");
}

/// One quote.
fn quote(out: &mut String, q: &Shown) {
    let status = if q.ok {
        escape(&q.status)
    } else {
        format!("<span class=\"bad\">{}</span>", escape(&q.status))
    };
    let _ = write!(
        out,
        "<div class=\"muted\">{} · section {} · {status}",
        escape(&q.citation),
        escape(&q.section)
    );
    if !q.detail.is_empty() {
        let _ = write!(out, ": {}", escape(&q.detail));
    }
    if let Some((file, line, lines)) = &q.found {
        let _ = write!(out, " · rfc/texts/{} line {line}</div>", escape(file));
        let _ = writeln!(
            out,
            "<pre class=\"rfc\">{}</pre>",
            escape(&lines.join("\n"))
        );
    } else {
        let _ = write!(out, " · as the spec quotes it (line {})</div>", q.line);
        let _ = writeln!(
            out,
            "<pre class=\"rfc\">{}</pre>",
            escape(&q.text.join("\n"))
        );
    }
}

/// Names linked to their place in the tree, as text.
fn names(ctx: &Context<'_>, list: &[usize]) -> String {
    if list.is_empty() {
        return "none".to_owned();
    }
    list.iter()
        .map(|&i| {
            let w = &ctx.walk.witnesses[i];
            format!(
                "<code>{}</code> ({}:{})",
                escape(&w.n),
                escape(&super::model::relative(ctx.top, &w.f)),
                w.line
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

/// One unit.
fn unit(out: &mut String, ctx: &Context<'_>, page: usize, u: &Unit) {
    let _ = write!(
        out,
        "<section class=\"unit\" id=\"{}\"><h4><code>{}</code> <span class=\"where\">{} · {} · {}:{}–{} · {} lines</span>",
        anchor(&format!("{}-{}", u.file, u.start)),
        escape(&u.names.join(", ")),
        if u.category == "a" {
            "RFC spec"
        } else {
            "proof form"
        },
        escape(&u.kind),
        escape(&u.file),
        u.start,
        u.end,
        u.end - u.start + 1
    );
    if u.is_rule() && u.quotes.is_empty() {
        out.push_str("<span class=\"flag\">no RFC quote</span>");
    }
    if !u.is_rule() {
        out.push_str("<span class=\"flag\">helper</span>");
    }
    if u.quotes.iter().any(|q| !q.ok) {
        out.push_str("<span class=\"flag\">a quote does not check</span>");
    }
    out.push_str("</h4>\n");
    meta(out, ctx, page, u);
    if u.quotes.is_empty() {
        lean_block(out, u.start, &u.source);
    } else {
        out.push_str("<div class=\"side\"><div>");
        for q in &u.quotes {
            quote(out, q);
        }
        out.push_str("</div><div>");
        lean_block(out, u.start, &u.source);
        out.push_str("</div></div>");
    }
    out.push_str("</section>\n");
}

/// A unit's witnesses, map rows and reach.
fn meta(out: &mut String, ctx: &Context<'_>, page: usize, u: &Unit) {
    out.push_str("<div class=\"muted\">");
    for passage in &u.unread {
        let _ = write!(
            out,
            "Line {}: text in quotation marks that rfc-quotes does not read as a quote ({}).<br>",
            passage.line,
            escape(&passage.detail)
        );
    }
    if u.is_rule() {
        let _ = write!(
            out,
            "Positive witnesses: {}. Negative witnesses: {}.<br>",
            names(ctx, &u.positive),
            names(ctx, &u.negative)
        );
    }
    if !u.rows.is_empty() {
        let rows: Vec<String> = u
            .rows
            .iter()
            .map(|&i| {
                let r = &ctx.rows[i];
                format!("{} {}", escape(&r.document), escape(&r.id))
            })
            .collect();
        let _ = write!(out, "Requirement map: states {}.<br>", rows.join("; "));
    }
    let others: Vec<&str> = u
        .pages
        .iter()
        .filter(|&&p| p != page)
        .map(|&p| ctx.pages[p].0.as_str())
        .collect();
    let _ = write!(out, "First reached from <code>{}</code>", escape(&u.from));
    if !others.is_empty() {
        let _ = write!(out, "; also reached by {}", escape(&others.join(", ")));
    }
    out.push_str(".</div>\n");
}

/// A page's rules by document, then by section (its sort key, its
/// name).
type Documents<'p> = BTreeMap<Source, BTreeMap<Vec<(u8, u64, String)>, (String, Vec<&'p Unit>)>>;

/// The rules of a page, grouped by document and section.
fn by_document(page: &Page) -> Documents<'_> {
    let mut out: Documents<'_> = BTreeMap::new();
    for u in &page.units {
        let Some(q) = u.primary().filter(|_| u.is_rule()) else {
            continue;
        };
        out.entry(q.source.clone())
            .or_default()
            .entry(section_key(&q.section))
            .or_insert_with(|| (q.section.clone(), Vec::new()))
            .1
            .push(u);
    }
    out
}

/// A row of the counts table.
fn count_row(out: &mut String, name: &str, value: usize, note: &str) {
    let _ = writeln!(
        out,
        "<tr><td>{name}</td><td class=\"n\">{value}</td><td class=\"muted\">{note}</td></tr>"
    );
}

/// The counts table of a page.
fn counts_table(out: &mut String, c: &Counts, s: &Surface) {
    out.push_str("<table>\n");
    count_row(
        out,
        "Rules",
        c.rules,
        "proposition-valued, quoting an RFC, or named by the requirement map",
    );
    count_row(out, "Rules with an RFC quote", c.quoted, "");
    count_row(out, "Rules with no RFC quote", c.unquoted, "flagged");
    count_row(
        out,
        "Rules with a positive and a negative witness",
        c.witnessed,
        "",
    );
    count_row(
        out,
        "Helpers",
        c.helpers,
        "reached definitions that are not rules; flagged",
    );
    count_row(
        out,
        "Requirement-map rows listed as missing",
        c.missing,
        "in the documents whose rules this theorem reaches",
    );
    count_row(out, "Quotes that do not check", c.failing, "");
    count_row(out, "Source units", c.units, "rules and helpers");
    count_row(
        out,
        "Lines shown",
        c.lines,
        "equals the two line counts below",
    );
    count_row(
        out,
        "RFC spec declarations",
        s.a_decls,
        "trusted-surface measure (a)",
    );
    count_row(
        out,
        "RFC spec lines",
        s.a_lines,
        "trusted-surface measure (a)",
    );
    count_row(
        out,
        "Proof-form declarations",
        s.b_decls,
        "trusted-surface measure (b)",
    );
    count_row(
        out,
        "Proof-form lines",
        s.b_lines,
        "trusted-surface measure (b)",
    );
    count_row(
        out,
        "Translation declarations reached",
        s.c_decls,
        "trusted through Aeneas; not shown",
    );
    out.push_str("</table>\n");
}

/// One page.
pub fn page(ctx: &Context<'_>, index: usize, p: &Page) -> String {
    let mut out = String::new();
    head(&mut out, &format!("{} review", p.label));
    let c = Counts::of(p);
    let _ = writeln!(
        out,
        "<p><a href=\"index.html\">Index</a></p><h1>{}: what the top theorem asks a reviewer to read</h1>\
         <p>Top theorem <code>{}</code>, {}:{}. Generated by <code>cargo xtask review-doc</code> from the tree{}. \
         Private verification material.</p>",
        escape(&p.label),
        escape(&p.root),
        escape(&p.file),
        p.line,
        if ctx.commit.is_empty() {
            String::new()
        } else {
            format!(" at {}", escape(&ctx.commit))
        }
    );
    lean_block(&mut out, p.line, &p.statement);
    out.push_str("<h2>Counts</h2>\n");
    counts_table(&mut out, &c, &p.surface);
    let docs = by_document(p);
    contents(&mut out, &docs, &c);
    out.push_str("<h2 id=\"rules\">Rules by RFC and section</h2>\n");
    for (source, sections) in &docs {
        let _ = writeln!(
            out,
            "<h3 id=\"{}\">{}</h3>",
            anchor(&source.to_string()),
            escape(&source.to_string())
        );
        for (name, units) in sections.values() {
            let _ = writeln!(
                out,
                "<h4 class=\"muted\">{} section {}</h4>",
                escape(&source.to_string()),
                escape(name)
            );
            for u in units {
                unit(&mut out, ctx, index, u);
            }
        }
    }
    rest(&mut out, ctx, index, p);
    out.push_str("</body></html>\n");
    out
}

/// The contents list of a page.
fn contents(out: &mut String, docs: &Documents<'_>, c: &Counts) {
    out.push_str("<h2>Contents</h2><ul>\n");
    for (source, sections) in docs {
        let n: usize = sections.values().map(|(_, u)| u.len()).sum();
        let _ = writeln!(
            out,
            "<li><a href=\"#{}\">{}</a>: {n} rules</li>",
            anchor(&source.to_string()),
            escape(&source.to_string())
        );
    }
    let _ = writeln!(
        out,
        "<li><a href=\"#unquoted\">Rules with no RFC quote</a>: {}</li>\
         <li><a href=\"#helpers\">Helpers</a>: {}</li>\
         <li><a href=\"#missing\">Requirement-map rows listed as missing</a>: {}</li></ul>",
        c.unquoted, c.helpers, c.missing
    );
}

/// The flagged parts of a page: rules with no quote, helpers, missing rows.
fn rest(out: &mut String, ctx: &Context<'_>, index: usize, p: &Page) {
    out.push_str("<h2 id=\"unquoted\">Rules with no RFC quote</h2>\n<p class=\"muted\">Proposition-valued definitions (or rules the requirement map names) with no RFC quote in them or in the comments right above them. By file and line.</p>\n");
    for u in p
        .units
        .iter()
        .filter(|u| u.is_rule() && u.quotes.is_empty())
    {
        unit(out, ctx, index, u);
    }
    out.push_str("<h2 id=\"helpers\">Helpers</h2>\n<p class=\"muted\">Reached definitions that are not rules: not proposition-valued, no RFC quote, not named by the requirement map. A reviewer still reads them: each must do what its name says. By file and line.</p>\n");
    for u in p.units.iter().filter(|u| !u.is_rule()) {
        unit(out, ctx, index, u);
    }
    out.push_str("<h2 id=\"missing\">Requirement-map rows listed as missing</h2>\n<p class=\"muted\">Rows of <code>tools/lean/requirements</code> marked <code>missing</code>, of the documents (RFC 1122: the summary tables) for which this theorem reaches the most stated rules of any top theorem.</p>\n<table><tr><th>Document</th><th>ID</th><th>Requirement</th><th>Note in the map</th><th>Row</th></tr>\n");
    for &i in &p.missing {
        missing_row(out, &ctx.rows[i]);
    }
    out.push_str("</table>\n");
    if p.elsewhere.is_empty() {
        return;
    }
    out.push_str("<p class=\"muted\">This theorem also reaches stated rules of these documents, whose missing rows are listed where more of their rules are reached:</p><ul>\n");
    for (group, count, pages) in &p.elsewhere {
        let links: Vec<String> = pages
            .iter()
            .map(|&q| {
                let (label, slug) = &ctx.pages[q];
                format!(
                    "<a href=\"{}.html#missing\">{}</a>",
                    escape(slug),
                    escape(label)
                )
            })
            .collect();
        let _ = writeln!(
            out,
            "<li>{}: {count} missing rows, listed on {}</li>",
            escape(group),
            links.join(", ")
        );
    }
    out.push_str("</ul>\n");
}

/// One missing row.
pub fn missing_row(out: &mut String, r: &Row) {
    let _ = writeln!(
        out,
        "<tr><td>{}</td><td>{}</td><td>{}</td><td>{}</td><td class=\"muted\">{}:{}</td></tr>",
        escape(&r.document),
        escape(&r.id),
        escape(&r.text),
        escape(&r.note),
        escape(&r.file),
        r.line
    );
}

/// The index.
pub fn index(ctx: &Context<'_>, pages: &[Page], union: &Surface, unassigned: &[usize]) -> String {
    let mut out = String::new();
    head(&mut out, "Review document");
    let _ = writeln!(
        out,
        "<h1>Review document</h1><p>What a human reviewer reads to trust the top theorems: every \
         definition their statements reach, by RFC and section. Generated by <code>cargo xtask review-doc</code> \
         from the tree{}. Private verification material.</p>",
        if ctx.commit.is_empty() {
            String::new()
        } else {
            format!(" at {}", escape(&ctx.commit))
        }
    );
    out.push_str("<table><tr><th>Page</th><th>Top theorem</th><th>Rules</th><th>Quoted</th><th>No quote</th><th>Helpers</th><th>Missing rows</th><th>RFC spec lines</th><th>Form lines</th><th>RFC spec decls</th><th>Form decls</th></tr>\n");
    for p in pages {
        let c = Counts::of(p);
        let s = &p.surface;
        let _ = writeln!(
            out,
            "<tr><td><a href=\"{}.html\">{}</a></td><td><code>{}</code></td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td></tr>",
            escape(&p.slug),
            escape(&p.label),
            escape(&p.root),
            c.rules,
            c.quoted,
            c.unquoted,
            c.helpers,
            c.missing,
            s.a_lines,
            s.b_lines,
            s.a_decls,
            s.b_decls
        );
    }
    let _ = writeln!(
        out,
        "<tr><td colspan=\"7\">Union of all top theorems (each line once)</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td><td class=\"n\">{}</td></tr></table>",
        union.a_lines, union.b_lines, union.a_decls, union.b_decls
    );
    out.push_str(METHOD);
    let _ = writeln!(
        out,
        "<h2>Missing rows in documents no top theorem reaches</h2><p class=\"muted\">{} rows; their documents' stated rules are reached by none of the theorems above.</p><table><tr><th>Document</th><th>ID</th><th>Requirement</th><th>Note in the map</th><th>Row</th></tr>",
        unassigned.len()
    );
    for &i in unassigned {
        missing_row(&mut out, &ctx.rows[i]);
    }
    out.push_str("</table></body></html>\n");
    out
}

/// How the document is made, on the index.
const METHOD: &str = "<h2>How it is made</h2><ul>\
<li><b>Reached.</b> From each top theorem, the constants in its statement (not its proof), then, transitively, the type and value of every definition, structure, inductive and instance reached in hand-written modules. Theorems reached are not followed. The generated translation, the Aeneas library and Lean/Mathlib are not followed and not shown. This is the walk of the trusted-surface measure (crm trusted-surface-20261124), and the line and declaration counts are computed the same way: lines are the union, per file, of the declarations' source ranges.</li>\
<li><b>Units.</b> Reached declarations whose ranges overlap are shown together, once, as a run of source lines. Every reached line is shown exactly once per page.</li>\
<li><b>Rule.</b> A unit with a proposition-valued declaration, an RFC quote, or a declaration the requirement map names as stating a requirement. <b>Helper</b>: any other unit.</li>\
<li><b>Quotes.</b> Read and checked by the code of <code>cargo xtask rfc-quotes</code> against <code>rfc/texts</code>. A quote belongs to the declaration that holds it, or, in a comment between declarations, to the next one. Quotes in module doc comments (<code>/-! -/</code>) belong to none. Where the check finds the quote in its cited section, the page shows the vendored text's own lines; otherwise the quote as the spec writes it.</li>\
<li><b>Order.</b> Rules by the document and section of their first passing quote (the section where the vendored text has it).</li>\
<li><b>Witnesses.</b> Theorems in hand-written modules with no hypothesis whose conclusion applies the rule (through and, exists and not) to at least one concrete explicit argument: positive when it states the rule holds, negative under a not.</li>\
<li><b>Missing rows.</b> Rows of the requirement map marked <code>missing</code>, grouped by document (for RFC 1122, by summary table) and listed on the page whose theorem reaches the most distinct stated rules of that group (every such page on a tie); the other pages that reach some of its stated rules point to it.</li></ul>\n";

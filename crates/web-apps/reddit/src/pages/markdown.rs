//! What users wrote, as HTML.

use super::Page;
use super::parts::icon;
use crate::{host, no_address, serves};
use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use fictionet_web_app_common::escape;

struct Markup<'a> {
    site: &'a crate::Reddit,
    links: BTreeMap<String, Target<'a>>,
}

#[derive(Clone, Copy)]
struct Target<'a> {
    url: &'a str,
    title: Option<&'a str>,
}

/// How deep quotes, lists and marks can be nested in a text.
const NESTED: usize = 6;

/// How many marks are tried as the end of one that began. It keeps a long
/// text of nothing but marks from being slow.
const ENDS: usize = 100;

/// The longest address of a link with a text of its own, for the same reason.
const ADDRESS: usize = 2_000;

impl Page<'_> {
    /// Collect reference links first so that the definition may follow the link.
    pub(super) fn markdown(&self, text: &str) -> String {
        let mut markup = Markup {
            site: self.site,
            links: BTreeMap::new(),
        };
        let mut lines: Vec<_> = text.lines().collect();
        let mut in_code = None;
        for line in &mut lines {
            if let Some(open) = in_code {
                if closes(line, open) {
                    in_code = None;
                }
            } else if !line.starts_with("    ") {
                in_code = fence(line.trim_start());
                if let Some((label, url)) = line
                    .trim()
                    .strip_prefix('[')
                    .and_then(|rest| rest.split_once("]:"))
                    && !label.is_empty()
                    && !label.contains(['[', ']'])
                    && let Some(target) = target(url.trim())
                {
                    markup.links.entry(label.to_lowercase()).or_insert(target);
                    *line = "";
                }
            }
        }
        markup.blocks(&lines, 0)
    }

    /// One line, without reference definitions.
    pub(super) fn marks(&self, text: &str) -> String {
        Markup {
            site: self.site,
            links: BTreeMap::new(),
        }
        .marks(text)
    }
}

impl Markup<'_> {
    fn blocks(&self, lines: &[&str], depth: usize) -> String {
        let mut html = String::new();
        let mut rest = lines;
        while let [line, after @ ..] = rest {
            // How many of the lines from here on `is` holds for.
            let run = |is: &dyn Fn(&str) -> bool| {
                let end = rest.iter().position(|line| !is(line));
                end.unwrap_or(rest.len())
            };
            let bare = line.trim_start();
            let taken = if bare.is_empty() {
                1
            } else if let Some(open) = fence(bare).filter(|_| !line.starts_with("    ")) {
                let end = after.iter().position(|line| closes(line, open));
                let code = &after[..end.unwrap_or(after.len())];
                html += &code_block(code.iter().copied());
                (code.len() + 2).min(rest.len())
            } else if line.starts_with("    ") {
                let count = run(&|line| line.starts_with("    "));
                html += &code_block(rest[..count].iter().map(|line| &line[4..]));
                count
            } else if is_rule(bare) {
                html += "<hr>";
                1
            } else if quote(bare) && depth < NESTED {
                let count = run(&|line| quote(line.trim_start()));
                let inner: Vec<_> = rest[..count]
                    .iter()
                    .map(|line| {
                        let inner = &line.trim_start()[1..];
                        inner.strip_prefix(' ').unwrap_or(inner)
                    })
                    .collect();
                html += "<blockquote>";
                html += &self.blocks(&inner, depth + 1);
                html += "</blockquote>";
                count
            } else if let Some((numbered, _)) = item(line).filter(|_| depth < NESTED) {
                let count = list(rest, numbered);
                html += &self.items(&rest[..count], numbered, depth + 1);
                count
            } else if let Some((level, text)) = heading(bare) {
                html.extend(["<", level, ">", &self.marks(text), "</", level, ">"]);
                1
            } else if let Some(level) = after.first().and_then(|line| underline(line)) {
                html.extend([
                    "<",
                    level,
                    ">",
                    &self.marks(bare.trim_end()),
                    "</",
                    level,
                    ">",
                ]);
                2
            } else if is_table(rest) {
                let count = run(&|line| line.contains('|'));
                html += &self.table(&rest[..count]);
                count
            } else {
                let more = (1..rest.len()).position(|at| {
                    let line = rest[at];
                    let bare = line.trim_start();
                    bare.is_empty()
                        || is_table(&rest[at..])
                        || fence(bare).is_some()
                        || is_rule(bare)
                        || (depth < NESTED && (quote(bare) || item(line).is_some()))
                        || heading(bare).is_some()
                });
                let count = 1 + more.unwrap_or(after.len());
                html.extend(["<p>", &self.marks(&paragraph(&rest[..count])), "</p>"]);
                count
            };
            rest = &rest[taken..];
        }
        html
    }

    /// The list that `lines` are.
    fn items(&self, lines: &[&str], numbered: bool, depth: usize) -> String {
        let items: String = items(lines, numbered)
            .iter()
            .map(|lines| match lines[..] {
                [line] => format!("<li>{}</li>", self.marks(line)),
                _ => format!("<li>{}</li>", self.blocks(lines, depth)),
            })
            .collect();
        let tag = if numbered { "ol" } else { "ul" };
        format!("<{tag}>{items}</{tag}>")
    }

    /// The table that `lines` are: the head, the line under it, and the rows.
    /// Every row is as wide as the head.
    fn table(&self, lines: &[&str]) -> String {
        let alignment = cells(lines[1]);
        let row = |line: &str, tag: &str| {
            let cells = cells(line).into_iter().chain(core::iter::repeat(""));
            let mut html = "<tr>".to_owned();
            for (cell, marker) in cells.zip(&alignment) {
                let align = match (marker.starts_with(':'), marker.ends_with(':')) {
                    (true, true) => " class=\"center\"",
                    (false, true) => " class=\"right\"",
                    _ => "",
                };
                html.extend(["<", tag, align, ">", &self.marks(cell), "</", tag, ">"]);
            }
            html + "</tr>"
        };
        let rows: String = lines[2..].iter().map(|line| row(line, "td")).collect();
        format!(
            "<div class=\"table\"><table><thead>{}</thead><tbody>{rows}</tbody></table></div>",
            row(lines[0], "th")
        )
    }

    /// `text` on one line: bold, italics, code, links, and the names of
    /// communities and users that there are.
    fn marks(&self, text: &str) -> String {
        self.marked(text, 0, false)
    }

    /// The same `depth` marks deep. In a link there is no other.
    fn marked(&self, text: &str, depth: usize, in_link: bool) -> String {
        let mut html = String::new();
        let mut rest = text;
        let mut before = ' ';
        while let Some(first) = rest.chars().next() {
            let mark = match first {
                '\\' => rest[1..].chars().next().and_then(|c| {
                    let shown = escape(c.encode_utf8(&mut [0; 4]));
                    c.is_ascii_punctuation().then_some((shown, 2))
                }),
                '`' => Some(code(rest)),
                '\n' => Some(("<br>".into(), 1)),
                '&' => entity(rest),
                '>' if depth < NESTED => spoiler(rest).map(|inside| {
                    let shown = self.marked(inside, depth + 1, in_link);
                    let html = format!(
                        "<span class=\"spoiler-text\" tabindex=\"0\"><span>{shown}</span></span>"
                    );
                    (html, inside.len() + 4)
                }),
                '^' if depth < NESTED => superscript(rest).map(|(inside, len)| {
                    let shown = self.marked(inside, depth + 1, in_link);
                    (format!("<sup>{shown}</sup>"), len)
                }),
                '*' | '_' if depth < NESTED => {
                    let marked = |text: &str| self.marked(text, depth + 1, in_link);
                    stressed(rest, first, before, marked)
                }
                '~' if depth < NESTED => struck(rest).map(|(inner, length)| {
                    let inner = self.marked(inner, depth + 1, in_link);
                    (format!("<del>{inner}</del>"), length)
                }),
                _ if in_link => None,
                '[' => self.named_link(rest, depth),
                'h' if !before.is_alphanumeric() => bare_link(rest),
                '/' | 'r' | 'u' if !before.is_alphanumeric() && before != '/' => self.mention(rest),
                _ => None,
            };
            let (shown, length) = mark.unwrap_or_else(|| {
                let shown = escape(first.encode_utf8(&mut [0; 4]));
                (shown, first.len_utf8())
            });
            html += &shown;
            before = rest[..length].chars().next_back().unwrap_or(' ');
            rest = &rest[length..];
        }
        html
    }

    fn named_link(&self, text: &str, depth: usize) -> Option<(String, usize)> {
        let end = 1 + text[1..].find(['[', ']'])?;
        let label = &text[1..end];
        if label.is_empty() {
            return None;
        }
        let after = text[end..].strip_prefix(']')?;
        let (target, length) = if let Some(rest) = after.strip_prefix('(') {
            let mut outside = outside_brackets();
            let close = rest
                .char_indices()
                .take(ADDRESS)
                .find(|&(_, c)| outside(c))?
                .0;
            (target(&rest[..close])?, close)
        } else {
            let rest = after.strip_prefix('[')?;
            let key = &rest[..rest.find(['[', ']'])?];
            if !rest[key.len()..].starts_with(']') {
                return None;
            }
            let id = if key.is_empty() { label } else { key };
            (*self.links.get(&id.to_lowercase())?, key.len())
        };
        let shown = self.marked(label, depth, true);
        let mut html = link(target.url, &shown);
        if let Some(title) = target.title {
            html.insert_str(2, &format!(" title=\"{}\"", escape(title)));
        }
        Some((html, end + length + 3))
    }

    /// The name of a community or user at the start of `text`, like `r/all`,
    /// and its length.
    fn mention(&self, text: &str) -> Option<(String, usize)> {
        let bare = text.strip_prefix('/').unwrap_or(text);
        let name = bare
            .strip_prefix("r/")
            .or_else(|| bare.strip_prefix("u/"))?;
        let letter = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
        let name = &name[..name.find(|c| !letter(c)).unwrap_or(name.len())];
        let there = if bare.starts_with('r') {
            name.eq_ignore_ascii_case("all") || self.site.community(name).is_ok()
        } else {
            self.site.user(name).is_ok()
        };
        let length = text.len() - bare.len() + 2 + name.len();
        let path = format!("/{}/", &bare[..2 + name.len()]);
        there.then(|| (link(&path, &text[..length]), length))
    }
}

/// The bold or italic text at the start of `text`, and its length. `first` is
/// the letter it is marked with, `before` the one before it, and `marked` shows
/// what is inside.
fn stressed(
    text: &str,
    first: char,
    before: char,
    marked: impl Fn(&str) -> String,
) -> Option<(String, usize)> {
    let double = text[1..].starts_with(first);
    let mark = &text[..if double { 2 } else { 1 }];
    let inner = &text[mark.len()..];
    if inner.starts_with(char::is_whitespace) || (first == '_' && before.is_alphanumeric()) {
        return None;
    }
    let mut at = 0;
    for _ in 0..ENDS {
        at += inner[at..].find(['`', first])?;
        let rest = &inner[at..];
        if rest.starts_with('`') {
            // What is marked in code is no mark.
            at += code(rest).1;
            continue;
        }
        if !rest.starts_with(mark) {
            at += 1;
            continue;
        }
        let another = rest[mark.len()..].starts_with(first);
        // Of three marks the first ends what is italic in what is bold.
        let end = at + usize::from(double && another && inner[..at].contains(first));
        let after = &inner[end + mark.len()..];
        let last = inner[..end].chars().next_back();
        let ends = last
            .is_some_and(|last| !last.is_whitespace() && (double || (!another && last != first)))
            && (first == '*' || !after.starts_with(char::is_alphanumeric));
        if ends {
            let tag = if double { "strong" } else { "em" };
            let shown = marked(&inner[..end]);
            return Some((format!("<{tag}>{shown}</{tag}>"), end + 2 * mark.len()));
        }
        at += mark.len();
    }
    None
}

/// The text between `~~` and `~~` at the start of `text`, and the length of
/// it all.
fn struck(text: &str) -> Option<(&str, usize)> {
    let (inner, _) = text.strip_prefix("~~")?.split_once("~~")?;
    let good = !inner.is_empty() && inner.trim() == inner;
    good.then_some((inner, inner.len() + 4))
}

/// Whether a table starts at the first of `lines`: under its head is a line of
/// dashes, with as many cells.
fn is_table(lines: &[&str]) -> bool {
    let [head, under, ..] = lines else {
        return false;
    };
    let dashes = |cell: &&str| {
        let cell = cell.strip_prefix(':').unwrap_or(cell);
        let cell = cell.strip_suffix(':').unwrap_or(cell);
        !cell.is_empty() && cell.bytes().all(|octet| octet == b'-')
    };
    let under_cells = cells(under);
    head.contains('|')
        && under.contains('|')
        && under_cells.iter().all(dashes)
        && under_cells.len() == cells(head).len()
}

/// The cells of a line of a table. A `|` after a backslash is no border.
fn cells(line: &str) -> Vec<&str> {
    let line = line.trim();
    let line = line.strip_prefix('|').unwrap_or(line);
    let mut cells = Vec::new();
    let mut start = 0;
    for (at, _) in line.match_indices('|') {
        if !line[..at].ends_with('\\') {
            cells.push(line[start..at].trim());
            start = at + 1;
        }
    }
    // After the last border is a cell only if something is in it.
    if !line[start..].is_empty() {
        cells.push(line[start..].trim());
    }
    cells
}

/// A link can name a local path or a web address, with an optional title.
fn target(value: &str) -> Option<Target<'_>> {
    if value.len() > ADDRESS {
        return None;
    }
    let end = value.find(char::is_whitespace).unwrap_or(value.len());
    let url = &value[..end];
    let path = url.starts_with('/') && !url.starts_with("//") && !url.contains(no_address);
    if !path && host(url).is_none() {
        return None;
    }
    let title = value[end..].trim();
    let title = match title.chars().next() {
        None => None,
        Some(c @ ('"' | '\'' | '(')) => {
            let end = if c == '(' { ')' } else { c };
            Some(title[1..].strip_suffix(end)?)
        }
        _ => return None,
    };
    Some(Target { url, title })
}

/// Whether each letter of an address closes a bracket that it did not open.
fn outside_brackets() -> impl FnMut(char) -> bool {
    let mut open = 0;
    move |c| {
        open += i32::from(c == '(') - i32::from(c == ')');
        open < 0
    }
}

/// The link at the start of `text`, and its length. A sentence can go on or
/// end after it, and so can one in brackets.
fn bare_link(text: &str) -> Option<(String, usize)> {
    let name = text.strip_prefix("https://");
    let name = name.or_else(|| text.strip_prefix("http://"))?;
    if name.starts_with(['/', '?', '#']) {
        return None;
    }
    let mut outside = outside_brackets();
    let end = text.find(|c| outside(c) || no_address(c) || "<>\"`".contains(c));
    let url = text[..end.unwrap_or(text.len())].trim_end_matches(|c| ".,;:!?*_'".contains(c));
    host(url)?;
    Some((link(url, &escape(url)), url.len()))
}

/// The code between backticks at the start of `text`, and its length. Without
/// as many backticks at its end it is only the backticks.
fn code(text: &str) -> (String, usize) {
    let after = text.trim_start_matches('`');
    let ticks = &text[..text.len() - after.len()];
    match after.split_once(ticks) {
        Some((code, _)) => {
            let shown = format!("<code>{}</code>", escape(code.trim()));
            (shown, code.len() + 2 * ticks.len())
        }
        None => (ticks.to_owned(), ticks.len()),
    }
}

fn code_block<'a>(lines: impl Iterator<Item = &'a str>) -> String {
    let code: Vec<_> = lines.collect();
    format!("<pre><code>{}</code></pre>", escape(&code.join("\n")))
}

/// A fence closes only at the same kind of mark, at least as long.
fn fence(line: &str) -> Option<&str> {
    let first = line.chars().next()?;
    if !matches!(first, '`' | '~') {
        return None;
    }
    let after = line.trim_start_matches(first);
    let mark = &line[..line.len() - after.len()];
    (mark.len() >= 3 && !after.contains(first)).then_some(mark)
}

fn closes(line: &str, open: &str) -> bool {
    let line = line.trim();
    line.starts_with(open) && line.bytes().all(|b| b == open.as_bytes()[0])
}

fn quote(line: &str) -> bool {
    line.starts_with('>') && !line.starts_with(">!")
}

fn underline(line: &str) -> Option<&'static str> {
    let line = line.trim();
    let mark = line.chars().next()?;
    let level = match mark {
        '=' => "h1",
        '-' => "h2",
        _ => return None,
    };
    line.trim_matches(mark).is_empty().then_some(level)
}

fn paragraph(lines: &[&str]) -> String {
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        let slashes = line.len() - line.trim_end_matches('\\').len();
        if i + 1 == lines.len() {
            out.push_str(line.trim());
        } else if slashes % 2 == 1 {
            out.push_str(line[..line.len() - 1].trim_start());
            out.push('\n');
        } else {
            out.push_str(line.trim());
            out.push(if line.ends_with("  ") { '\n' } else { ' ' });
        }
    }
    out
}

/// Keep only a complete character reference. The browser resolves it as
/// text. Code and attributes always go through the normal escaping.
fn entity(text: &str) -> Option<(String, usize)> {
    let end = text.bytes().take(34).position(|b| b == b';')?;
    let name = &text[1..end];
    let valid = if let Some(hex) = name.strip_prefix("#x").or_else(|| name.strip_prefix("#X")) {
        !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit())
    } else if let Some(decimal) = name.strip_prefix('#') {
        !decimal.is_empty() && decimal.bytes().all(|b| b.is_ascii_digit())
    } else {
        !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric())
    };
    valid.then(|| (text[..=end].to_owned(), end + 1))
}

fn spoiler(text: &str) -> Option<&str> {
    let (inside, _) = text.strip_prefix(">!")?.split_once("!<")?;
    (!inside.is_empty()).then_some(inside)
}

fn superscript(text: &str) -> Option<(&str, usize)> {
    let word = &text[1..];
    if let Some(rest) = word.strip_prefix('(') {
        let mut outside = outside_brackets();
        let end = rest.find(&mut outside)?;
        return (end > 0).then_some((&rest[..end], end + 3));
    }
    let end = word.find(char::is_whitespace).unwrap_or(word.len());
    (end > 0).then_some((&word[..end], end + 1))
}

/// Whether `line` is a line across the text: three dashes, stars or
/// underscores, or more.
fn is_rule(line: &str) -> bool {
    let marks: Vec<_> = line.chars().filter(|c| !c.is_whitespace()).collect();
    marks.len() >= 3
        && matches!(marks[0], '-' | '*' | '_')
        && marks.iter().all(|mark| *mark == marks[0])
}

/// How many of `lines` the list has that the first of them starts.
fn list(lines: &[&str], numbered: bool) -> usize {
    let inside = |line: &&&str| {
        line.trim().is_empty()
            || line.starts_with(' ')
            || item(line).is_some_and(|(its, _)| its == numbered)
    };
    let count = lines.iter().take_while(inside).count();
    let last = lines[..count]
        .iter()
        .rposition(|line| !line.trim().is_empty());
    last.map_or(0, |last| last + 1)
}

/// The items of the list that `lines` are, each as its lines. A line that
/// starts no item belongs to the item above it.
fn items<'a>(lines: &[&'a str], numbered: bool) -> Vec<Vec<&'a str>> {
    let indent = |line: &str| line.bytes().take_while(|&octet| octet == b' ').count();
    let own = lines.first().map_or(0, |line| indent(line));
    let inside = own + if numbered { 3 } else { 2 };
    let mut items: Vec<Vec<&str>> = Vec::new();
    for line in lines {
        match (item(line).filter(|_| indent(line) <= own), items.last_mut()) {
            (Some((_, text)), _) => items.push(vec![text]),
            (None, Some(last)) => last.push(&line[indent(line).min(inside)..]),
            (None, None) => {}
        }
    }
    items
}

/// The rules in the `description` of a community, which are the items of its
/// numbered lists: the first line of each, and the longer text under it, which
/// may be empty. Before them the lines that are no rules.
pub fn rules(description: &str) -> (Vec<&str>, Vec<(&str, String)>) {
    let lines: Vec<_> = description.lines().collect();
    let (mut about, mut rules) = (Vec::new(), Vec::new());
    let mut rest = &lines[..];
    while let [line, after @ ..] = rest {
        let Some((numbered, _)) = item(line) else {
            about.push(*line);
            rest = after;
            continue;
        };
        let (list, after) = rest.split_at(list(rest, numbered));
        if numbered {
            rules.extend(items(list, numbered).iter().map(|lines| {
                let longer = lines[1..].join("\n");
                let longer = longer.trim_end().trim_start_matches('\n');
                (lines[0], longer.to_owned())
            }));
        } else {
            about.extend(list);
        }
        rest = after;
    }
    (about, rules)
}

/// The level and the text of the heading that `line` is.
fn heading(line: &str) -> Option<(&'static str, &str)> {
    let text = line.trim_start_matches('#');
    let level = line.len() - text.len();
    let text = text.strip_prefix(' ')?.trim();
    let tag = ["h1", "h2", "h3", "h4", "h5", "h6"].get(level.checked_sub(1)?)?;
    (!text.is_empty()).then_some((*tag, text))
}

/// Whether the item of a list that `line` starts is numbered, and its text.
fn item(line: &str) -> Option<(bool, &str)> {
    let line = line.trim_start_matches(' ');
    if let Some(text) = line.strip_prefix(['-', '*', '+']) {
        return Some((false, text.strip_prefix(' ')?.trim()));
    }
    let text = line.trim_start_matches(|c: char| c.is_ascii_digit());
    let numbered = (1..=3).contains(&(line.len() - text.len()));
    let text = text.strip_prefix(['.', ')'])?.strip_prefix(' ')?;
    numbered.then_some((true, text.trim()))
}

/// A link to `url`, a path or what [`host`] can read. An address of this site
/// becomes a path, so that whoever looks at the page stays on it.
fn link(url: &str, shown: &str) -> String {
    let own = host(url).filter(|name| serves(name));
    let path = own
        .and_then(|name| url.split_once(name))
        .map(|(_, path)| path);
    let path = match path {
        Some("") => "/",
        Some(path) if path.starts_with('/') && !path.starts_with("//") => path,
        _ => url,
    };
    format!(
        "<a href=\"{}\" rel=\"nofollow noreferrer\">{shown}</a>",
        escape(path)
    )
}

/// The link of a post, which shows its site. `class` says how.
pub fn outside(url: &str, class: &str) -> String {
    let shown = escape(host(url).unwrap_or(url));
    let shown = match class {
        "" => format!("{shown}{}", icon("outside")),
        _ => format!("{}<span>{shown}</span>", icon("link")),
    };
    link(url, &shown).replacen("<a ", &format!("<a class=\"outside{class}\" "), 1)
}

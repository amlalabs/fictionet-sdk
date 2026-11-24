//! The requirement map (`core/verification/rfc-requirements`): its rows,
//! read from the `#rfc_requirement` commands of its `Rfc*.lean` files.

use std::fs;
use std::io;
use std::path::Path;

/// The folder of the map's files, from the tree's top.
pub const MAP: &str = "core/verification/rfc-requirements/RfcRequirements";

/// What a row says of its requirement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// These rfc/ rules state it.
    Stated(Vec<String>),
    /// No rule states it.
    Missing,
    /// It does not apply, for this reason.
    NotApplicable(String),
}

/// One row of the map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    /// The document (`RFC 1122`).
    pub document: String,
    /// The requirement's ID in it (`table 2.5 row 5`, `MUST-58`, `s12`).
    pub id: String,
    /// The requirement's text.
    pub text: String,
    /// What the row says.
    pub outcome: Outcome,
    /// The `--` comment right above the row (a `partial:` note).
    pub note: String,
    /// The map file, from the tree's top.
    pub file: String,
    /// The row's line.
    pub line: usize,
}

impl Row {
    /// The group of rows the row is in: its document, and for an ID of
    /// the form `table <n> row <m>`, that table.
    pub fn group(&self) -> String {
        let mut words = self.id.split_whitespace();
        match (words.next(), words.next(), words.next()) {
            (Some("table"), Some(table), Some("row")) => {
                format!("{} table {table}", self.document)
            }
            _ => self.document.clone(),
        }
    }
}

/// Every row of the map under `top`, by file name and line.
pub fn read(top: &Path) -> io::Result<Vec<Row>> {
    let folder = top.join(MAP);
    let mut files: Vec<_> = fs::read_dir(&folder)?
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|name| {
            name.starts_with("Rfc") && Path::new(name).extension().is_some_and(|e| e == "lean")
        })
        .collect();
    files.sort();
    let mut rows = Vec::new();
    for name in files {
        let text = fs::read_to_string(folder.join(&name))?;
        rows.extend(parse(&format!("{MAP}/{name}"), &text)?);
    }
    Ok(rows)
}

/// The rows of one map file.
pub fn parse(file: &str, text: &str) -> io::Result<Vec<Row>> {
    let lines: Vec<&str> = text.lines().collect();
    let mut rows = Vec::new();
    let mut note: Vec<&str> = Vec::new();
    let mut at = 0;
    while at < lines.len() {
        let line = lines[at];
        if line.trim_start().starts_with("/-") {
            // A block comment: nothing in it is a row.
            while at < lines.len() && !lines[at].contains("-/") {
                at += 1;
            }
            at += 1;
            note.clear();
            continue;
        }
        if let Some(comment) = line.strip_prefix("--") {
            note.push(comment.trim());
            at += 1;
            continue;
        }
        if !line.starts_with("#rfc_requirement ") {
            note.clear();
            at += 1;
            continue;
        }
        let start = at;
        let mut command = String::from(line);
        at += 1;
        while at < lines.len() && lines[at].starts_with(char::is_whitespace) {
            command.push('\n');
            command.push_str(lines[at]);
            at += 1;
        }
        let row = row(&command)
            .map_err(|why| io::Error::other(format!("{file}:{}: {why}", start + 1)))?;
        rows.push(Row {
            note: note.join(" "),
            file: file.to_owned(),
            line: start + 1,
            ..row
        });
        note.clear();
    }
    Ok(rows)
}

/// A token of a command: a string literal or a word.
#[derive(Debug, PartialEq, Eq)]
enum Token {
    Str(String),
    Word(String),
}

/// The tokens of a command.
fn tokens(command: &str) -> Result<Vec<Token>, String> {
    let mut out = Vec::new();
    let mut chars = command.chars().peekable();
    while let Some(&c) = chars.peek() {
        if c.is_whitespace() {
            chars.next();
        } else if c == '"' {
            chars.next();
            let mut s = String::new();
            loop {
                match chars.next() {
                    None => return Err("a string that never ends".to_owned()),
                    Some('"') => break,
                    Some('\\') => match chars.next() {
                        Some('n') => s.push('\n'),
                        Some('t') => s.push('\t'),
                        Some(other) => s.push(other),
                        None => return Err("a string that never ends".to_owned()),
                    },
                    Some(other) => s.push(other),
                }
            }
            out.push(Token::Str(s));
        } else {
            let mut w = String::new();
            while let Some(&c) = chars.peek() {
                if c.is_whitespace() || c == '"' {
                    break;
                }
                w.push(c);
                chars.next();
            }
            out.push(Token::Word(w));
        }
    }
    Ok(out)
}

/// One row from its command's text (`note`, `file` and `line` left empty).
fn row(command: &str) -> Result<Row, String> {
    let tokens = tokens(command)?;
    let word = |i: usize| match tokens.get(i) {
        Some(Token::Word(w)) => Some(w.as_str()),
        _ => None,
    };
    let string = |i: usize| match tokens.get(i) {
        Some(Token::Str(s)) => Ok(s.clone()),
        _ => Err(format!("expected a string as token {}", i + 1)),
    };
    if word(0) != Some("#rfc_requirement") || word(4) != Some("=>") {
        return Err("expected #rfc_requirement \"<doc>\" \"<id>\" \"<text>\" => ...".to_owned());
    }
    let outcome = match word(5) {
        Some("missing") => Outcome::Missing,
        Some("not_applicable") => Outcome::NotApplicable(string(6)?),
        Some("stated") => {
            let names: Vec<String> = (6..tokens.len())
                .map(|i| word(i).map(str::to_owned).ok_or("a string among the rules"))
                .collect::<Result<_, _>>()?;
            if names.is_empty() {
                return Err("stated with no rule".to_owned());
            }
            Outcome::Stated(names)
        }
        _ => return Err("expected stated, missing or not_applicable".to_owned()),
    };
    Ok(Row {
        document: string(1)?,
        id: string(2)?,
        text: string(3)?,
        outcome,
        note: String::new(),
        file: String::new(),
        line: 0,
    })
}

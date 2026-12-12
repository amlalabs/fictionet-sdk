//! Reading the sources: the files of a tree, and the comments and code of
//! Rust and Lean text.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};

/// Folders never read: version control, build output, Lake's packages.
const SKIPPED: [&str; 4] = [".git", "target", ".lake", "node_modules"];

/// Every file under `folder` with extension `extension`, sorted, the
/// skipped folders left out.
pub fn files(folder: &Path, extension: &str) -> io::Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    walk(folder, extension, &mut found)?;
    found.sort();
    Ok(found)
}

fn walk(folder: &Path, extension: &str, found: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let path = entry?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            if !SKIPPED.contains(&name) {
                walk(&path, extension, found)?;
            }
        } else if path.extension().is_some_and(|e| e == extension) {
            found.push(path);
        }
    }
    Ok(())
}

/// `path` relative to `root`, with `/` between its parts.
pub fn shown(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
}

/// One comment: the line it starts on (from 1) and its text.
pub struct Comment {
    pub line: usize,
    pub text: String,
}

/// Rust `text` split in two: its code with every comment and string or
/// character literal blanked (line breaks kept, so line numbers stay), and
/// its comments.
pub fn rust(text: &str) -> (String, Vec<Comment>) {
    let chars: Vec<char> = text.chars().collect();
    let mut code = String::with_capacity(text.len());
    let mut comments = Vec::new();
    let mut line = 1;
    let mut i = 0;
    while i < chars.len() {
        let end = rust_token_end(&chars, i);
        let piece: String = chars[i..end].iter().collect();
        match chars[i] {
            '/' if end > i + 1 => {
                comments.push(Comment {
                    line,
                    text: piece.clone(),
                });
                blank(&piece, &mut code);
            }
            '"' | '\'' | 'r' | 'b' if end > i + 1 => blank(&piece, &mut code),
            _ => code.push_str(&piece),
        }
        line += piece.matches('\n').count();
        i = end;
    }
    (code, comments)
}

/// Where the Rust token starting at `i` ends, for the tokens `rust` sets
/// apart (comments and literals); `i + 1` for anything else.
fn rust_token_end(chars: &[char], i: usize) -> usize {
    let at = |k: usize| chars.get(k).copied().unwrap_or('\0');
    let word_before = i > 0 && (chars[i - 1].is_alphanumeric() || chars[i - 1] == '_');
    match (at(i), at(i + 1)) {
        ('/', '/') => find(chars, i, &['\n']).unwrap_or(chars.len()),
        ('/', '*') => block_end(chars, i, ('/', '*'), ('*', '/')),
        ('"', _) => string_end(chars, i + 1),
        ('\'', '\\') => find(chars, i + 2, &['\'']).map_or(chars.len(), |k| k + 1),
        ('\'', c) if c != '\0' && at(i + 2) == '\'' => i + 3,
        ('r' | 'b', _) if !word_before => raw_end(chars, i).unwrap_or(i + 1),
        _ => i + 1,
    }
}

/// The end of a raw or byte string starting at `i` (`r"`, `r#"`, `b"`,
/// `br#"`), if one starts there.
fn raw_end(chars: &[char], i: usize) -> Option<usize> {
    let mut k = i;
    if chars.get(k) == Some(&'b') {
        k += 1;
    }
    let raw = chars.get(k) == Some(&'r');
    if raw {
        k += 1;
    }
    let mut hashes = 0;
    while raw && chars.get(k) == Some(&'#') {
        hashes += 1;
        k += 1;
    }
    if chars.get(k) != Some(&'"') || k == i {
        return None;
    }
    if !raw {
        return Some(string_end(chars, k + 1));
    }
    let mut j = k + 1;
    while j < chars.len() {
        if chars[j] == '"' && (1..=hashes).all(|h| chars.get(j + h) == Some(&'#')) {
            return Some(j + 1 + hashes);
        }
        j += 1;
    }
    Some(chars.len())
}

/// The end of a string whose text starts at `i`, after its closing quote.
const fn string_end(chars: &[char], mut i: usize) -> usize {
    while i < chars.len() {
        match chars[i] {
            '\\' => i += 2,
            '"' => return i + 1,
            _ => i += 1,
        }
    }
    chars.len()
}

/// The end of a nested block comment that starts at `i`.
fn block_end(chars: &[char], i: usize, open: (char, char), close: (char, char)) -> usize {
    let mut depth = 0usize;
    let mut k = i;
    while k + 1 < chars.len() {
        if (chars[k], chars[k + 1]) == open {
            depth += 1;
            k += 2;
        } else if (chars[k], chars[k + 1]) == close {
            depth -= 1;
            k += 2;
            if depth == 0 {
                return k;
            }
        } else {
            k += 1;
        }
    }
    chars.len()
}

/// The first place from `i` holding one of `wanted`.
fn find(chars: &[char], i: usize, wanted: &[char]) -> Option<usize> {
    (i..chars.len()).find(|&k| wanted.contains(&chars[k]))
}

/// Spaces for `piece`, its line breaks kept.
fn blank(piece: &str, code: &mut String) {
    for c in piece.chars() {
        code.push(if c == '\n' { '\n' } else { ' ' });
    }
}

/// Lean `text` split into code and comments: `--` to the end of the line and nested
/// `/- ... -/` blocks (doc and module comments too), string literals
/// skipped.
pub fn lean(text: &str) -> (String, Vec<Comment>) {
    lean_parts(text, false)
}

/// Lean source with comments blanked and literals preserved.
pub fn lean_code(text: &str) -> String {
    lean_parts(text, true).0
}

fn lean_parts(text: &str, keep_literals: bool) -> (String, Vec<Comment>) {
    let chars: Vec<char> = text.chars().collect();
    let mut code = String::with_capacity(text.len());
    let mut comments = Vec::new();
    let mut line = 1;
    let mut i = 0;
    while i < chars.len() {
        let end = match (chars[i], chars.get(i + 1).copied().unwrap_or('\0')) {
            ('-', '-') => find(&chars, i, &['\n']).unwrap_or(chars.len()),
            ('/', '-') => block_end(&chars, i, ('/', '-'), ('-', '/')),
            ('"', _) => string_end(&chars, i + 1),
            _ => i + 1,
        };
        let piece: String = chars[i..end].iter().collect();
        if chars[i] != '"' && end > i + 1 {
            comments.push(Comment {
                line,
                text: piece.clone(),
            });
            blank(&piece, &mut code);
        } else if chars[i] == '"' && !keep_literals {
            blank(&piece, &mut code);
        } else {
            code.push_str(&piece);
        }
        line += piece.matches('\n').count();
        i = end;
    }
    (code, comments)
}

/// The identifiers in code (letters, digits and `_`, not starting with a
/// digit), each with its line and byte position.
pub fn identifiers(code: &str) -> Vec<(usize, usize, &str)> {
    let mut found = Vec::new();
    let mut line_start = 0;
    for (index, line) in code.split_inclusive('\n').enumerate() {
        let mut start = None;
        for (at, c) in line.char_indices().chain([(line.len(), ' ')]) {
            let part = c.is_alphanumeric() || c == '_';
            match (start, part) {
                (None, true) => start = Some(at),
                (Some(s), false) => {
                    let word = &line[s..at];
                    if !word.starts_with(|c: char| c.is_ascii_digit()) {
                        found.push((index + 1, line_start + s, word));
                    }
                    start = None;
                }
                _ => {}
            }
        }
        line_start += line.len();
    }
    found
}

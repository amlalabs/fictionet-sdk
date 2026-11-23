//! `cargo xtask lemma-index` builds the lemma index, a listing of every
//! declaration in the tree's built Lean packages (`xtask/LemmaIndex.lean`
//! reads it from the `.olean` files), and `cargo xtask lemmas` searches it,
//! so a proof can start from an existing lemma that is close.

use std::cmp::Reverse;
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;

use serde::Deserialize;

/// Where `lemma-index` writes and `lemmas` reads, from the workspace root,
/// unless `--out`, `--index` or `FICTIONET_LEMMA_INDEX` says otherwise.
const DEFAULT_INDEX: &str = "target/lemma-index";

/// The environment variable naming the index `lemmas` reads.
const INDEX_VARIABLE: &str = "FICTIONET_LEMMA_INDEX";

/// The hits `lemmas` prints unless `--limit` says otherwise.
const DEFAULT_LIMIT: usize = 20;

/// `cargo xtask lemma-index [--out <folder>] [--jobs <n>]`.
pub fn index_command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut out = root.join(DEFAULT_INDEX);
    let mut jobs = thread::available_parallelism().map_or(4, usize::from);
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--out") => {
                out = PathBuf::from(
                    arguments
                        .next()
                        .ok_or_else(|| Error::other("--out needs a folder"))?,
                );
            }
            Some("--jobs") => {
                jobs = arguments
                    .next()
                    .and_then(|n| n.to_str().and_then(|n| n.parse().ok()))
                    .ok_or_else(|| Error::other("--jobs needs a number"))?;
            }
            Some("--help" | "-h") => return writeln!(io::stdout().lock(), "{USAGE}"),
            _ => {
                return Err(Error::other(format!(
                    "unexpected argument {}; use --help for usage",
                    argument.to_string_lossy()
                )));
            }
        }
    }
    let aeneas = env::var_os("AENEAS_LEAN").ok_or_else(|| {
        Error::other("set AENEAS_LEAN to the Aeneas Lean library the packages were built with")
    })?;
    let mut commit = crate::git(root, &["rev-parse", "HEAD"], None)?;
    if !crate::git(
        root,
        &["status", "--porcelain", "--untracked-files=no"],
        None,
    )?
    .is_empty()
    {
        commit.push_str("-dirty");
    }
    fs::create_dir_all(&out)?;
    let out = fs::canonicalize(&out)?;
    let script = root.join("xtask/LemmaIndex.lean");
    // In a package folder, so that elan picks the pinned toolchain.
    let status = Command::new("lean")
        .current_dir(root.join("core/verification"))
        .arg("--run")
        .arg(&script)
        .arg("all")
        .arg(&script)
        .arg(root)
        .arg(&out)
        .arg(aeneas)
        .arg(jobs.to_string())
        .arg(&commit)
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err(Error::other(format!("lean --run LemmaIndex.lean {status}")))
    }
}

/// One declaration of the index (`xtask/LemmaIndex.lean` says what each field
/// holds).
#[derive(Debug, Deserialize)]
struct Declaration {
    name: String,
    kind: String,
    #[serde(rename = "type")]
    statement: String,
    file: String,
    line: u64,
    mentions: Vec<String>,
    #[serde(default)]
    private: bool,
    #[serde(default)]
    simp: bool,
    #[serde(default)]
    doc: Option<String>,
}

/// What `lemmas` was asked.
#[derive(Debug, Default)]
struct Query {
    /// The words searched for in names, statements and doc strings.
    words: Vec<String>,
    /// Constants every statement found must mention.
    mentions: Vec<String>,
    /// The kinds kept; empty keeps all.
    kinds: Vec<String>,
}

/// How a declaration matched a query: the ranking, best first, is by
/// `tier`, then `score`, then the shorter statement.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    /// 2 when every word is in the name, 1 when every word is in the name
    /// or the statement (a word that names a constant: among the constants
    /// the statement mentions), 0 otherwise.
    tier: u8,
    /// The words found.
    found: usize,
    /// Points for where each word was found (`word_score`).
    score: u32,
    /// Theorems before other declarations of the same score.
    theorem: bool,
    /// Shorter statements first.
    shorter: Reverse<usize>,
}

/// Whether `name` is `constant` or ends in `.constant`, by name components:
/// `Tcp.find` names `FictionetLayerTcp.Tcp.find`.
fn names(name: &str, constant: &str) -> bool {
    name == constant
        || name
            .strip_suffix(constant)
            .is_some_and(|before| before.ends_with('.'))
}

/// The points one lowercased word earns, and whether it was in the name:
/// the name's last component (100), a component of the name (60), part of
/// the name (40), a constant the statement mentions (20), part of the last
/// component of one (15), part of the statement (10), of the doc string (3).
fn word_score(declaration: &Declaration, name: &str, word: &str) -> Option<(u32, bool)> {
    let last = name.rsplit('.').next().unwrap_or(name);
    if last == word {
        return Some((100, true));
    }
    if name.split(['.', '_']).any(|part| part == word) || word.contains('.') && names(name, word) {
        return Some((60, true));
    }
    if name.contains(word) {
        return Some((40, true));
    }
    if declaration
        .mentions
        .iter()
        .any(|constant| names(&constant.to_lowercase(), word))
    {
        return Some((20, false));
    }
    // `append` finds `HAppend.hAppend` (`++`), `kept` finds `Machines.Calls.Kept`.
    if declaration.mentions.iter().any(|constant| {
        constant
            .rsplit('.')
            .next()
            .is_some_and(|last| last.to_lowercase().contains(word))
    }) {
        return Some((15, false));
    }
    if declaration.statement.to_lowercase().contains(word) {
        return Some((10, false));
    }
    if declaration
        .doc
        .as_ref()
        .is_some_and(|doc| doc.to_lowercase().contains(word))
    {
        return Some((3, false));
    }
    None
}

/// How the declaration matches the query, or `None` when it does not.
fn rank(declaration: &Declaration, query: &Query) -> Option<Rank> {
    if !query.kinds.is_empty() && !query.kinds.contains(&declaration.kind) {
        return None;
    }
    if !query.mentions.iter().all(|constant| {
        declaration
            .mentions
            .iter()
            .any(|mentioned| names(mentioned, constant))
    }) {
        return None;
    }
    let name = declaration.name.to_lowercase();
    let mut found = 0;
    let mut score = 0;
    let mut in_name = 0;
    for word in &query.words {
        if let Some((points, named)) = word_score(declaration, &name, word) {
            found += 1;
            score += points;
            in_name += usize::from(named);
        }
    }
    if found == 0 && !query.words.is_empty() {
        return None;
    }
    let all = found == query.words.len();
    let tier = if all && in_name == found && found > 0 {
        2
    } else {
        u8::from(all)
    };
    Some(Rank {
        tier,
        found,
        score,
        theorem: declaration.kind == "theorem",
        shorter: Reverse(declaration.statement.len()),
    })
}

/// The index folder: `--index`, else `FICTIONET_LEMMA_INDEX`, else the default.
fn index_folder(root: &Path, chosen: Option<PathBuf>) -> PathBuf {
    chosen
        .or_else(|| env::var_os(INDEX_VARIABLE).map(PathBuf::from))
        .unwrap_or_else(|| root.join(DEFAULT_INDEX))
}

/// Reads the declarations of one index file.
fn read(file: &Path) -> io::Result<Vec<Declaration>> {
    let text = fs::read_to_string(file).map_err(|error| {
        Error::other(format!(
            "{}: {error}; build the index with `cargo xtask lemma-index` or set {INDEX_VARIABLE}",
            file.display()
        ))
    })?;
    text.lines()
        .map(|line| {
            serde_json::from_str(line)
                .map_err(|error| Error::other(format!("{}: {error}", file.display())))
        })
        .collect()
}

/// The commit an index was made from, as its `meta.json` says.
fn indexed_commit(folder: &Path) -> String {
    fs::read_to_string(folder.join("meta.json"))
        .ok()
        .and_then(|text| serde_json::from_str::<serde_json::Value>(&text).ok())
        .and_then(|meta| meta["commit"].as_str().map(str::to_owned))
        .unwrap_or_else(|| "an unknown commit".to_owned())
}

/// `cargo xtask lemmas [options] [<words>...]`.
pub fn search_command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut query = Query::default();
    let mut chosen = None;
    let mut limit = DEFAULT_LIMIT;
    let mut translation = false;
    let mut full = false;
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        let argument = argument
            .into_string()
            .map_err(|_| Error::other("arguments must be UTF-8"))?;
        let mut value = |flag: &str| {
            arguments
                .next()
                .and_then(|value| value.into_string().ok())
                .ok_or_else(|| Error::other(format!("{flag} needs a value")))
        };
        match argument.as_str() {
            "--mentions" => query.mentions.push(value("--mentions")?),
            "--kind" => query.kinds.push(value("--kind")?),
            "--index" => chosen = Some(PathBuf::from(value("--index")?)),
            "--limit" => {
                limit = value("--limit")?
                    .parse()
                    .map_err(|_| Error::other("--limit needs a number"))?;
            }
            "--translation" => translation = true,
            "--full" => full = true,
            "--help" | "-h" => return writeln!(io::stdout().lock(), "{USAGE}"),
            flag if flag.starts_with("--") => {
                return Err(Error::other(format!(
                    "unexpected option {flag}; use --help for usage"
                )));
            }
            words => query
                .words
                .extend(words.split_whitespace().map(str::to_lowercase)),
        }
    }
    if query.words.is_empty() && query.mentions.is_empty() {
        return Err(Error::other(
            "give words to search for, or --mentions <constant>; use --help for usage",
        ));
    }
    let folder = index_folder(root, chosen);
    let mut declarations = read(&folder.join("lemmas.jsonl"))?;
    if translation {
        declarations.extend(read(&folder.join("translation.jsonl"))?);
    }
    let text = report(&folder, &declarations, &query, limit, full);
    io::stdout().lock().write_all(text.as_bytes())
}

/// The best `limit` hits of the query, best first, each statement cut at 400
/// characters unless `full`.
fn report(
    folder: &Path,
    declarations: &[Declaration],
    query: &Query,
    limit: usize,
    full: bool,
) -> String {
    let mut hits: Vec<(Rank, &Declaration)> = declarations
        .iter()
        .filter_map(|declaration| rank(declaration, query).map(|rank| (rank, declaration)))
        .collect();
    hits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.name.cmp(&b.1.name)));
    let mut text = format!(
        "{} of {} declarations match (index of {}, {})\n",
        hits.len(),
        declarations.len(),
        indexed_commit(folder),
        folder.display()
    );
    for (_, declaration) in hits.iter().take(limit) {
        let statement = if full || declaration.statement.chars().count() <= 400 {
            declaration.statement.clone()
        } else {
            let cut: String = declaration.statement.chars().take(400).collect();
            format!("{cut} …")
        };
        let private = if declaration.private { " private" } else { "" };
        let simp = if declaration.simp { " @[simp]" } else { "" };
        let _ = write!(
            text,
            "\n{} ({}{private}{simp})  {}:{}\n  {statement}\n",
            declaration.name, declaration.kind, declaration.file, declaration.line
        );
    }
    text
}

/// The text `--help` prints for both commands.
pub const USAGE: &str = "cargo xtask lemma-index [--out <folder>] [--jobs <n>]\n\
        List every declaration of every built Lean package in the workspace (each folder\n\
        with a lakefile.lean, read from its .lake/build output) with xtask/LemmaIndex.lean:\n\
        <folder>/lemmas.jsonl (hand-written and pz modules), translation.jsonl (Aeneas\n\
        translations) and meta.json (the commit and the counts per package), one JSON\n\
        object per declaration: name, kind, statement, module, file, line, the constants\n\
        the statement mentions, @[simp], doc string. AENEAS_LEAN must name the Aeneas Lean\n\
        library the packages were built with. The default folder is target/lemma-index;\n\
        <n> packages are read at a time (default: the number of CPUs).\n\
        \n\
        cargo xtask lemmas [--mentions <constant>]... [--kind <kind>]... [--limit <n>]\n\
        \x20                  [--translation] [--full] [--index <folder>] [<words>...]\n\
        Search the lemma index for declarations close to what a proof needs. Each word is\n\
        looked for in the name (best: the last component), then among the constants the\n\
        statement mentions (`Tcp.find` matches FictionetLayerTcp.Tcp.find), then in the\n\
        statement and the doc string. Declarations with every word in the name come\n\
        first, then those with every word somewhere, then the rest by the words found;\n\
        theorems and shorter statements first among equals.\n\
        --mentions <constant>  keep only statements that use the constant (repeatable: all)\n\
        --kind <kind>          keep only theorem, def, abbrev, instance, structure, ...\n\
        --translation          also search the Aeneas translations' declarations\n\
        --full                 print whole statements (else cut at 400 characters)\n\
        --index <folder>       the index to read; default $FICTIONET_LEMMA_INDEX, else\n\
        \x20                      target/lemma-index\n";

#[cfg(test)]
mod tests {
    use super::{Declaration, Query, rank};

    fn declaration(name: &str, kind: &str, statement: &str, mentions: &[&str]) -> Declaration {
        Declaration {
            name: name.to_owned(),
            kind: kind.to_owned(),
            statement: statement.to_owned(),
            file: "f.lean".to_owned(),
            line: 1,
            mentions: mentions.iter().map(|&m| m.to_owned()).collect(),
            private: false,
            simp: false,
            doc: None,
        }
    }

    fn query(words: &[&str], mentions: &[&str]) -> Query {
        Query {
            words: words.iter().map(|&w| w.to_lowercase()).collect(),
            mentions: mentions.iter().map(|&m| m.to_owned()).collect(),
            kinds: Vec::new(),
        }
    }

    #[test]
    fn mentions_match_whole_name_components() {
        let found = declaration("A.find_some", "theorem", "", &["Layer.Tcp.find"]);
        assert!(rank(&found, &query(&[], &["Tcp.find"])).is_some());
        assert!(rank(&found, &query(&[], &["Layer.Tcp.find"])).is_some());
        assert!(rank(&found, &query(&[], &["cp.find"])).is_none());
        assert!(rank(&found, &query(&[], &["Tcp.find", "Other"])).is_none());
    }

    #[test]
    fn names_rank_before_statements() {
        let in_name = declaration("Tcp.lookup_kept", "theorem", "x", &[]);
        let in_statement = declaration("Tcp.other", "theorem", "kept lookup", &[]);
        let q = query(&["lookup", "kept"], &[]);
        assert!(rank(&in_name, &q) > rank(&in_statement, &q));
        let partial = declaration("Tcp.lookup", "theorem", "x", &[]);
        assert!(rank(&in_statement, &q) > rank(&partial, &q));
        assert!(rank(&declaration("Z", "def", "y", &[]), &q).is_none());
    }

    #[test]
    fn mentioned_constants_count_as_statement_hits() {
        let using = declaration("A.b", "theorem", "…", &["Proto.Tcp.find"]);
        let q = query(&["tcp.find"], &[]);
        let found = rank(&using, &q).expect("the mention matches");
        assert_eq!(found.tier, 1);
    }
}

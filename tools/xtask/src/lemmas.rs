//! `cargo xtask lemmas` searches the lemma index of a built tree, so a proof
//! can start from an existing lemma that is close.
//!
//! The index is a build output: every Lean build of the lanes and the gate
//! (`lake-workspace.sh`) builds the `lemmas` facet of `tools/lean/lemmas`, which
//! writes the declarations of each module it built to
//! `<package>/.lake/build/lemmas/<Module path>.jsonl`, and those of the Aeneas
//! Lean library to the root package's `.lake/build/lemmas-library`. Lake makes
//! a module's file again only when the module changed. This command reads the
//! files as they are: there is no indexing step of its own. A module whose
//! source differs from the one its file was made from (by size and hash) is
//! marked stale; a module with no file is counted as not indexed.

use std::cmp::Reverse;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write as _};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread;
use std::time::SystemTime;

use serde::Deserialize;

/// The hits printed unless `--limit` says otherwise.
const DEFAULT_LIMIT: usize = 20;

/// The folder below a package's build output that holds its modules' files.
const LEMMAS: &str = ".lake/build/lemmas";

/// The folder below a root package's build output that holds the files of
/// the modules outside the tree (the Aeneas Lean library).
const LIBRARY: &str = ".lake/build/lemmas-library";

/// The root package of the lane and gate builds (`lake-workspace.sh`).
const LANE_WORKSPACE: &str = ".lake/lane-workspace";

/// The first line of a module's file (`tools/lean/lemmas/LemmaExtract.lean`).
#[derive(Debug, Deserialize)]
struct Header {
    module: String,
    origin: String,
    declarations: usize,
    source_size: u64,
    source_fnv: String,
}

/// One declaration (`tools/lean/lemmas/LemmaExtract.lean` says what each field
/// holds).
#[derive(Debug, Deserialize)]
struct Declaration {
    name: String,
    kind: String,
    #[serde(rename = "type")]
    statement: String,
    line: u64,
    mentions: Vec<String>,
    #[serde(default)]
    concl: Vec<String>,
    #[serde(default)]
    private: bool,
    #[serde(default)]
    simp: bool,
    #[serde(default)]
    doc: Option<String>,
}

/// A module's declarations as its file holds them.
#[derive(Debug)]
struct Module {
    /// Its source file, relative to the tree (for a library module: its path
    /// below the library's folder).
    file: String,
    /// `written`, `pz`, `aeneas` or `library`.
    origin: String,
    /// Whether its source changed since the file was made.
    stale: bool,
    declarations: Vec<Declaration>,
}

/// One module file to read.
struct Pending {
    /// The `.jsonl` file.
    path: PathBuf,
    /// Its module's source file, relative to the tree (shown in hits).
    file: String,
    /// The source as it is now, to compare with the file's header; `None`
    /// for a library module.
    source: Option<PathBuf>,
}

/// The index of a tree: every module file, and what is missing.
#[derive(Debug, Default)]
struct Index {
    modules: Vec<Module>,
    /// Packages with no module file, by folder.
    unbuilt: Vec<String>,
    /// Modules of the other packages with no file, by package folder.
    unindexed: BTreeMap<String, usize>,
    /// Files that could not be read (made by an older `lemma-extract`, or
    /// cut short), with why.
    unreadable: Vec<String>,
}

/// The 64-bit FNV-1a hash of `bytes`, as `LemmaExtract.lean` writes it.
fn fnv1a(bytes: &[u8]) -> String {
    let hash = bytes.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// Reads one module file. A header that does not match the lines after it
/// (a file cut short) is an error.
fn read_module(pending: &Pending) -> io::Result<Module> {
    let context = |error: &dyn std::fmt::Display| {
        Error::other(format!("{}: {error}", pending.path.display()))
    };
    let text = fs::read_to_string(&pending.path).map_err(|error| context(&error))?;
    let mut lines = text.lines();
    let header: Header =
        serde_json::from_str(lines.next().unwrap_or_default()).map_err(|error| context(&error))?;
    let declarations = lines
        .map(serde_json::from_str)
        .collect::<Result<Vec<Declaration>, _>>()
        .map_err(|error| context(&error))?;
    if declarations.len() != header.declarations {
        return Err(context(&format!(
            "the header of {} counts {} declarations, the file holds {}",
            header.module,
            header.declarations,
            declarations.len()
        )));
    }
    let stale = match &pending.source {
        None => false,
        Some(source) => match fs::metadata(source) {
            Ok(metadata) if metadata.len() == header.source_size => {
                fnv1a(&fs::read(source)?) != header.source_fnv
            }
            _ => true,
        },
    };
    Ok(Module {
        file: pending.file.clone(),
        origin: header.origin,
        stale,
        declarations,
    })
}

/// Every `.jsonl` file below `dir`, as (path below `dir`, file).
fn module_files(dir: &Path) -> io::Result<Vec<(PathBuf, PathBuf)>> {
    let mut found = Vec::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(relative) = pending.pop() {
        for entry in fs::read_dir(dir.join(&relative))? {
            let entry = entry?;
            let path = relative.join(entry.file_name());
            if entry.file_type()?.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|ext| ext == "jsonl") {
                found.push((path, entry.path()));
            }
        }
    }
    Ok(found)
}

/// The module files of the tree at `top`: for each package's modules, the
/// file in the package's build output; for the library, the newest file of
/// each module among the root packages' outputs. The index it returns has
/// no modules yet, only what is missing.
fn index_files(top: &Path) -> io::Result<(Vec<Pending>, Index)> {
    let mut files = Vec::new();
    let mut index = Index::default();
    let mut roots = vec![top.join(LANE_WORKSPACE)];
    for package in crate::packages(top)? {
        let folder = top.join(&package.folder);
        let name = package.folder.display().to_string();
        roots.push(folder.clone());
        let lemmas = folder.join(LEMMAS);
        let mut have = 0;
        let mut missing = 0;
        for module in crate::lean_modules(&folder)? {
            let path: PathBuf = module.split('.').collect();
            let file = lemmas.join(&path).with_extension("jsonl");
            if file.is_file() {
                have += 1;
                let source = package.folder.join(&path).with_extension("lean");
                files.push(Pending {
                    path: file,
                    file: source.display().to_string(),
                    source: Some(top.join(source)),
                });
            } else {
                missing += 1;
            }
        }
        if have == 0 {
            index.unbuilt.push(name);
        } else if missing > 0 {
            index.unindexed.insert(name, missing);
        }
    }
    let mut library: BTreeMap<PathBuf, (SystemTime, PathBuf)> = BTreeMap::new();
    for root in roots {
        let dir = root.join(LIBRARY);
        if !dir.is_dir() {
            continue;
        }
        for (relative, path) in module_files(&dir)? {
            let made = fs::metadata(&path)?.modified()?;
            if library
                .get(&relative)
                .is_none_or(|(newest, _)| made > *newest)
            {
                library.insert(relative, (made, path));
            }
        }
    }
    for (relative, (_, path)) in library {
        files.push(Pending {
            path,
            file: relative.with_extension("lean").display().to_string(),
            source: None,
        });
    }
    Ok((files, index))
}

/// Reads the index of the tree at `top`, the files in parallel.
fn read_index(top: &Path) -> io::Result<Index> {
    let (files, mut index) = index_files(top)?;
    let next = Mutex::new(files.iter());
    let read = Mutex::new(Vec::with_capacity(files.len()));
    let workers = thread::available_parallelism()
        .map_or(4, usize::from)
        .min(16);
    thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let Some(pending) = next
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .next()
                    else {
                        break;
                    };
                    let module = read_module(pending);
                    read.lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .push(module);
                }
            });
        }
    });
    for module in read
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
    {
        match module {
            Ok(module) => index.modules.push(module),
            Err(error) => {
                let error = error.to_string();
                let shown = error
                    .strip_prefix(&format!("{}/", top.display()))
                    .map_or_else(|| error.clone(), str::to_owned);
                index.unreadable.push(shown);
            }
        }
    }
    index.unreadable.sort();
    Ok(index)
}

/// What `lemmas` was asked.
#[derive(Debug, Default)]
struct Query {
    /// The words searched for in names, statements and doc strings.
    words: Vec<String>,
    /// Constants every statement found must mention.
    mentions: Vec<String>,
    /// Constants every conclusion found must mention.
    concl: Vec<String>,
    /// Text every statement found must contain, as written.
    text: Vec<String>,
    /// The kinds kept; empty keeps all.
    kinds: Vec<String>,
}

impl Query {
    const fn is_empty(&self) -> bool {
        self.words.is_empty()
            && self.mentions.is_empty()
            && self.concl.is_empty()
            && self.text.is_empty()
    }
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
    let uses = |used: &[String], constants: &[String]| {
        constants
            .iter()
            .all(|constant| used.iter().any(|mentioned| names(mentioned, constant)))
    };
    if !uses(&declaration.mentions, &query.mentions)
        || !uses(&declaration.concl, &query.concl)
        || !query
            .text
            .iter()
            .all(|text| declaration.statement.contains(text.as_str()))
    {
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

/// `cargo xtask lemmas [options] [<words>...]`.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut query = Query::default();
    let mut top = root.to_path_buf();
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
            "--concl" => query.concl.push(value("--concl")?),
            "--text" => query.text.push(value("--text")?),
            "--kind" => query.kinds.push(value("--kind")?),
            "--tree" => top = PathBuf::from(value("--tree")?),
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
    if query.is_empty() {
        return Err(Error::other(
            "give words to search for, or --mentions, --concl or --text; use --help for usage",
        ));
    }
    let index = read_index(&top)?;
    let text = report(&top, &index, &query, limit, translation, full);
    io::stdout().lock().write_all(text.as_bytes())
}

/// What the index covers: modules, stale ones, unbuilt packages.
fn coverage(index: &Index) -> String {
    let mut text = String::new();
    let tree = index
        .modules
        .iter()
        .filter(|module| module.origin != "library")
        .count();
    let _ = writeln!(
        text,
        "index: {tree} modules of the tree, {} of the library; {} packages not built in this tree",
        index.modules.len() - tree,
        index.unbuilt.len()
    );
    let stale: Vec<&str> = index
        .modules
        .iter()
        .filter(|module| module.stale)
        .map(|module| module.file.as_str())
        .collect();
    if !stale.is_empty() {
        let _ = writeln!(
            text,
            "stale (edited since their last build; rebuild for their current statements): {}",
            list(&stale)
        );
    }
    if !index.unreadable.is_empty() {
        let unreadable: Vec<&str> = index.unreadable.iter().map(String::as_str).collect();
        let _ = writeln!(
            text,
            "{} files unreadable, left out (rebuild their packages): {}",
            unreadable.len(),
            list(&unreadable[..unreadable.len().min(3)])
        );
    }
    if !index.unbuilt.is_empty() {
        let unbuilt: Vec<&str> = index.unbuilt.iter().map(String::as_str).collect();
        let _ = writeln!(
            text,
            "not built in this tree (build them with lane-lake.sh to search them): {}",
            list(&unbuilt)
        );
    }
    if !index.unindexed.is_empty() {
        let missing: usize = index.unindexed.values().sum();
        let _ = writeln!(
            text,
            "{missing} modules of {} built packages have no file (no build here compiled them)",
            index.unindexed.len()
        );
    }
    text
}

/// At most 12 items, then how many more.
fn list(items: &[&str]) -> String {
    let shown = items
        .iter()
        .take(12)
        .copied()
        .collect::<Vec<_>>()
        .join(", ");
    if items.len() > 12 {
        format!("{shown} and {} more", items.len() - 12)
    } else {
        shown
    }
}

/// The best `limit` hits of the query, best first, each statement cut at 400
/// characters unless `full`; Aeneas translations only with `translation`.
fn report(
    top: &Path,
    index: &Index,
    query: &Query,
    limit: usize,
    translation: bool,
    full: bool,
) -> String {
    let searched: Vec<&Module> = index
        .modules
        .iter()
        .filter(|module| translation || module.origin != "aeneas")
        .collect();
    let total: usize = searched
        .iter()
        .map(|module| module.declarations.len())
        .sum();
    let mut hits: Vec<(Rank, &Module, &Declaration)> = searched
        .iter()
        .flat_map(|module| {
            module.declarations.iter().filter_map(|declaration| {
                rank(declaration, query).map(|rank| (rank, *module, declaration))
            })
        })
        .collect();
    hits.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.2.name.cmp(&b.2.name)));
    let mut text = format!(
        "{} of {total} declarations match ({})\n{}",
        hits.len(),
        top.display(),
        coverage(index)
    );
    for (_, module, declaration) in hits.iter().take(limit) {
        let statement = if full || declaration.statement.chars().count() <= 400 {
            declaration.statement.clone()
        } else {
            let cut: String = declaration.statement.chars().take(400).collect();
            format!("{cut} …")
        };
        let private = if declaration.private { " private" } else { "" };
        let simp = if declaration.simp { " @[simp]" } else { "" };
        let stale = if module.stale { " stale" } else { "" };
        let place = if module.origin == "library" {
            "Aeneas library: "
        } else {
            ""
        };
        let _ = write!(
            text,
            "\n{} ({}{private}{simp}{stale})  {place}{}:{}\n  {statement}\n",
            declaration.name, declaration.kind, module.file, declaration.line
        );
    }
    text
}

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask lemmas [--mentions <constant>]... [--concl <constant>]... [--text <text>]...\n\
        \x20                  [--kind <kind>]... [--limit <n>] [--translation] [--full] [--tree <folder>]\n\
        \x20                  [<words>...]\n\
        Search the declarations of the built Lean modules for one close to what a proof\n\
        needs. Every Lean build (lane-lake.sh, the gate) leaves each module's declarations in\n\
        its package's .lake/build/lemmas; this reads them as they are, so the index is what\n\
        the tree last built. Each word is looked for in the name (best: the last component),\n\
        then among the constants the statement mentions (`Tcp.find` matches\n\
        FictionetLayerTcp.Tcp.find), then in the statement and the doc string. Declarations\n\
        with every word in the name come first, then those with every word somewhere, then\n\
        the rest by the words found; theorems and shorter statements first among equals.\n\
        --mentions <constant>  keep statements that use the constant (repeatable: all of them)\n\
        --concl <constant>     keep statements whose conclusion (after every ∀ and →) uses it\n\
        --text <text>          keep statements that contain the text as written\n\
        --kind <kind>          keep only theorem, def, abbrev, instance, structure, ...\n\
        --translation          also search the Aeneas translations' declarations\n\
        --full                 print whole statements (else cut at 400 characters)\n\
        --tree <folder>        the built tree to read (default: this one)\n\
        A hit marked stale is from a module edited since its last build.\n";

#[cfg(test)]
mod tests {
    use super::{Declaration, Query, fnv1a, rank};

    fn declaration(name: &str, kind: &str, statement: &str, mentions: &[&str]) -> Declaration {
        Declaration {
            name: name.to_owned(),
            kind: kind.to_owned(),
            statement: statement.to_owned(),
            line: 1,
            mentions: mentions.iter().map(|&m| m.to_owned()).collect(),
            concl: Vec::new(),
            private: false,
            simp: false,
            doc: None,
        }
    }

    fn query(words: &[&str], mentions: &[&str]) -> Query {
        Query {
            words: words.iter().map(|&w| w.to_lowercase()).collect(),
            mentions: mentions.iter().map(|&m| m.to_owned()).collect(),
            ..Query::default()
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
    fn conclusions_and_text_filter() {
        let mut found = declaration("A.b", "theorem", "x ≤ 65535", &["Nat", "LE.le", "P"]);
        found.concl = vec!["LE.le".to_owned()];
        let mut q = Query {
            concl: vec!["LE.le".to_owned()],
            ..Query::default()
        };
        assert!(rank(&found, &q).is_some());
        q.concl = vec!["P".to_owned()];
        assert!(rank(&found, &q).is_none());
        q.concl.clear();
        q.text = vec!["≤ 65535".to_owned()];
        assert!(rank(&found, &q).is_some());
        q.text = vec!["< 65535".to_owned()];
        assert!(rank(&found, &q).is_none());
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

    #[test]
    fn fnv1a_matches_the_reference_values() {
        // The FNV-1a test vectors (draft-eastlake-fnv, appendix C).
        assert_eq!(fnv1a(b""), "cbf29ce484222325");
        assert_eq!(fnv1a(b"a"), "af63dc4c8601ec8c");
        assert_eq!(fnv1a(b"foobar"), "85944171f73967e8");
    }
}

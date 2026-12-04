//! The vendored texts against `rfc/texts/SHA256SUMS`: a quote is checked
//! against a text, so the text itself must be the one vendored.

use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use sha2::{Digest, Sha256};

/// The file that lists each vendored text with its SHA-256.
const SUMS: &str = "SHA256SUMS";

/// Files of the folder that are not texts.
const NOT_TEXTS: [&str; 2] = [SUMS, "README.md"];

/// What is wrong with the texts in `folder`: a listed file that is missing or
/// whose SHA-256 differs, a file that is not listed, or an unreadable line.
pub fn problems(folder: &Path) -> io::Result<Vec<String>> {
    let listing = fs::read_to_string(folder.join(SUMS)).map_err(|error| {
        io::Error::new(
            error.kind(),
            format!("{}: {error}", folder.join(SUMS).display()),
        )
    })?;
    let mut problems = Vec::new();
    let mut listed = Vec::new();
    for (number, line) in listing.lines().enumerate() {
        let Some((sum, name)) = line.split_once("  ") else {
            problems.push(format!("{SUMS}:{}: not `<sha256>  <file>`", number + 1));
            continue;
        };
        listed.push(name.to_owned());
        match fs::read(folder.join(name)) {
            Ok(bytes) => {
                let found = Sha256::digest(&bytes)
                    .iter()
                    .fold(String::new(), |mut hex, byte| {
                        let _ = write!(hex, "{byte:02x}");
                        hex
                    });
                if found != sum {
                    problems.push(format!("{name}: SHA-256 {found}, {SUMS} says {sum}"));
                }
            }
            Err(error) => problems.push(format!("{name}: listed in {SUMS} but {error}")),
        }
    }
    for entry in fs::read_dir(folder)? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if !NOT_TEXTS.contains(&name.as_str()) && !listed.contains(&name) {
            problems.push(format!("{name}: not listed in {SUMS}"));
        }
    }
    problems.sort();
    Ok(problems)
}

//! The decoder against the QPACK Offline Interop corpus (qpackers/qifs):
//! every encoded file of every encoder decodes to the header lists of the
//! QIF it was made from, under the table capacity and blocked-stream limit
//! its name gives (RFC 9204 sections 2.1.2, 2.2.1, 3.2, 4.3 and 4.5). And
//! the other way: what this crate's emitters encode from each QIF decodes
//! back to it.
//!
//! The netbsd QIF, each encoder's files for it and the malformed inputs
//! are in `tests/data/qifs`, and those tests always run. The rest of the
//! corpus (119 MB) is not kept here: point `FICTIONET_QIFS` at a checkout
//! of <https://github.com/qpackers/qifs> and run the `full_` tests with
//! `--ignored`.

mod memory;
mod support;

use std::path::{Path, PathBuf};

use fictionet_proto_qpack::decoder::Excess;
use support::encoder::Encoder;
use support::{Field, Interop, Order, Run, blocks, corpus, qif, vendored, write_blocks};

/// One encoded file: its path, the QIF it encodes, and the settings its
/// name gives (`<qif>.out.<capacity>.<blocked>.<ack mode>`).
struct Encoded {
    path: PathBuf,
    qif: String,
    capacity: usize,
    blocked: usize,
    /// Whether the encoder took every section and insert as acknowledged
    /// once written (ack mode 1), so it may rely on the decoder having
    /// read the file in order.
    immediate_ack: bool,
}

fn encoded(dir: &Path) -> Vec<Encoded> {
    let mut found = Vec::new();
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
        .map(|entry| entry.expect("entry").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().unwrap().to_str().unwrap().to_owned();
        let Some((qif, settings)) = name.split_once(".out.") else {
            continue;
        };
        let parts: Vec<&str> = settings.split('.').collect();
        assert_eq!(parts.len(), 3, "settings in {name}");
        found.push(Encoded {
            path,
            qif: qif.to_owned(),
            capacity: parts[0].parse().expect("capacity"),
            blocked: parts[1].parse().expect("blocked streams"),
            immediate_ack: parts[2] == "1",
        });
    }
    found
}

/// Compares decoded streams with the QIF's header lists; the encoders
/// number streams from 1, one per header list.
fn compare(
    what: &str,
    lists: &std::collections::BTreeMap<u64, Vec<Field>>,
    expected: &[Vec<Field>],
    failures: &mut Vec<String>,
) {
    let streams: Vec<u64> = lists.keys().copied().collect();
    let wanted: Vec<u64> = (1..=expected.len() as u64).collect();
    if streams != wanted {
        failures.push(format!("{what}: streams {streams:?}"));
        return;
    }
    for (index, list) in lists.values().enumerate() {
        if *list != expected[index] {
            failures.push(format!(
                "{what}: stream {} decodes to {} lines, {} expected; first difference at {:?}",
                index + 1,
                list.len(),
                expected[index].len(),
                list.iter()
                    .zip(&expected[index])
                    .position(|(got, want)| got != want)
            ));
        }
    }
}

/// Every file one encoder made decodes to its QIF, stream by stream: in
/// file order, and, where the file allows blocked streams and the encoder
/// waited for acknowledgments, with each section delivered before the
/// encoder octets that precede it. An encoder in immediate-ack mode took
/// inserts as acknowledged that a swapped decoder has not read, so it may
/// evict past what the Required Insert Count encoding can span (section
/// 4.5.1.1 relies on section 2.1.1's MUST NOT evict unacknowledged
/// entries); those files are decoded in file order only.
///
/// Returns how many files were decoded.
fn encoder_corpus(root: &Path, encoder: &str) -> usize {
    let dir = root.join("encoded/qpack-06").join(encoder);
    let files = encoded(&dir);
    assert!(
        !files.is_empty(),
        "{} holds no encoded files",
        dir.display()
    );
    let mut failures = Vec::new();
    let mut resumed = 0;
    for file in &files {
        let expected = qif(&root.join("qifs").join(format!("{}.qif", file.qif)));
        let orders: &[Order] = if file.blocked > 1 && !file.immediate_ack {
            &[Order::File, Order::Swapped]
        } else {
            &[Order::File]
        };
        for &order in orders {
            let mut interop = Interop::draft(file.capacity, file.blocked, Excess::Reject);
            let run = interop.run_in(&blocks(&file.path), order);
            resumed += interop.resumed;
            let what = format!("{} ({order:?})", file.path.display());
            match run {
                Run::Decoded(lists) => compare(&what, &lists, &expected, &mut failures),
                Run::Failed(why) => failures.push(format!("{what}: {why}")),
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} files from {encoder} disagree:\n{}",
        failures.len(),
        files.len(),
        failures.join("\n")
    );
    // A file with blocked streams allowed, a dynamic table and an encoder
    // that waits for acknowledgments is swapped, and the section of each
    // swapped pair that references the new entries is held.
    let swaps = files
        .iter()
        .any(|file| file.blocked > 1 && file.capacity > 0 && !file.immediate_ack);
    assert!(
        !swaps || resumed > 0,
        "{encoder}: no swapped section was held"
    );
    files.len()
}

const ENCODERS: [&str; 6] = ["f5", "ls-qpack", "nghttp3", "proxygen", "qthingey", "quinn"];

#[test]
fn qifs_netbsd_every_encoder() {
    for encoder in ENCODERS {
        let decoded = encoder_corpus(&vendored(), encoder);
        // f5 and proxygen made no files at capacity 0: 12 files, else 16.
        assert!(decoded >= 12, "{encoder}: {decoded} files");
    }
}

#[test]
#[ignore = "reads the whole qifs corpus: FICTIONET_QIFS=<qifs checkout> cargo test -- --ignored"]
fn full_qifs_every_encoder() {
    for encoder in ENCODERS {
        encoder_corpus(&corpus(), encoder);
    }
}

/// The corpus's malformed inputs. Each names what the RFC makes of it.
fn error_file(name: &str) -> Run {
    let path = vendored().join("encoded/errors").join(name);
    Interop::new(4096, 100, Excess::Reject).run(&blocks(&path))
}

fn fails(name: &str) {
    match error_file(name) {
        Run::Failed(_) => {}
        Run::Decoded(lists) => panic!("{name} decoded to {lists:?}"),
    }
}

// err1 to err3, err6 to err8: a prefix, integer or string that ends early
// (sections 4.1.1, 4.1.2 and 4.5.1). Section 4.5: the field section is the
// whole HEADERS payload, so the decoder must fail it.
#[test]
fn qifs_errors_truncated() {
    for name in ["err1", "err2", "err3", "err6", "err7", "err8"] {
        fails(name);
    }
}

// err4: Required Insert Count 0 with the Sign bit set makes Base negative
// (section 4.5.1.2: MUST treat as QPACK_DECOMPRESSION_FAILED).
#[test]
fn qifs_errors_negative_base() {
    fails("err4");
}

// err5: a dynamic name reference in a section whose Required Insert Count
// is 0 (section 3.2.5 / 2.2.3: MUST treat as QPACK_DECOMPRESSION_FAILED).
#[test]
fn qifs_errors_dynamic_reference_without_entries() {
    fails("err5");
}

// err9 (`c0`) and err10 (`fe`) are Indexed Field Lines of static entries 0
// and 62, which exist (Appendix A). They are valid QPACK; the corpus keeps
// them beside the errors, and they decode.
#[test]
fn qifs_errors_valid_static_indexes() {
    for (name, line) in [
        ("err9", (b":authority".to_vec(), Vec::new())),
        (
            "err10",
            (b"x-xss-protection".to_vec(), b"1; mode=block".to_vec()),
        ),
    ] {
        match error_file(name) {
            Run::Decoded(lists) => {
                assert_eq!(lists.len(), 1, "{name}");
                assert_eq!(lists.get(&1), Some(&vec![line]), "{name}");
            }
            Run::Failed(why) => panic!("{name}: {why}"),
        }
    }
}

// err11: Duplicate of an entry an empty table does not have (section
// 3.2.4 and 4.3.4: MUST treat as QPACK_ENCODER_STREAM_ERROR).
#[test]
fn qifs_errors_duplicate_of_nothing() {
    match error_file("err11") {
        Run::Failed(why) => assert!(why.contains("encoder stream error"), "{why}"),
        Run::Decoded(lists) => panic!("err11 decoded to {lists:?}"),
    }
}

// err12: Insert with Name Reference of static index 34359738622 (a valid
// 62-bit integer), and no value after it. The instruction is incomplete,
// so a decoder may wait for its value or reject the index at once (RFC
// 9204 section 3.2.4 fixes the error, not when it is found). The encoder
// stream ends inside it, which is an error either way (section 4.2:
// closure of a critical stream).
#[test]
fn qifs_errors_static_index_past_the_table() {
    fails("err12");
}

/// RFC 9204 section 3.2.3: the table starts at capacity zero, and an
/// insert larger than the capacity is QPACK_ENCODER_STREAM_ERROR (section
/// 3.2.2). The corpus was encoded under a draft whose table started at
/// the maximum, so its first insert, with no Set Dynamic Table Capacity
/// before it, is rejected by an RFC decoder.
#[test]
fn qifs_insert_before_capacity_is_rejected() {
    let path = vendored().join("encoded/qpack-06/ls-qpack/netbsd.out.4096.0.0");
    match Interop::new(4096, 0, Excess::Reject).run(&blocks(&path)) {
        Run::Failed(why) => assert!(why.contains("encoder stream error"), "{why}"),
        Run::Decoded(_) => panic!("an insert into a zero-capacity table was accepted"),
    }
}

/// The capacities the corpus encodes at.
const CAPACITIES: [u64; 4] = [0, 256, 512, 4096];

/// What this crate's emitters encode from a QIF, at each capacity, with
/// and without Huffman coding, decodes back to it, list for list, in a
/// decoder that advertised that capacity and no blocked streams (the
/// harness writes each section's inserts before it, so none blocks).
fn round_trip(path: &Path) -> usize {
    let lists = qif(path);
    assert!(
        !lists.is_empty(),
        "{} holds no header lists",
        path.display()
    );
    let mut failures = Vec::new();
    let mut inserts = 0;
    for capacity in CAPACITIES {
        for huffman in [false, true] {
            let blocks = Encoder::new(capacity, huffman).encode_all(&lists);
            inserts += blocks.iter().filter(|block| block.0 == 0).count();
            let mut interop = Interop::new(capacity as usize, 0, Excess::Reject);
            let what = format!(
                "{} at capacity {capacity}, huffman {huffman}",
                path.display()
            );
            match interop.run(&blocks) {
                Run::Decoded(decoded) => compare(&what, &decoded, &lists, &mut failures),
                Run::Failed(why) => failures.push(format!("{what}: {why}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    inserts
}

#[test]
fn qifs_encode_netbsd_round_trip() {
    let inserts = round_trip(&vendored().join("qifs/netbsd.qif"));
    // A capacity above zero makes the harness insert.
    assert!(inserts > 0, "no encoder stream octets at any capacity");
}

#[test]
#[ignore = "reads the whole qifs corpus: FICTIONET_QIFS=<qifs checkout> cargo test -- --ignored"]
fn full_qifs_encode_round_trip() {
    let dir = corpus().join("qifs");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|error| panic!("{}: {error}", dir.display()))
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "qif"))
        .collect();
    paths.sort();
    assert!(
        paths.len() >= 7,
        "{} QIFs in {}",
        paths.len(),
        dir.display()
    );
    for path in paths {
        round_trip(&path);
    }
}

/// Not a check: writes what this crate encodes from every QIF of the
/// corpus to `FICTIONET_QIFS_OUT`, named as the corpus names files
/// (`<qif>.out.<capacity>.0.1`: no blocked streams, immediate ack), for
/// another implementation's interop decoder to read.
#[test]
#[ignore = "writes encoded files for outside decoders: FICTIONET_QIFS=<checkout> FICTIONET_QIFS_OUT=<dir> cargo test -- --ignored"]
fn write_encoded_corpus() {
    let out = PathBuf::from(std::env::var_os("FICTIONET_QIFS_OUT").expect("FICTIONET_QIFS_OUT"));
    std::fs::create_dir_all(&out).expect("output directory");
    let dir = corpus().join("qifs");
    for entry in std::fs::read_dir(&dir).expect("qifs") {
        let path = entry.expect("entry").path();
        if path.extension().is_none_or(|ext| ext != "qif") {
            continue;
        }
        let stem = path.file_stem().unwrap().to_str().unwrap().to_owned();
        let lists = qif(&path);
        for capacity in CAPACITIES {
            let blocks = Encoder::new(capacity, true).encode_all(&lists);
            let name = format!("{stem}.out.{capacity}.0.1");
            std::fs::write(out.join(name), write_blocks(&blocks)).expect("write");
        }
    }
}

//! Differential test: the hpack-test-case corpus (github.com/http2jp/hpack-test-case),
//! decoded by both HPACK decoders of ours, the engine's `hpack::Table` and
//! the protocol crate's `decoder::Decoder`.
//!
//! The corpus holds, for each of fourteen encoders (nghttp2, go-hpack,
//! python-hpack, node-http2, swift-nio, five Haskell strategies and more),
//! 32 stories of field blocks that share one compression context, with the
//! header list each block decodes to. Each case may name the
//! SETTINGS_HEADER_TABLE_SIZE acknowledged just before it.
//!
//! What is checked is what RFC 7541 fixes for a decoder: every block
//! decodes (sections 3 and 6), to exactly the header list given, in order
//! (section 3.2), and the dynamic table never exceeds its maximum size
//! (section 4.2). The two decoders must also agree with each other on the
//! dynamic table after every block (section 2.3.3 indices name the same
//! entries).
//!
//! The corpus (60 MB of JSON) stays outside this tree. Run with
//! `HPACK_TEST_CASE=<checkout> cargo test -p fictionet-engine-http2 --test
//! difftest_hpack_test_case -- --ignored`. The test fails, rather than
//! passing empty, when the variable names no usable checkout.

use fictionet_engine_http2::hpack::{Fields as EngineFields, Table};
use fictionet_proto_hpack::decoder::{Decoder, Fields as ProtoFields, Limits};
use fictionet_proto_hpack::table::{self, Row};

/// A protocol decoder on rings of the length `table::layout` gives for
/// `room` octets.
fn proto_decoder(room: usize, limit: usize, limits: Limits) -> Option<Decoder<Vec<u8>, Vec<Row>>> {
    let layout = table::layout(room);
    let empty = Row {
        start: 0,
        name: 0,
        value: 0,
    };
    Decoder::new(
        vec![0; layout.octets],
        vec![empty; layout.rows],
        limit,
        limits,
    )
}
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};

type Header = (Vec<u8>, Vec<u8>);

/// One case of a story: the table size acknowledged before it, the block,
/// and the header list it decodes to.
struct Case {
    table_size: Option<usize>,
    wire: Vec<u8>,
    headers: Vec<Header>,
}

fn hex(text: &str) -> Vec<u8> {
    assert!(text.len().is_multiple_of(2), "odd hex length");
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(&text[at..at + 2], 16).expect("hex digits"))
        .collect()
}

fn story(path: &Path) -> Vec<Case> {
    let text = fs::read_to_string(path).expect("readable story");
    let json: Value = serde_json::from_str(&text).expect("story JSON");
    let cases = json["cases"].as_array().expect("cases array");
    cases
        .iter()
        .map(|case| {
            let headers = case["headers"]
                .as_array()
                .expect("headers array")
                .iter()
                .map(|header| {
                    let object = header.as_object().expect("one-field object");
                    assert_eq!(object.len(), 1, "one field per object");
                    let (name, value) = object.iter().next().expect("a field");
                    (
                        name.as_bytes().to_vec(),
                        value.as_str().expect("string value").as_bytes().to_vec(),
                    )
                })
                .collect();
            Case {
                table_size: case["header_table_size"].as_u64().map(|size| size as usize),
                wire: hex(case["wire"].as_str().expect("wire hex")),
                headers,
            }
        })
        .collect()
}

fn engine_list(fields: &EngineFields) -> Vec<Header> {
    (0..fields.len())
        .map(|index| {
            let (name, value) = fields.field(index);
            (name.to_vec(), value.to_vec())
        })
        .collect()
}

fn proto_list(fields: &ProtoFields) -> Vec<Header> {
    (0..fields.len())
        .map(|index| {
            let row = fields.row(index).expect("row");
            let octets = fields.octets(index);
            (
                octets[..row.name].to_vec(),
                octets[row.name..row.name + row.value].to_vec(),
            )
        })
        .collect()
}

/// The protocol decoder's dynamic table, newest first.
fn proto_table(decoder: &Decoder<Vec<u8>, Vec<Row>>) -> Vec<Header> {
    let table = decoder.table();
    (0..table.len())
        .map(|index| {
            let row = table.row(index).expect("entry");
            let mut name = vec![0; row.name];
            let mut value = vec![0; row.value];
            table.read(row.start, &mut name);
            table.read(table.value_start(row), &mut value);
            (name, value)
        })
        .collect()
}

/// The engine table's entries, newest first, read back with indexed
/// representations (RFC 7541 section 2.3.3), which change nothing.
fn engine_table(table: &mut Table) -> Vec<Header> {
    let mut entries = Vec::new();
    let mut out = EngineFields::with_budget(1 << 20);
    for index in 0..table.len() {
        let mut block = Vec::new();
        put_index(62 + index as u64, &mut block);
        table
            .decode(&block, &mut out)
            .expect("an index into the dynamic table");
        entries.extend(engine_list(&out));
    }
    entries
}

/// An indexed representation (RFC 7541 sections 5.1 and 6.1).
fn put_index(mut index: u64, out: &mut Vec<u8>) {
    if index < 127 {
        out.push(0x80 | index as u8);
        return;
    }
    out.push(0xff);
    index -= 127;
    while index >= 128 {
        out.push((index % 128) as u8 | 0x80);
        index /= 128;
    }
    out.push(index as u8);
}

/// Decodes one story on both decoders; returns what went wrong.
fn run_story(label: &str, cases: &[Case], failures: &mut Vec<String>) -> usize {
    let room = cases
        .iter()
        .filter_map(|case| case.table_size)
        .chain([4096])
        .max()
        .expect("a size");
    let mut engine = Table::new(room, 4096).expect("engine table");
    let mut proto = proto_decoder(room, 4096, Limits::wide()).expect("protocol decoder");
    let mut engine_out = EngineFields::with_budget(1 << 20);
    let mut proto_out = ProtoFields::with_budget(1 << 20);
    let mut checked = 0;
    for (seq, case) in cases.iter().enumerate() {
        if let Some(size) = case.table_size {
            assert!(engine.set_limit(size), "engine limit within room");
            assert!(proto.set_limit(size), "protocol limit within room");
        }
        match engine.decode(&case.wire, &mut engine_out) {
            Ok(()) => {
                let got = engine_list(&engine_out);
                if got != case.headers {
                    failures.push(format!("{label} case {seq}: engine decoded another list"));
                }
            }
            Err(error) => failures.push(format!("{label} case {seq}: engine {error:?}")),
        }
        match proto.decode(&case.wire, &mut proto_out) {
            Ok(()) => {
                let got = proto_list(&proto_out);
                if got != case.headers {
                    failures.push(format!("{label} case {seq}: protocol decoded another list"));
                }
            }
            Err(error) => failures.push(format!("{label} case {seq}: protocol {error:?}")),
        }
        if engine.size() > engine.max_size() {
            failures.push(format!(
                "{label} case {seq}: engine table above its maximum"
            ));
        }
        if proto.table().size() > proto.max_size() {
            failures.push(format!(
                "{label} case {seq}: protocol table above its maximum"
            ));
        }
        if engine_table(&mut engine) != proto_table(&proto) {
            failures.push(format!("{label} case {seq}: the dynamic tables differ"));
        }
        checked += 1;
    }
    checked
}

fn corpus() -> PathBuf {
    let Some(dir) = std::env::var_os("HPACK_TEST_CASE") else {
        panic!("set HPACK_TEST_CASE to an hpack-test-case checkout");
    };
    let dir = PathBuf::from(dir);
    assert!(
        dir.join("raw-data").is_dir(),
        "not an hpack-test-case checkout"
    );
    dir
}

#[test]
#[ignore = "needs the hpack-test-case corpus outside the tree: set HPACK_TEST_CASE and run with --ignored"]
fn every_encoder_story_decodes_to_its_header_list() {
    let dir = corpus();
    let mut encoders: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("corpus directory")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| path.join("story_00.json").is_file())
        .filter(|path| !path.ends_with("raw-data"))
        .collect();
    encoders.sort();
    assert!(encoders.len() >= 14, "the corpus has fourteen encoders");
    let mut failures = Vec::new();
    let mut checked = 0;
    for encoder in &encoders {
        let mut stories: Vec<PathBuf> = fs::read_dir(encoder)
            .expect("encoder directory")
            .map(|entry| entry.expect("entry").path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "json"))
            .collect();
        stories.sort();
        for path in &stories {
            let label = format!(
                "{}/{}",
                encoder.file_name().expect("name").to_string_lossy(),
                path.file_name().expect("name").to_string_lossy()
            );
            checked += run_story(&label, &story(path), &mut failures);
        }
    }
    println!(
        "{checked} blocks from {} encoders checked on both decoders",
        encoders.len()
    );
    assert!(
        failures.is_empty(),
        "{} failures:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

//! Tests of `cargo xtask review-doc`'s parts.

use std::path::Path;

use super::html::escape;
use super::model::{groups, place_missing, statement};
use super::quotes::{owner, section_key};
use super::requirements::{Outcome, parse};
use super::walk::{Node, Root, Surface, Walk, surface};
use crate::rfc_quotes::check::{locate, section_id};
use crate::rfc_quotes::cite;
use crate::rfc_quotes::doc::Document;
use crate::rfc_quotes::lean;

/// A counted node of category `c` in `f`, lines `s` to `e`.
fn node(name: &str, c: &str, f: &str, s: usize, e: usize) -> Node {
    Node {
        n: name.to_owned(),
        k: "def".to_owned(),
        f: f.to_owned(),
        c: c.to_owned(),
        o: Some(name.to_owned()),
        s: Some(s),
        e: Some(e),
        prop: false,
    }
}

const MAP: &str = r#"/-! # RFC 1122
#rfc_requirement "RFC 1122" "not a row" "inside a module doc"
-/

#rfc_document "RFC 1122" "rfc1122.txt" "table" "2.5"

#rfc_requirement "RFC 1122" "table 2.5 row 3"
  "Send Trailers |2.3.1 | | | | |x|" => stated Link.Eth.SendsIpv4 Link.Eth.Ipv4Encodes

-- partial: Link.Arp.FlushOk states that at least one flush mechanism is provided
-- and nothing more
#rfc_requirement "RFC 1122" "table 2.5 row 5"
  "Flush out-of-date ARP cache entries |2.3.2.1|x| | | | |" => missing

#rfc_requirement "RFC 768" "s8"
  "Applications should use TCP." => not_applicable "RFC 768: \"Applications ...\" is advice"

#rfc_requirements "RFC 1122"
"#;

#[test]
fn the_map_rows_are_read_with_their_notes_and_groups() {
    let rows = parse("Rfc1122.lean", MAP).expect("rows");
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].id, "table 2.5 row 3");
    assert_eq!(
        rows[0].outcome,
        Outcome::Stated(vec![
            "Link.Eth.SendsIpv4".to_owned(),
            "Link.Eth.Ipv4Encodes".to_owned()
        ])
    );
    assert_eq!(rows[0].note, "");
    assert_eq!(rows[0].group(), "RFC 1122 table 2.5");
    assert_eq!(rows[1].outcome, Outcome::Missing);
    assert_eq!(
        rows[1].note,
        "partial: Link.Arp.FlushOk states that at least one flush mechanism is provided and nothing more"
    );
    assert_eq!(rows[1].line, 12);
    assert_eq!(
        rows[2].outcome,
        Outcome::NotApplicable("RFC 768: \"Applications ...\" is advice".to_owned())
    );
    assert_eq!(rows[2].group(), "RFC 768");
}

#[test]
fn a_row_with_no_outcome_is_an_error() {
    let text = "#rfc_requirement \"RFC 768\" \"s8\"\n  \"text\" => stated\n";
    assert!(parse("Rfc768.lean", text).is_err());
}

#[test]
fn a_quote_belongs_to_the_declaration_holding_it_or_the_next() {
    let decls = vec![
        (10, 20, "A".to_owned()),
        (12, 14, "A.mk".to_owned()),
        (30, 40, "B".to_owned()),
    ];
    assert_eq!(owner(&decls, 13), Some((12, 14)));
    assert_eq!(owner(&decls, 11), Some((10, 20)));
    assert_eq!(owner(&decls, 25), Some((30, 40)));
    assert_eq!(owner(&decls, 5), Some((10, 20)));
    assert_eq!(owner(&decls, 41), None);
}

#[test]
fn sections_sort_by_number() {
    let mut s = vec!["3.10.10", "3.10.7.4", "A.1", "9", "3.2"];
    s.sort_by_key(|x| section_key(x));
    assert_eq!(s, vec!["3.2", "3.10.7.4", "3.10.10", "9", "A.1"]);
}

#[test]
fn overlapping_ranges_make_one_unit_and_theorems_are_left_out() {
    let mut nodes = vec![
        node("A", "a", "F", 10, 20),
        node("A.mk", "a", "F", 12, 14),
        node("B", "a", "F", 21, 25),
        node("C", "b", "G", 1, 3),
        node("T", "a", "F", 30, 40),
    ];
    nodes[4].k = "theorem".to_owned();
    let g = groups(&nodes, |_| true);
    assert_eq!(g, vec![vec![0, 1], vec![2], vec![3]]);
    assert_eq!(groups(&nodes, |i| i != 0), vec![vec![1], vec![2], vec![3]]);
}

#[test]
fn the_measure_counts_each_line_once_per_file() {
    let nodes = vec![
        node("A", "a", "F", 10, 20),
        node("A.mk", "a", "F", 12, 14),
        node("C", "b", "G", 1, 3),
        node("D", "c", "H", 1, 100),
    ];
    assert_eq!(
        surface(&nodes, 0..nodes.len()),
        Surface {
            a_decls: 2,
            a_lines: 11,
            b_decls: 1,
            b_lines: 3,
            c_decls: 1,
        }
    );
}

#[test]
fn a_statement_ends_where_its_proof_starts() {
    let lines: Vec<String> = [
        "x",
        "theorem t (a : Nat)",
        "    (h : a = a) :",
        "    a = a := by",
        "  rfl",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    assert_eq!(statement(&lines, 2, 5).len(), 3);
    assert_eq!(statement(&lines, 2, 3).len(), 2);
}

#[test]
fn text_is_escaped() {
    assert_eq!(
        escape("a < b && \"c\" > d"),
        "a &lt; b &amp;&amp; &quot;c&quot; &gt; d"
    );
}

#[test]
fn module_doc_comments_are_marked() {
    let source = "/-! module -/\n/-- doc -/\ndef x := 1\n-- line\n/- plain -/\n";
    let flags: Vec<bool> = lean::comments(source)
        .iter()
        .map(|c| c.module_doc)
        .collect();
    assert_eq!(flags, vec![true, false, false, false]);
}

#[test]
fn a_known_quote_is_located_in_its_section() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rfc/texts/rfc9293.txt");
    let rfc = Document::new(&std::fs::read_to_string(path).expect("the vendored text"));
    let citation = cite::header_citation("RFC 9293 3.10.7.4", None);
    let text = vec![
        "it MUST process them all before".to_owned(),
        "sending any ACK segments (MUST-59).".to_owned(),
    ];
    let (first, last) = locate(&rfc, &citation, &text).expect("located");
    assert!(rfc.lines[first].contains("it MUST process them all before"));
    assert!(rfc.lines[last].contains("(MUST-59)"));
    assert_eq!(section_id(&rfc, first), "3.10.7.4");
    let elsewhere = cite::header_citation("RFC 9293 3.9", None);
    assert_eq!(locate(&rfc, &elsewhere, &text), None);
}

/// A root reaching the nodes `reached` of `n`.
fn root(name: &str, n: usize, reached: &[usize]) -> Root {
    Root {
        name: name.to_owned(),
        source: String::new(),
        s: None,
        e: None,
        parent: (0..n)
            .map(|i| if reached.contains(&i) { -1 } else { -2 })
            .collect(),
    }
}

#[test]
fn missing_rows_go_where_most_of_their_group_is_reached() {
    let map = "#rfc_requirement \"RFC 1122\" \"table 3.5 row 1\"\n  \"a\" => stated Ip.A Ip.B\n\
               #rfc_requirement \"RFC 1122\" \"table 3.5 row 2\"\n  \"b\" => stated Udp.C\n\
               #rfc_requirement \"RFC 1122\" \"table 3.5 row 3\"\n  \"c\" => missing\n\
               #rfc_requirement \"RFC 2131\" \"s1\"\n  \"d\" => missing\n";
    let rows = parse("Rfc1122.lean", map).expect("rows");
    let nodes = vec![
        node("Ip.A", "a", "F", 1, 2),
        node("Ip.B", "a", "F", 3, 4),
        node("Udp.C", "a", "G", 1, 2),
    ];
    let walk = Walk {
        roots: vec![root("udp", 3, &[2]), root("ip", 3, &[0, 1, 2])],
        nodes,
        decls: std::collections::BTreeMap::new(),
        witnesses: Vec::new(),
    };
    let placed = place_missing(&walk, &rows);
    assert_eq!(placed.listed.get(&1), Some(&vec![2]));
    assert_eq!(placed.listed.get(&0), None);
    assert_eq!(
        placed.elsewhere.get(&0),
        Some(&vec![("RFC 1122 table 3.5".to_owned(), 1, vec![1])])
    );
    assert_eq!(placed.unplaced, vec![3]);
}

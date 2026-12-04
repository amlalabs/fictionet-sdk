//! Tests of `cargo xtask rfc-quotes` on the vendored texts.

use std::path::Path;

use super::check::{Status, check};
use super::cite::{self, Sections, Source};
use super::doc::Document;
use super::lean::{self, Form, Found};

/// A vendored text.
fn text(name: &str) -> Document {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rfc/texts")
        .join(name);
    Document::new(&std::fs::read_to_string(&path).expect("the vendored text"))
}

/// Lines of a quote.
fn lines(text: &str) -> Vec<String> {
    text.lines().map(str::to_owned).collect()
}

/// RFC 9293 section 3.10.7.4, as published (indented as a spec indents it).
const KNOWN_GOOD: &str = "         o  In general, the processing of received segments MUST be
            implemented to aggregate ACK segments whenever possible
            (MUST-58).  For example, if the TCP endpoint is processing a
            series of queued segments, it MUST process them all before
            sending any ACK segments (MUST-59).";

#[test]
fn a_known_good_quote_matches_exactly() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293 3.10.7.4", None);
    assert_eq!(citation.source, Source::Rfc(9293));
    assert_eq!(
        citation.sections,
        Sections::Listed(vec!["3.10.7.4".to_owned()])
    );
    assert_eq!(check(&rfc, &citation, &lines(KNOWN_GOOD)), Status::Exact);
    // The section above it holds it too.
    let parent = cite::header_citation("RFC 9293 §3.10.7", None);
    assert_eq!(check(&rfc, &parent, &lines(KNOWN_GOOD)), Status::Exact);
}

#[test]
fn an_altered_quote_is_not_found() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293 3.10.7.4", None);
    let altered = KNOWN_GOOD.replace("MUST process them all", "SHOULD process them all");
    let Status::NotFound(nearest) = check(&rfc, &citation, &lines(&altered)) else {
        panic!("an altered quote matched");
    };
    assert!(nearest.contains("«SHOULD process them all"), "{nearest}");
    assert!(nearest.contains("«MUST process them all"), "{nearest}");
    // One letter is enough.
    let one_letter = KNOWN_GOOD.replace("queued segments", "queued segment");
    assert!(matches!(
        check(&rfc, &citation, &lines(&one_letter)),
        Status::NotFound(_)
    ));
    // So is a dropped word inside a line.
    let dropped = KNOWN_GOOD.replace("MUST be", "be");
    assert!(matches!(
        check(&rfc, &citation, &lines(&dropped)),
        Status::NotFound(_)
    ));
    // Case and punctuation are not normalised.
    let case = KNOWN_GOOD.replace("In general", "in general");
    assert!(matches!(
        check(&rfc, &citation, &lines(&case)),
        Status::NotFound(_)
    ));
}

#[test]
fn a_quote_in_another_section_is_the_wrong_section() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293 3.10.7.3", None);
    let Status::WrongSection(found) = check(&rfc, &citation, &lines(KNOWN_GOOD)) else {
        panic!("a quote of 3.10.7.4 passed as 3.10.7.3");
    };
    assert!(found.contains("section 3.10.7.4"), "{found}");
    // A section the RFC does not have.
    let missing = cite::header_citation("RFC 9293 3.10.7.9", None);
    let Status::WrongSection(found) = check(&rfc, &missing, &lines(KNOWN_GOOD)) else {
        panic!("a quote of a missing section passed");
    };
    assert!(found.contains("no heading for section 3.10.7.9"), "{found}");
}

#[test]
fn a_reflowed_quote_matches_after_normalisation() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293 3.10.7.4", None);
    let reflowed = KNOWN_GOOD.split_whitespace().collect::<Vec<_>>().join(" ");
    assert_eq!(check(&rfc, &citation, &[reflowed]), Status::Normalised);
}

#[test]
fn a_quote_across_a_page_break_matches_after_normalisation() {
    let rfc = text("rfc5681.txt");
    let citation = cite::header_citation("RFC 5681 3.1", None);
    let quote = "   Another state variable, the slow start threshold (ssthresh), is used
   to determine whether the slow start or congestion avoidance algorithm
   is used to control data transmission, as discussed below.

   Beginning transmission into a network with unknown conditions";
    assert_eq!(check(&rfc, &citation, &lines(quote)), Status::Normalised);
    // The page header itself is not text of the RFC.
    let with_header =
        "as discussed below. RFC 5681 TCP Congestion Control September 2009 Beginning";
    assert!(matches!(
        check(&rfc, &citation, &lines(with_header)),
        Status::NotFound(_)
    ));
}

#[test]
fn a_hyphen_at_a_line_end_joins_only_where_the_rfc_breaks() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293", None);
    // RFC 9293 breaks "lower-" / "layer" at a line's end.
    let joined = "though there is some risk of instability due to changes of lower-layer";
    assert_eq!(
        check(&rfc, &citation, &[joined.to_owned()]),
        Status::Normalised
    );
    let spaced = "though there is some risk of instability due to changes of lower- layer";
    assert!(matches!(
        check(&rfc, &citation, &[spaced.to_owned()]),
        Status::NotFound(_)
    ));
}

#[test]
fn an_elided_quote_is_reported_as_elided() {
    let rfc = text("rfc9293.txt");
    let citation = cite::header_citation("RFC 9293 3.10.7.4", None);
    let elided = "In general, the processing of received segments MUST be implemented ... it MUST process them all before sending any ACK segments (MUST-59).";
    assert_eq!(check(&rfc, &citation, &[elided.to_owned()]), Status::Elided);
    let elided_wrong = "In general, the processing of received segments MUST be implemented ... it MUST process them all after sending";
    assert!(matches!(
        check(&rfc, &citation, &[elided_wrong.to_owned()]),
        Status::NotFound(_)
    ));
}

#[test]
fn a_named_section_of_an_old_rfc_is_found() {
    let rfc = text("rfc768.txt");
    let citation = cite::header_citation("RFC 768, User Interface", None);
    assert_eq!(
        citation.sections,
        Sections::Named(vec!["User Interface".to_owned()])
    );
    let quote = "A user interface should allow";
    assert_eq!(check(&rfc, &citation, &[quote.to_owned()]), Status::Exact);
    let fields = cite::header_citation("RFC 768, Fields", None);
    assert!(matches!(
        check(&rfc, &fields, &[quote.to_owned()]),
        Status::WrongSection(_)
    ));
}

/// A Lean file with a quote of each form, a block quoting nothing, and a
/// block that cannot be read.
const LEAN: &str = r#"def x := "not a /- comment"
/- RFC text (verbatim):
RFC 9293 3.10.7.4:
   In general, the processing of received segments MUST be
   implemented to aggregate ACK segments whenever possible

RFC 5681 3.1:
   The slow start and congestion avoidance algorithms MUST be used by a
-/
/- RFC 9293 §3.10.7.4, verbatim:

   it MUST process them all before
-/
/-- The rule (RFC 9293 3.10.7.4): "sending any ACK segments (MUST-59)". -/
/- RFC text (verbatim):
  None: this definition states no RFC rule (a helper).
-/
-- RFC text (verbatim):
-- this line is no citation
def y := 'a'
"#;

#[test]
fn every_form_is_read_and_nothing_is_dropped() {
    let mut found = Found::default();
    for comment in lean::comments(LEAN) {
        lean::read_comment(&comment, &mut found);
    }
    let summary: Vec<(Form, String, usize)> = found
        .quotes
        .iter()
        .map(|q| (q.form, q.citation.source.to_string(), q.line))
        .collect();
    assert_eq!(
        summary,
        [
            (Form::Block, "RFC 9293".to_owned(), 4),
            (Form::Block, "RFC 5681".to_owned(), 8),
            (Form::Header, "RFC 9293".to_owned(), 12),
            (Form::Inline, "RFC 9293".to_owned(), 14),
        ]
    );
    assert_eq!(found.quotes[0].text.len(), 2);
    assert_eq!(found.quotes[3].text, ["sending any ACK segments (MUST-59)"]);
    assert_eq!(found.none_blocks, 1);
    assert_eq!(found.unread.len(), 1);
    assert_eq!(found.unread[0].line, 19);
    let rfc = text("rfc9293.txt");
    for quote in &found.quotes[..1] {
        assert_eq!(check(&rfc, &quote.citation, &quote.text), Status::Exact);
    }
}

/// Inline quotes whose citations sit where only a reader sees whose they
/// are.
const INLINE: &str = r#"/-- Data stays. RFC
9293 3.10.7.4: "it MUST process them all before sending any ACK segments";
RFC 5681 3.1: "The slow start and congestion avoidance algorithms MUST be used" (and
RFC 9293 3.10.7.4 says more). RFC 5681 3.1: "algorithms MUST be used by a
TCP sender." The rest is in RFC 9293 3.10.7.4. -/
"#;

#[test]
fn an_inline_quote_takes_the_citation_of_its_clause() {
    let mut found = Found::default();
    for comment in lean::comments(INLINE) {
        lean::read_comment(&comment, &mut found);
    }
    let summary: Vec<String> = found
        .quotes
        .iter()
        .map(|q| q.citation.source.to_string())
        .collect();
    // A citation broken over two lines; one after a semicolon is of the
    // next clause, one after a closing parenthesis too, and one after a
    // quote that ends its sentence is of the next sentence.
    assert_eq!(summary, ["RFC 9293", "RFC 5681", "RFC 5681"]);
    let rfc = text("rfc9293.txt");
    assert_eq!(
        check(&rfc, &found.quotes[0].citation, &found.quotes[0].text),
        Status::Normalised
    );
}

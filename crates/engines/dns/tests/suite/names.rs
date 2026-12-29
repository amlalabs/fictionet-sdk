//! Names from text and from the wire.

use fictionet_engine_dns::{Name, NameError};

fn text(text: &str) -> Result<Vec<u8>, NameError> {
    Name::from_text(text).map(|name| name.wire().to_vec())
}

#[test]
fn text_becomes_labels() {
    for (name, wire) in [
        (".", &b"\0"[..]),
        ("example.", b"\x07example\0"),
        ("www.example", b"\x03www\x07example\0"),
        ("*.Example.", b"\x01*\x07Example\0"),
        // RFC 1035 section 5.1: a quoted dot, a quoted backslash and an octet
        // by its decimal number.
        (r"a\.b.c\\d.", b"\x03a.b\x03c\\d\0"),
        (r"\000\255.x", b"\x02\x00\xff\x01x\0"),
    ] {
        assert_eq!(text(name).as_deref(), Ok(wire), "{name}");
    }
}

#[test]
fn a_text_that_is_no_name_is_refused() {
    for (name, error) in [
        ("", NameError::EmptyLabel),
        ("..", NameError::EmptyLabel),
        (".a", NameError::EmptyLabel),
        ("a..b", NameError::EmptyLabel),
        (r"a\", NameError::Escape),
        (r"a\25", NameError::Escape),
        (r"a\2b5", NameError::Escape),
        (r"a\256", NameError::Escape),
        ("münchen.", NameError::NotAscii),
        (r"\é.", NameError::NotAscii),
    ] {
        assert_eq!(text(name), Err(error), "{name}");
    }
}

#[test]
fn a_name_is_at_most_as_long_as_the_wire_allows() {
    let label = "a".repeat(63);
    assert_eq!(text(&label).unwrap().len(), 65);
    assert_eq!(text(&format!("{label}a")), Err(NameError::LongLabel));
    // Three labels of 63 octets and one of 61 are 255 octets with the root.
    let long = format!("{label}.{label}.{label}.{}", "a".repeat(61));
    for name in [long.clone(), format!("{long}.")] {
        assert_eq!(text(&name).unwrap().len(), 255);
    }
    for name in [format!("{long}a"), format!("{long}.a")] {
        assert_eq!(text(&name), Err(NameError::LongName));
    }
}

#[test]
fn a_name_is_printed_as_the_text_that_makes_it() {
    for (name, printed) in [
        (".", "."),
        ("www.Example", "www.Example."),
        (r"a\.b.c\\d.", r"a\.b.c\\d."),
        (r"\032\065\255.x.", r"\032A\255.x."),
    ] {
        let name = Name::from_text(name).unwrap();
        assert_eq!(name.to_string(), printed);
        assert_eq!(Name::from_text(printed).unwrap().wire(), name.wire());
    }
}

#[test]
fn names_are_equal_in_any_case() {
    let name = Name::from_text("www.example.").unwrap();
    assert_eq!(name, Name::from_wire(b"\x03WWW\x07Example\0").unwrap());
    assert_ne!(name, Name::from_text("www.example.org.").unwrap());
    assert_ne!(name, Name::from_text("example.").unwrap());
}

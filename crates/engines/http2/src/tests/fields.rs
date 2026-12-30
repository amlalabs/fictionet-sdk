//! `classify` against the spec's `Interface.classify`: each expected
//! result is the spec's, evaluated in Lean on the same field list.

use crate::FieldLengths;
use crate::fields::{Classified, Declared, Site, classify};
use std::vec::Vec;

/// What the spec says, in a form both sides share.
#[derive(Debug, PartialEq)]
enum Says {
    Malformed,
    Trailers,
    Request(bool, bool, Option<u64>),
    Beyond,
    Response(u32, Option<u64>),
}

fn length(d: Declared) -> Result<Option<u64>, ()> {
    match d {
        Declared::Absent => Ok(None),
        Declared::Exactly(n) => Ok(Some(n)),
        Declared::Beyond => Err(()),
    }
}

fn pack(fields: &[(&[u8], &[u8])]) -> (Vec<u8>, Vec<FieldLengths>) {
    let mut octets = Vec::new();
    let mut lengths = Vec::new();
    for (name, value) in fields {
        octets.extend_from_slice(name);
        octets.extend_from_slice(value);
        lengths.push(FieldLengths {
            name: name.len() as u32,
            value: value.len() as u32,
        });
    }
    (octets, lengths)
}

fn run(site: Site, fields: &[(&[u8], &[u8])]) -> Says {
    let (octets, lengths) = pack(fields);
    let mut scratch = std::vec![0u8; 3 * octets.len() + 128];
    says(classify(&octets, &lengths, site, &mut scratch))
}

fn says(result: Classified) -> Says {
    match result {
        Classified::Malformed => Says::Malformed,
        Classified::Trailers => Says::Trailers,
        Classified::Request {
            head,
            connect,
            length: l,
        } => match length(l) {
            Ok(l) => Says::Request(head, connect, l),
            Err(()) => Says::Beyond,
        },
        Classified::Response { status, length: l } => Says::Response(status, length(l).unwrap()),
    }
}

const GET: (&[u8], &[u8]) = (b":method", b"GET");
const HTTPS: (&[u8], &[u8]) = (b":scheme", b"https");
const HTTP: (&[u8], &[u8]) = (b":scheme", b"http");
const ROOT: (&[u8], &[u8]) = (b":path", b"/");
const AUTH: (&[u8], &[u8]) = (b":authority", b"ex.com");

fn request(rest: &[(&'static [u8], &'static [u8])]) -> Says {
    let mut fields = std::vec![GET, HTTPS, ROOT, AUTH];
    fields.extend_from_slice(rest);
    run(Site::Request, &fields)
}

fn http(authority: &'static [u8], host: &'static [u8]) -> Says {
    run(
        Site::Request,
        &[GET, HTTP, ROOT, (b":authority", authority), (b"host", host)],
    )
}

const PLAIN: Says = Says::Request(false, false, None);

#[test]
fn requests() {
    assert_eq!(request(&[]), PLAIN);
    let head = [(&b":method"[..], &b"HEAD"[..]), HTTPS, ROOT, AUTH];
    assert_eq!(run(Site::Request, &head), Says::Request(true, false, None));
    let connect = [
        (&b":method"[..], &b"CONNECT"[..]),
        (b":authority", b"ex.com:443"),
    ];
    assert_eq!(
        run(Site::Request, &connect),
        Says::Request(false, true, None)
    );
    let no_port = [
        (&b":method"[..], &b"CONNECT"[..]),
        (b":authority", b"ex.com"),
    ];
    assert_eq!(run(Site::Request, &no_port), Says::Malformed);
}

#[test]
fn section_rules() {
    let upper = [(&b":Method"[..], &b"GET"[..]), HTTPS, ROOT];
    assert_eq!(run(Site::Request, &upper), Says::Malformed);
    assert_eq!(request(&[(b"Host", b"ex.com")]), Says::Malformed);
    let late = [GET, (b"x", b"y"), HTTPS, ROOT];
    assert_eq!(run(Site::Request, &late), Says::Malformed);
    assert_eq!(request(&[(b":path", b"/b")]), Says::Malformed);
    assert_eq!(request(&[(b"connection", b"close")]), Says::Malformed);
    assert_eq!(request(&[(b"te", b"trailers")]), PLAIN);
    assert_eq!(request(&[(b"te", b"gzip")]), Says::Malformed);
    assert_eq!(request(&[(b"te", b" , Trailers,")]), Says::Malformed);
    assert_eq!(request(&[(b"x", b"y ")]), Says::Malformed);
    let twice = [
        GET,
        HTTP,
        ROOT,
        (b":authority", b"a"),
        (b":authority", b"a"),
    ];
    assert_eq!(run(Site::Request, &twice), Says::Malformed);
}

#[test]
fn content_length() {
    let same = [
        (&b"content-length"[..], &b"10"[..]),
        (b"content-length", b"010"),
    ];
    assert_eq!(request(&same), Says::Request(false, false, Some(10)));
    let differ = [
        (&b"content-length"[..], &b"10"[..]),
        (b"content-length", b"11"),
    ];
    assert_eq!(request(&differ), Says::Malformed);
    assert_eq!(request(&[(b"content-length", b"1a")]), Says::Malformed);
    let huge = [(&b"content-length"[..], &b"99999999999999999999999"[..])];
    assert_eq!(request(&huge), Says::Beyond);
    let zeros = [
        (&b"content-length"[..], &b"0007"[..]),
        (b"content-length", b"7"),
        (b"content-length", b"07"),
    ];
    assert_eq!(request(&zeros), Says::Request(false, false, Some(7)));
    let nothing = [
        (&b"content-length"[..], &b"000"[..]),
        (b"content-length", b"0"),
    ];
    assert_eq!(request(&nothing), Says::Request(false, false, Some(0)));
    let zero_seven = [
        (&b"content-length"[..], &b"000"[..]),
        (b"content-length", b"007"),
    ];
    assert_eq!(request(&zero_seven), Says::Malformed);
    let huge_differ = [
        (&b"content-length"[..], &b"0099999999999999999999990"[..]),
        (b"content-length", b"99999999999999999999991"),
    ];
    assert_eq!(request(&huge_differ), Says::Malformed);
    let huge_same = [
        (&b"content-length"[..], &b"0099999999999999999999990"[..]),
        (b"content-length", b"99999999999999999999990"),
    ];
    assert_eq!(request(&huge_same), Says::Beyond);
}

#[test]
fn origins() {
    assert_eq!(request(&[(b"host", b"EX.com:443")]), PLAIN);
    assert_eq!(request(&[(b"host", b"ex.com:4_43")]), Says::Malformed);
    assert_eq!(request(&[(b"host", b"ex.com:8443")]), Says::Malformed);
    let leading = [
        GET,
        HTTPS,
        ROOT,
        (b":authority", b"ex.com:8443"),
        (b"host", b"ex.com:08443"),
    ];
    assert_eq!(run(Site::Request, &leading), PLAIN);
    assert_eq!(http(b"[::1]:8080", b"[0:0:0:0:0:0:0:1]:8080"), PLAIN);
    assert_eq!(http(b"ex%2Ecom", b"ex.com"), PLAIN);
    assert_eq!(request(&[(b"host", b"ex.com\xe9")]), Says::Malformed);
    assert_eq!(http(b"[::ffff:1.2.3.4]", b"[::ffff:102:304]"), PLAIN);
    assert_eq!(
        http(b"[::ffff:1.2.3.4]", b"[0:0:0:0:0:ffff:102:304]"),
        PLAIN
    );
    assert_eq!(http(b"a:x", b"a:x"), Says::Malformed);
    assert_eq!(http(b"1.2.3.4:80", b"1.2.3.4"), PLAIN);
    assert_eq!(http(b"[1:2:3:4:5:6:7::]", b"[1:2:3:4:5:6:7:0]"), PLAIN);
    assert_eq!(http(b"a:0080", b"a"), PLAIN);
    assert_eq!(http(b"a:000", b"a:0"), PLAIN);
    let bad = [GET, HTTP, ROOT, (b":authority", b"[1:2:3:4:5:6:7::8]")];
    assert_eq!(run(Site::Request, &bad), Says::Malformed);
    let future = [GET, HTTP, ROOT, (b":authority", b"[v1.x]")];
    assert_eq!(run(Site::Request, &future), PLAIN);
    let host_only = [GET, HTTP, ROOT, (b"host", b"b")];
    assert_eq!(run(Site::Request, &host_only), PLAIN);
}

#[test]
fn authorities_and_paths() {
    let user = [GET, HTTPS, ROOT, (b":authority", b"u@ex.com")];
    assert_eq!(run(Site::Request, &user), Says::Malformed);
    let ftp = [
        GET,
        (b":scheme", b"ftp"),
        ROOT,
        (b":authority", b"u@ex.com"),
    ];
    assert_eq!(run(Site::Request, &ftp), PLAIN);
    // RFC 9113 section 8.3.1: an https request carries an authority.
    let options = [
        (&b":method"[..], &b"OPTIONS"[..]),
        HTTPS,
        (b":path", b"*"),
        (b":authority", b"ex.com"),
    ];
    assert_eq!(run(Site::Request, &options), PLAIN);
    let paths: [(&[u8], &[u8], Says); 6] = [
        (b"https", b"*", Says::Malformed),
        (b"https", b"", Says::Malformed),
        (b"foo", b"", PLAIN),
        (b"https", b"a", Says::Malformed),
        (b"https", b"/a%zz", Says::Malformed),
        (b"https", b"/a?b?c", PLAIN),
    ];
    for (scheme, path, says) in paths {
        let fields = [
            GET,
            (b":scheme", scheme),
            (b":path", path),
            (b":authority", b"ex.com"),
        ];
        assert_eq!(run(Site::Request, &fields), says);
    }
}

#[test]
fn responses_and_trailers() {
    assert_eq!(
        run(Site::Response, &[(b":status", b"200")]),
        Says::Response(200, None)
    );
    assert_eq!(
        run(Site::Response, &[(b":status", b"101")]),
        Says::Malformed
    );
    assert_eq!(
        run(Site::Response, &[(b":status", b"099")]),
        Says::Malformed
    );
    let sized = [(&b":status"[..], &b"200"[..]), (b"content-length", b"5")];
    assert_eq!(run(Site::Response, &sized), Says::Response(200, Some(5)));
    assert_eq!(
        run(Site::Response, &[(b":status", b"200"), GET]),
        Says::Malformed
    );
    let te = [(&b":status"[..], &b"200"[..]), (b"te", b"trailers")];
    assert_eq!(run(Site::Response, &te), Says::Malformed);
    assert_eq!(run(Site::Trailers, &[(b"x-a", b"b")]), Says::Trailers);
    assert_eq!(
        run(Site::Trailers, &[(b":status", b"200")]),
        Says::Malformed
    );
    assert_eq!(
        run(Site::Trailers, &[(b"te", b"trailers")]),
        Says::Malformed
    );
}

#[test]
fn lengths_past_the_octets_stop_there() {
    let octets = b":methodGET";
    let lengths = [FieldLengths {
        name: 7,
        value: 1000,
    }];
    let mut scratch = [0u8; 64];
    // One field, ":method: GET", and no :scheme or :path.
    assert!(matches!(
        classify(octets, &lengths, Site::Request, &mut scratch),
        Classified::Malformed
    ));
}

fn check_key_space(fields: &[(&[u8], &[u8])], needed: usize) {
    let (octets, lengths) = pack(fields);
    let mut scratch = [0; 128];
    for cap in 0..=scratch.len() {
        let result = classify(&octets, &lengths, Site::Request, &mut scratch[..cap]);
        let expected = if cap < needed { Says::Malformed } else { PLAIN };
        assert_eq!(says(result), expected, "{fields:?} at {cap}");
    }
}

#[test]
fn origin_keys_must_fit_in_full() {
    // Each key follows the normalized authority it was made from.
    check_key_space(&[GET, HTTPS, ROOT, AUTH], 6 + 6);
    check_key_space(&[GET, HTTPS, ROOT, AUTH, (b"host", b"ex.com")], 12 + 12);
    check_key_space(
        &[GET, HTTPS, ROOT, AUTH, (b"host", b"%65X.COM:443")],
        12 + 10 + 6,
    );
    check_key_space(
        &[
            GET,
            HTTP,
            ROOT,
            (b":authority", b"[::1]:8080"),
            (b"host", b"[0:0:0:0:0:0:0:1]:08080"),
        ],
        10 + 22 + 23 + 22,
    );
    check_key_space(
        &[
            GET,
            HTTP,
            ROOT,
            (b":authority", b"ex.com:000"),
            (b"host", b"ex.com:0"),
        ],
        10 + 8 + 8 + 8,
    );
}

#[test]
fn a_short_buffer_cannot_hide_a_different_host() {
    // An obs-text octet takes one place in the normalized host and two
    // more in its UTF-8 key. Also cover a port copied without conversion.
    for suffix in [&b""[..], b":8080", b":abc", b"]:8080"] {
        let mut host = Vec::new();
        if suffix.starts_with(b"]") {
            host.push(b'[');
        }
        host.extend_from_slice(&[0xe9; 64]);
        host.extend_from_slice(suffix);
        let (octets, lengths) = pack(&[GET, HTTPS, ROOT, AUTH, (b"host", &host)]);
        let mut scratch = std::vec![0; 3 * host.len() + 32];
        for cap in (0..=scratch.len()).rev() {
            assert!(matches!(
                classify(&octets, &lengths, Site::Request, &mut scratch[..cap]),
                Classified::Malformed
            ));
        }
    }
}

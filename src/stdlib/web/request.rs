use fictionet::stdlib::protocols::fields::{self, Fields, record_size};

use fictionet::stdlib::protocols::http1::{
    Authority, Error, FieldRef, Target, TargetForm, Version, valid_authority,
};
use fictionet::{Budget, Chunk};
use fictionet_buf::Audit;

/// A handler's request, retaining its head and body storage.
#[derive(Audit)]
pub struct Request {
    /// The request's method, target and fields.
    pub head: Head,
    /// The received body.
    pub body: super::Body,
    /// The selected site and trusted connection metadata.
    #[audit(skip)]
    pub site: Site,
}

/// Routing and connection metadata, independent of client headers.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Site {
    /// The registered site name, or requested host for a fallback; empty before routing.
    pub name: std::sync::Arc<str>,
    /// The name received in the TLS hello.
    pub sni: Option<std::sync::Arc<str>>,
    /// The connection's scheme.
    pub scheme: http::uri::Scheme,
    /// The local connection port.
    pub port: u16,
    /// How routing selected the handler.
    pub routing: super::Routing,
}

impl Site {
    /// Metadata for a connection before a virtual host has been selected.
    /// Construct once per connection and clone for each request.
    pub fn connection(conn: &fictionet::stdlib::network::ConnInfo) -> Self {
        Self {
            name: std::sync::Arc::from(""),
            sni: conn.sni.clone(),
            scheme: if conn.tls {
                http::uri::Scheme::HTTPS
            } else {
                http::uri::Scheme::HTTP
            },
            port: conn.local.map_or(0, |a| a.port()),
            routing: super::Routing::Fallback,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::codec::Wire;
    use fictionet::{Budget, Entropy, Pool, Seed, SeededEntropy};

    #[test]
    fn target_form_keeps_urls_inside_paths_and_queries() {
        for (target, host, path, query) in [
            (
                "/web/2020/https://example.com/page?x=1",
                "site.test",
                "/web/2020/https://example.com/page",
                "x=1",
            ),
            (
                "/login?next=https://example.com/a",
                "site.test",
                "/login",
                "next=https://example.com/a",
            ),
            ("http://site.test/a?b=1", "site.test", "/a", "b=1"),
        ] {
            let head = Head::new(
                "GET",
                target,
                Version::Http11,
                [(
                    "Host",
                    if target.starts_with('/') {
                        "site.test"
                    } else {
                        "other.test"
                    },
                )],
            );
            assert_eq!(head.host(), Some(host.as_bytes()));
            assert_eq!(head.path(), path);
            assert_eq!(head.query(), Some(query));
        }
    }

    #[test]
    fn lenient_targets_remain_opaque_when_strict_classification_fails() {
        for target in ["ftp://elsewhere.test/a?x=1", "http://bad:port/a?x=1"] {
            let wire = format!("GET {target} HTTP/1.1\r\nHost: site.test\r\n\r\n");
            assert!(Head::parse(wire.as_bytes()).is_err());
            let (head, _) = Head::parse_lenient(wire.as_bytes()).unwrap().unwrap();
            assert_eq!(head.host(), Some(b"site.test".as_slice()));
            assert_eq!(head.path(), target.split_once('?').unwrap().0);
            assert_eq!(head.query(), Some("x=1"));
        }
    }

    #[test]
    fn constructors_and_decoders_agree_on_target_rules() {
        for (method, target, valid) in [
            ("GET", "/a?next=https://elsewhere.test/", true),
            ("GET", "https://site.test/a?b=1", true),
            ("OPTIONS", "*", true),
            ("CONNECT", "[::1]:443", true),
            ("GET", "*", false),
            ("CONNECT", "/", false),
            ("CONNECT", "site.test", false),
            ("GET", "ftp://site.test/", false),
            ("GET", "http://site.test:bad/", false),
            ("GET", "/#fragment", false),
        ] {
            let head = Head::new(method, target, Version::Http11, [("Host", "site.test")]);
            assert_eq!(head.to_bytes().is_ok(), valid, "{method} {target}");
            let wire = format!("{method} {target} HTTP/1.1\r\nHost: site.test\r\n\r\n");
            let decoded = Head::parse(wire.as_bytes());
            assert_eq!(decoded.is_ok(), valid, "{method} {target}");
            if let Ok(decoded) = decoded {
                assert_eq!(head, decoded);
            }
        }
    }

    #[test]
    fn multiplexed_targets_use_their_pseudo_fields() {
        for version in [Version::Http2, Version::Http3] {
            let fields = Fields::unpaid([
                (":method", "GET"),
                (":scheme", "https"),
                (":authority", "site.test"),
                (":path", "/login?next=https://example.com/a"),
                ("host", "elsewhere.test"),
            ]);
            let head = Head::multiplexed(fields, version).unwrap();
            assert_eq!(head.host(), Some(b"site.test".as_slice()));
            assert_eq!(head.path(), "/login");
            assert_eq!(head.query(), Some("next=https://example.com/a"));

            let fields = Fields::unpaid([(":method", "CONNECT"), (":authority", "site.test:443")]);
            let head = Head::multiplexed(fields, version).unwrap();
            assert_eq!(head.target(), "site.test:443");
            assert_eq!(head.host(), Some(b"site.test".as_slice()));
            assert_eq!(head.query(), None);

            let fields = Fields::unpaid([
                (":method", "CONNECT"),
                (":protocol", "websocket"),
                (":scheme", "https"),
                (":authority", "site.test"),
                (":path", "/socket?next=https://example.com/a"),
            ]);
            let head = Head::multiplexed(fields, version).unwrap();
            assert_eq!(head.host(), Some(b"site.test".as_slice()));
            assert_eq!(head.path(), "/socket");
            assert_eq!(head.query(), Some("next=https://example.com/a"));
        }
    }

    #[test]
    fn multiplexed_authorities_are_validated_before_routing() {
        for version in [Version::Http2, Version::Http3] {
            for (method, path) in [
                ("GET", Some("/")),
                ("OPTIONS", Some("*")),
                ("CONNECT", None),
            ] {
                for (authority, host) in [
                    ("user@site.test", None),
                    ("a/b", None),
                    ("site.test:bad", None),
                    ("site.test:65536", None),
                    ("[::1", None),
                    ("", None),
                    ("site.test:443", Some("site.test")),
                    ("[::1]:443", Some("[::1]")),
                    ("site.test", (method != "CONNECT").then_some("site.test")),
                ] {
                    let mut fields = vec![(":method", method), (":authority", authority)];
                    if let Some(path) = path {
                        fields.extend([(":scheme", "https"), (":path", path)]);
                    }
                    fields.push(("host", "fallback.test"));
                    let head = Head::multiplexed(Fields::unpaid(fields), version)
                        .expect("visible heads remain available to the service");
                    assert_eq!(
                        head.host(),
                        host.map(str::as_bytes),
                        "{version:?} {method} {authority:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn host_borrows_the_authority_without_case_or_port() {
        for authority in ["Example.TEST", "Example.TEST.", "Example.TEST.:8080"] {
            let head = Head::new("GET", "/", Version::Http11, [("Host", authority)]);
            assert_eq!(head.host(), Some(b"Example.TEST".as_slice()));
            let target = format!("http://{authority}/path?q=yes");
            let head = Head::new("GET", &target, Version::Http11, [] as [(&str, &str); 0]);
            assert_eq!(head.host(), Some(b"Example.TEST".as_slice()));
        }
        for authority in [
            "",
            "bad host",
            "host:bad",
            "user@host",
            "[::1",
            "host:65536",
        ] {
            let head = Head::new("GET", "/", Version::Http11, [("Host", authority)]);
            assert!(head.host().is_none());
        }
        let head = Head::new("GET", "/", Version::Http11, [("Host", "[::1]:443")]);
        assert_eq!(head.host(), Some(b"[::1]".as_slice()));
    }

    #[test]
    fn absolute_authority_takes_precedence_and_queries_keep_their_path() {
        for (target, path, query) in [
            ("http://elsewhere.test", "/", None),
            ("http://elsewhere.test?q=yes", "/", Some("q=yes")),
            ("http://elsewhere.test/path?q=yes", "/path", Some("q=yes")),
            ("/path?q=yes", "/path", Some("q=yes")),
        ] {
            let head = Head::new(
                "GET",
                target,
                Version::Http11,
                [("Host", "Chosen.TEST.:80")],
            );
            let expected = if target.starts_with('/') {
                b"Chosen.TEST".as_slice()
            } else {
                b"elsewhere.test".as_slice()
            };
            assert_eq!(head.host(), Some(expected));
            assert_eq!(head.path(), path);
            assert_eq!(head.query(), query);
        }
    }

    #[test]
    fn http_two_heads_convert_explicitly_but_cannot_be_written_as_http_one() {
        let head = Head::new(
            "GET",
            "https://example.test/",
            Version::Http2,
            [("x-field", "value")],
        );
        let converted = head.to_http().unwrap();
        assert_eq!(converted.version, http::Version::HTTP_2);
        assert_eq!(head.host(), Some(b"example.test".as_slice()));
        assert!(head.to_bytes().is_err());
    }

    #[test]
    fn field_records_round_trip_against_ordered_lists() {
        let random = SeededEntropy::new(Seed([23; 32]));
        let budget = Budget::new(1 << 20);
        let pool = Pool::new(&budget, 16384 + 64, 4);
        for _ in 0..200 {
            let mut model = vec![("Host".to_owned(), b"example.test".to_vec())];
            for _ in 0..random.random_below(20) {
                let name = if random.random_below(2) == 0 {
                    "X-Field"
                } else {
                    "x-FIELD"
                };
                let value =
                    vec![b'a' + random.random_below(26) as u8; random.random_below(400) as usize];
                model.push((name.to_owned(), value));
            }
            let mut head = Head::in_block(
                pool.take(&budget, 0).unwrap(),
                "POST",
                "/path?q=yes",
                Version::Http11,
            )
            .unwrap();
            for (name, value) in &model {
                head.push(name, value).unwrap();
            }
            assert!(
                head.fields()
                    .eq(model.iter().map(|(n, v)| (n.as_bytes(), v.as_slice())))
            );
            let wire = head.to_bytes().unwrap();
            assert_eq!(Head::parse(&wire).unwrap(), head);
            let converted = head.to_http().unwrap();
            for (name, _) in &model {
                assert!(
                    converted
                        .headers
                        .get_all(name)
                        .iter()
                        .map(|v| v.as_bytes())
                        .eq(model
                            .iter()
                            .filter(|(n, _)| n.eq_ignore_ascii_case(name))
                            .map(|(_, v)| v.as_slice()))
                );
            }
        }
        assert_eq!(budget.used(), pool.charged());
    }

    #[test]
    fn a_full_head_block_refuses_another_record_without_changing_fields() {
        let budget = Budget::new(1 << 20);
        let pool = Pool::new(&budget, 2048, 2);
        let mut head =
            Head::in_block(pool.take(&budget, 0).unwrap(), "GET", "/", Version::Http11).unwrap();
        head.push("Host", b"example.test").unwrap();
        let room = head.fields.block().map_or(0, Chunk::room);
        let length = (0..room)
            .find(|&n| record_size(1, n) == Some(room))
            .unwrap();
        let value = vec![b'x'; length];
        head.push("X", &value).unwrap();
        assert_eq!(head.fields.block().map_or(0, Chunk::room), 0);
        let before: Vec<_> = head
            .fields()
            .map(|(n, v)| (n.to_vec(), v.to_vec()))
            .collect();
        assert_eq!(head.push("Y", b""), Err(Error::HeadTooLong));
        assert!(
            head.fields()
                .eq(before.iter().map(|(n, v)| (n.as_slice(), v.as_slice())))
        );
        assert_eq!(Head::parse(&head.to_bytes().unwrap()).unwrap(), head);
    }

    #[test]
    fn shared_head_storage_cannot_be_extended() {
        let budget = Budget::new(4096);
        let pool = Pool::new(&budget, 2048, 1);
        let mut head =
            Head::in_block(pool.take(&budget, 0).unwrap(), "GET", "/", Version::Http11).unwrap();
        head.push("Host", b"example.test").unwrap();
        let copy = head.clone();
        assert_eq!(head.push("X", b"value"), Err(Error::HeadTooLong));
        assert_eq!(head, copy);
        drop(copy);
        head.push("X", b"value").unwrap();
        assert_eq!(head.field(b"x"), Some(b"value".as_slice()));
    }

    #[test]
    fn pooled_head_refusal_does_not_charge_or_return_a_request() {
        use fictionet::stdlib::codec::Decode;
        use fictionet::stdlib::protocols::http1::RequestEvents;
        let budget = Budget::new(0);
        let small = Pool::new(&budget, 2048, 1);
        let large = Pool::new(&budget, 16384 + 64, 1);
        let mut decoder = RequestEvents::new();
        decoder.storage(budget.clone(), small.clone(), large.clone());
        let error = decoder
            .decode(b"GET / HTTP/1.1\r\nHost: example.test\r\n\r\n", false)
            .unwrap_err();
        assert_eq!(error.reason(), Error::Budget);
        assert_eq!(budget.used(), 0);
        assert_eq!(small.charged() + large.charged(), 0);
    }

    #[test]
    fn retained_heads_keep_their_charge_across_pool_classes() {
        use fictionet::stdlib::codec::{Decode, Step};
        use fictionet::stdlib::protocols::http1::{Event, Limits, RequestEvents};
        for length in [31, 2048, 12000, 20000] {
            let budget = Budget::new(1 << 20);
            let small = Pool::new(&budget, 2048, 2);
            let large = Pool::new(&budget, 16384 + 64, 2);
            let mut decoder = RequestEvents::with_limits(Limits {
                header_line: 32768,
                head: 65536,
                ..Limits::default()
            });
            decoder.storage(budget.clone(), small.clone(), large.clone());
            let value = vec![b'x'; length];
            let wire = [
                b"GET / HTTP/1.1\r\nHost: example.test\r\nX: ".as_slice(),
                &value,
                b"\r\n\r\n",
            ]
            .concat();
            let Step::Item(Event::Head(head), _) = decoder.decode(&wire, false).unwrap() else {
                panic!("complete request head");
            };
            let retained = head.clone();
            drop(head);
            drop(decoder);
            drop(small);
            drop(large);
            assert_eq!(retained.field(b"x"), Some(value.as_slice()));
            assert!(retained.held() >= length);
            assert_eq!(budget.used(), retained.held());
            drop(retained);
            assert_eq!(budget.used(), 0);
        }
    }
}

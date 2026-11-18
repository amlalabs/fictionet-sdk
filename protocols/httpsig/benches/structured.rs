//! Steady-state Structured Field and HTTP Message Signature throughput.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_httpsig::sf::{FieldKind, Node, Span, parse, write_node};
use fictionet_proto_httpsig::signature::{Context, Field, Fields, Message, Request};

fn main() {
    fictionet_bench_support::main();
}

const FIELD: &[u8] = b"sig=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\");created=1730217600;keyid=\"example\"";

#[divan::bench]
fn parse_signature_input(bencher: Bencher<'_, '_>) {
    let mut nodes = [Node::EMPTY; 32];
    assert_eq!(parse(FIELD, FieldKind::Dictionary, &mut nodes), Ok(9));
    Bench::new(bencher)
        .bytes(FIELD.len())
        .run(|| parse(divan::black_box(FIELD), FieldKind::Dictionary, &mut nodes).unwrap());
}

#[divan::bench]
fn serialize_signature_input(bencher: Bencher<'_, '_>) {
    let mut nodes = [Node::EMPTY; 32];
    let count = parse(FIELD, FieldKind::Dictionary, &mut nodes).unwrap();
    let mut buf = [0; 256];
    let len = write_node(FIELD, &nodes[..count], 0, &mut buf).unwrap();
    assert_eq!(&buf[..len], FIELD);
    Bench::new(bencher)
        .bytes(FIELD.len())
        .run(|| write_node(FIELD, divan::black_box(&nodes[..count]), 0, &mut buf).unwrap());
}

#[divan::bench]
fn write_signature_base(bencher: Bencher<'_, '_>) {
    use fictionet_proto_httpsig::signature::parse_signature_input;

    let mut message_bytes = [0; 128];
    let mut pos = 0;
    let mut append = |value: &[u8]| {
        let start = pos;
        pos += value.len();
        message_bytes[start..pos].copy_from_slice(value);
        Span { start, end: pos }
    };
    let request = Request {
        method: append(b"POST"),
        target_uri: Span::EMPTY,
        authority: append(b"RESOURCE.EXAMPLE:443"),
        scheme: append(b"https"),
        request_target: Span::EMPTY,
        path: append(b"/api/documents"),
        query: Span::EMPTY,
        fields: Fields {
            headers: Span { start: 0, end: 2 },
            trailers: Span::EMPTY,
        },
    };
    let fields = [
        Field {
            name: append(b"signature-key"),
            value: append(b"sig=jwt;jwt=\"key-token\""),
            structured: Some(FieldKind::Dictionary),
        },
        Field {
            name: append(b"content-digest"),
            value: append(b"sha-256=:AQID:"),
            structured: Some(FieldKind::Dictionary),
        },
    ];
    let context = Context {
        bytes: &message_bytes[..pos],
        fields: &fields,
        message: Message::Request(request),
    };
    let mut nodes = [Node::EMPTY; 32];
    let input = parse_signature_input(FIELD, &mut nodes).unwrap();
    let input = input.get(b"sig").unwrap();
    let mut scratch_nodes = [Node::EMPTY; 16];
    let mut scratch_bytes = [0; 128];
    let mut out = [0; 512];
    let len = input
        .write_base(context, &mut scratch_bytes, &mut scratch_nodes, &mut out)
        .unwrap();
    assert!(out[..len].starts_with(
        b"\"@method\": POST\n\"@authority\": resource.example\n\"@path\": /api/documents\n"
    ));
    Bench::new(bencher).bytes(len).run(|| {
        input
            .write_base(
                divan::black_box(context),
                &mut scratch_bytes,
                &mut scratch_nodes,
                &mut out,
            )
            .unwrap()
    });
}

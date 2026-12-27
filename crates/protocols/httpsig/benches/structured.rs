//! Steady-state Structured Field and HTTP Message Signature throughput.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_httpsig::sf::{FieldKind, Node, Span};
use fictionet_proto_httpsig::signature::{self, Context, Field, Fields, Message, Request};

fn main() {
    fictionet_bench_support::main();
}

const FIELD: &[u8] = b"sig=(\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\");created=1730217600;keyid=\"example\"";

#[divan::bench]
fn parse_signature_input(bencher: Bencher<'_, '_>) {
    let mut nodes = [Node::EMPTY; 32];
    let inputs = signature::parse_signature_input(FIELD, &mut nodes).unwrap();
    assert!(inputs.get(b"sig").is_ok());
    Bench::new(bencher).bytes(FIELD.len()).run(|| {
        let inputs = signature::parse_signature_input(divan::black_box(FIELD), &mut nodes).unwrap();
        divan::black_box(inputs);
    });
}

#[divan::bench]
fn serialize_signature_input(bencher: Bencher<'_, '_>) {
    let mut nodes = [Node::EMPTY; 32];
    let inputs = signature::parse_signature_input(FIELD, &mut nodes).unwrap();
    let mut buf = [0; 256];
    let len = inputs.write(&mut buf).unwrap();
    assert_eq!(&buf[..len], FIELD);
    Bench::new(bencher)
        .bytes(FIELD.len())
        .run(|| divan::black_box(&inputs).write(&mut buf).unwrap());
}

#[divan::bench]
fn write_signature_base(bencher: Bencher<'_, '_>) {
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
    let input = signature::parse_signature_input(FIELD, &mut nodes).unwrap();
    let input = input.get(b"sig").unwrap();
    let mut scratch_nodes = [Node::EMPTY; 16];
    let mut scratch_bytes = [0; 128];
    let mut out = [0; 512];
    let len = input
        .write_base(context, &mut scratch_bytes, &mut scratch_nodes, &mut out)
        .unwrap();
    assert_eq!(
        &out[..len],
        b"\"@method\": POST\n\
          \"@authority\": resource.example\n\
          \"@path\": /api/documents\n\
          \"signature-key\": sig=jwt;jwt=\"key-token\"\n\
          \"content-digest\": sha-256=:AQID:\n\
          \"@signature-params\": (\"@method\" \"@authority\" \"@path\" \"signature-key\" \"content-digest\");created=1730217600;keyid=\"example\""
    );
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

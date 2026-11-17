//! Packet views of whole messages: a Modbus/TCP frame, an HTTP/1 request
//! and a QPACK field section, each shown as a tree of named fields on the
//! bytes they were read from.
//!
//! Each message is written by another implementation (`rmodbus`, a head
//! `httparse` reads, `quiche`), and the view is checked against what that
//! implementation says the bytes hold. Each test also prints its view:
//! run with `--nocapture` to see them.

#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;

use drive::{Kept, Tree, Varied, emit_in};
use fictionet_codec::Fed;
use fictionet_codec::layout::{Int, Layout, ListOf};
use fictionet_codec::parse::{Be, Span};
use fictionet_codec::view::{Name, Print, Value, View, read};
use fictionet_proto_http1::http1::{Message, Method};
use fictionet_proto_modbus::modbus::{Frame, Header, ReadRange, frame};
use fictionet_proto_prefix_int::prefix_int::{Integer, PutInteger};
use fictionet_proto_qpack::qpack::FieldSection;
use rmodbus::client::ModbusRequest;

/// A view that keeps what it is shown and prints it too.
struct Both {
    tree: Tree,
    print: Print<String>,
}

impl View for Both {
    fn open(&mut self, name: Name, span: Span) {
        self.tree.open(name, span);
        self.print.open(name, span);
    }

    fn field(&mut self, name: Name, span: Span, value: Value<'_>) {
        self.tree.field(name, span, value);
        self.print.field(name, span, value);
    }

    fn close(&mut self) {
        self.tree.close();
        self.print.close();
    }
}

/// What `show` shows: kept, and printed under `title` with a line for
/// each group and each field.
fn shown(title: &str, show: impl FnOnce(&mut Both)) -> Tree {
    let mut both = Both {
        tree: Tree::default(),
        print: Print::new(String::new()),
    };
    show(&mut both);
    both.tree.closed();
    let text = both.print.finish().expect("a string takes every line");
    let lines = both.tree.groups.len() + both.tree.leaves.len();
    assert_eq!(text.lines().count(), lines);
    println!("{title}\n{text}");
    both.tree
}

fn path(names: &[&'static str]) -> Vec<Name> {
    names.iter().map(|name| Name::Is(name)).collect()
}

fn whole(wire: &[u8]) -> Span {
    Span {
        start: 0,
        end: wire.len(),
    }
}

/// The bytes of `wire` a line is on.
fn on(wire: &[u8], span: Span) -> &[u8] {
    &wire[span.start..span.end]
}

fn parsed_byte(bytes: &[u8]) -> u8 {
    let found = drive::run(u8::parser(), &[bytes]).expect("a byte");
    let [Fed::Last(byte)] = found.as_slice() else {
        panic!("one byte has one parsed value");
    };
    *byte
}

#[test]
fn the_view_of_a_modbus_frame_shows_the_header_and_the_request_in_it() {
    // rmodbus writes: unit 9, transaction 0x0bad, set three holding
    // registers from address 40.
    let values = [0x1234u16, 0x0007, 0xfffe];
    let mut wire = Vec::new();
    ModbusRequest::new_tcp_udp(9, 0x0bad)
        .generate_set_holdings_bulk(40, &values, &mut wire)
        .expect("rmodbus writes the request");

    // The frame first. Its PDU is then read as a request, and shown where
    // the PDU is in the frame.
    let pdu = match frame(&wire) {
        Frame::Adu { pdu, end, .. } => {
            assert_eq!(end, wire.len());
            pdu
        }
        other => panic!("rmodbus wrote an incomplete frame: {other:?}"),
    };
    let frame = shown("Modbus/TCP frame", |view| {
        let end = read(&mut Header::parser(), &wire, 0, view).expect("a header");
        assert_eq!(end, pdu.start);
        view.field(Name::Is("pdu"), pdu, Value::Bytes(on(&wire, pdu)));
    });
    frame.covers(whole(&wire));
    assert_eq!(frame.one(&path(&["pdu"])).span, pdu);
    let bytes = on(&wire, pdu);
    let function = parsed_byte(&bytes[..1]);
    let range = drive::read(ReadRange::parser(), &bytes[1..5]).expect("a register range");
    let count = parsed_byte(&bytes[5..6]);
    let mut registers = ListOf::<Int<u16, Be>>::parser();
    registers.set_count(range.quantity as usize);
    let register_list = drive::read(registers, &bytes[6..]).expect("register values");
    assert_eq!(count as usize, register_list.span.len());
    assert_eq!(register_list.count, range.quantity as usize);
    let request = shown("Modbus request in the PDU", |view| {
        view.open(Name::Is("Request"), pdu);
        u8::show(&function, Name::Is("tag"), pdu.start, bytes, view);
        view.open(
            Name::Is("WriteMultipleRegisters"),
            Span {
                start: pdu.start + 1,
                end: pdu.end,
            },
        );
        Int::<u16, Be>::show(
            &range.start,
            Name::Is("address"),
            pdu.start + 1,
            bytes,
            view,
        );
        Int::<u16, Be>::show(
            &range.quantity,
            Name::Is("quantity"),
            pdu.start + 3,
            bytes,
            view,
        );
        u8::show(&count, Name::Is("count"), pdu.start + 5, bytes, view);
        ListOf::<Int<u16, Be>>::show(
            &register_list,
            Name::Is("values"),
            pdu.start + 6,
            &bytes[6..],
            view,
        );
        view.close();
        view.close();
    });
    request.covers(pdu);

    // The header says what rmodbus was told, on the bytes that spell it.
    let number = |tree: &Tree, names: &[&'static str]| {
        let leaf = tree.one(&path(names));
        let Kept::Number(number) = leaf.value else {
            panic!("{names:?} is a number");
        };
        // A number of one or two bytes, most significant first.
        let spelled = on(&wire, leaf.span)
            .iter()
            .fold(0u128, |so_far, byte| so_far << 8 | u128::from(*byte));
        assert_eq!(number, spelled, "{names:?} is the number on its bytes");
        number
    };
    assert_eq!(number(&frame, &["Header", "transaction"]), 0x0bad);
    assert_eq!(number(&frame, &["Header", "protocol"]), 0);
    assert_eq!(number(&frame, &["Header", "unit"]), 9);
    // The length counts the unit and the PDU.
    let length = number(&frame, &["Header", "length"]);
    assert_eq!(length as usize, 1 + pdu.len());

    // The request is function 16, and each register is shown by its place.
    let write = ["Request", "WriteMultipleRegisters"];
    assert_eq!(number(&request, &["Request", "tag"]), 0x10);
    assert_eq!(number(&request, &[write[0], write[1], "address"]), 40);
    assert_eq!(number(&request, &[write[0], write[1], "quantity"]), 3);
    assert_eq!(number(&request, &[write[0], write[1], "count"]), 6);
    for (nth, value) in values.iter().enumerate() {
        let mut at = path(&[write[0], write[1], "values"]);
        at.push(Name::Nth(nth));
        let leaf = request.one(&at);
        assert_eq!(leaf.value, Kept::Number((*value).into()));
        assert_eq!(on(&wire, leaf.span), value.to_be_bytes());
    }
}

#[test]
fn the_view_of_an_http1_request_shows_each_line_on_its_bytes() {
    let wire: &[u8] = b"POST /log?plc=7 HTTP/1.1\r\n\
        Host: plc.test\r\n\
        Content-Type: text/plain\r\n\
        Content-Length: 11\r\n\
        \r\n\
        valve open\n";
    let tree = shown("HTTP/1 request", |view| {
        let end = read(&mut Message::<256>::request(), wire, 0, view).expect("a request");
        assert_eq!(end, wire.len());
    });

    // httparse reads the same head.
    let mut fields = [httparse::EMPTY_HEADER; 8];
    let mut head = httparse::Request::new(&mut fields);
    let Ok(httparse::Status::Complete(head_len)) = head.parse(wire) else {
        panic!("httparse reads the head");
    };

    // Each part of the request line is on the bytes that spell it.
    let text = |names: &[&'static str]| {
        let leaf = tree.one(&path(names));
        let Kept::Text(text) = &leaf.value else {
            panic!("{names:?} is text");
        };
        assert_eq!(on(wire, leaf.span), &text[..], "{names:?} is on its bytes");
        text.clone()
    };
    assert_eq!(
        text(&["request line", "method"]),
        head.method.expect("a method").as_bytes()
    );
    assert_eq!(
        text(&["request line", "target"]),
        head.path.expect("a target").as_bytes()
    );
    assert_eq!(text(&["request line", "version"]), b"HTTP/1.1");
    assert_eq!(head.version, Some(1));

    // Each field line is a group of its name and its value, in order.
    let names = tree.at(&path(&["field", "name"]));
    let values = tree.at(&path(&["field", "value"]));
    assert_eq!(names.len(), head.headers.len());
    for ((name, value), theirs) in names.iter().zip(&values).zip(head.headers.iter()) {
        assert_eq!(name.value, Kept::Text(theirs.name.as_bytes().to_vec()));
        assert_eq!(on(wire, name.span), theirs.name.as_bytes());
        assert_eq!(value.value, Kept::Text(theirs.value.to_vec()));
        assert_eq!(on(wire, value.span), theirs.value);
    }

    // The head ends where httparse says, and says how the body is framed.
    let end = tree.group(&path(&["end of head"]));
    assert_eq!(end.end, head_len);
    assert_eq!(on(wire, end), b"\r\n");
    assert_eq!(
        tree.one(&path(&["end of head", "body"])).value,
        Kept::Word("content length")
    );
    assert_eq!(
        tree.one(&path(&["end of head", "length"])).value,
        Kept::Number(11)
    );

    // The body is the bytes after the head.
    let body = tree.one(&path(&["body"]));
    assert_eq!(
        body.span,
        Span {
            start: head_len,
            end: wire.len()
        }
    );
    assert_eq!(body.value, Kept::Bytes(wire[head_len..].to_vec()));

    // The lines and the body take every byte of the request, in order.
    let mut at = 0;
    for (lines, span) in &tree.groups {
        assert_eq!((lines.len(), span.start), (1, at));
        at = span.end;
    }
    assert_eq!(at, body.span.start);
}

#[test]
fn the_view_of_a_qpack_field_section_shows_each_line_and_what_a_static_entry_stands_for() {
    // quiche writes a section: two fields the static table holds whole,
    // one whose name it holds, and one it does not hold at all.
    let mut varied = Varied(91);
    let token: Vec<u8> = varied
        .bytes(12)
        .iter()
        .map(|byte| b'a' + byte % 26)
        .collect();
    let headers = [
        quiche::h3::Header::new(b":method", b"GET"),
        quiche::h3::Header::new(b":scheme", b"https"),
        quiche::h3::Header::new(b":path", b"/plc/7/valves"),
        quiche::h3::Header::new(b"x-session", &token),
    ];
    let mut wire = vec![0u8; 256];
    let length = quiche::h3::qpack::Encoder::new()
        .encode(&headers, &mut wire)
        .expect("quiche writes the section");
    wire.truncate(length);

    let tree = shown("QPACK field section", |view| {
        let end = read(&mut FieldSection::new(), &wire, 0, view).expect("a section");
        assert_eq!(end, wire.len());
    });

    // One group for the prefix and one for each field line, which take
    // every byte of the section in order.
    assert_eq!(tree.groups.len(), 1 + headers.len());
    let mut at = 0;
    for (_, span) in &tree.groups {
        assert_eq!(span.start, at);
        assert!(span.end > at, "a line has bytes");
        at = span.end;
    }
    assert_eq!(at, wire.len());
    assert_eq!(tree.groups[0].0, path(&["prefix"]));

    // Each line shows the name and the value quiche was given, in the
    // order it was given them. A name or value that is in the static
    // table is shown from the table.
    use quiche::h3::NameValue;
    for (header, (line, span)) in headers.iter().zip(&tree.groups[1..]) {
        let part = |name: &'static str| {
            let mut at = line.clone();
            at.push(Name::Is(name));
            let leaf = tree.one_in(&at, *span);
            assert!(span.start <= leaf.span.start && leaf.span.end <= span.end);
            leaf.value.clone()
        };
        assert_eq!(part("name"), Kept::Text(header.name().to_vec()));
        assert_eq!(part("value"), Kept::Text(header.value().to_vec()));
    }
}

#[test]
fn the_view_of_an_http1_response_shows_its_status_line_and_each_chunk() {
    let chunks: [&[u8]; 2] = [b"valve ", b"closed"];
    let mut wire = b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec();
    let head_len = wire.len();
    for chunk in chunks {
        wire.extend(format!("{:x}\r\n", chunk.len()).as_bytes());
        wire.extend(chunk);
        wire.extend(b"\r\n");
    }
    wire.extend(b"0\r\nChecked: yes\r\n\r\n");
    let tree = shown("HTTP/1 response", |view| {
        let mut reader = Message::<256>::response(Method::Other);
        let end = read(&mut reader, &wire, 0, view).expect("a response");
        assert_eq!(end, wire.len());
    });

    // httparse reads the same status line.
    let mut fields = [httparse::EMPTY_HEADER; 4];
    let mut head = httparse::Response::new(&mut fields);
    assert_eq!(head.parse(&wire), Ok(httparse::Status::Complete(head_len)));
    let status = tree.one(&path(&["status line", "status"]));
    assert_eq!(
        status.value,
        Kept::Number(head.code.expect("a code").into())
    );
    assert_eq!(on(&wire, status.span), b"200");
    let version = tree.one(&path(&["status line", "version"]));
    assert_eq!(version.value, Kept::Text(b"HTTP/1.1".to_vec()));
    assert_eq!(on(&wire, version.span), b"HTTP/1.1");
    let reason = tree.one(&path(&["status line", "reason"]));
    assert_eq!(
        reason.value,
        Kept::Text(head.reason.expect("a reason").into())
    );
    assert_eq!(on(&wire, reason.span), b"OK");
    assert_eq!(
        tree.one(&path(&["end of head", "body"])).value,
        Kept::Word("chunked")
    );

    // Each chunk's bytes are a piece of the body, on those bytes alone.
    let pieces = tree.at(&path(&["body"]));
    assert_eq!(pieces.len(), chunks.len());
    for (piece, chunk) in pieces.iter().zip(chunks) {
        assert_eq!(piece.value, Kept::Bytes(chunk.to_vec()));
        assert_eq!(on(&wire, piece.span), chunk);
    }
    let name = tree.one(&path(&["trailer field", "name"]));
    assert_eq!(on(&wire, name.span), b"Checked");
}

#[test]
fn what_the_qpack_string_writers_wrote_is_shown_by_reading_it_back() {
    let mut varied = Varied(92);
    for _ in 0..50 {
        // An integer in a prefix of 1 to 8 bits, under no other bits.
        let prefix = 1 + (varied.next() % 8) as u8;
        let number = varied.next() >> (varied.next() % 64);
        let wire = emit_in(PutInteger::new(prefix, 0, number).expect("no flags"), 3);
        let tree = shown("prefix integer", |view| {
            let end = read(&mut Integer::new(prefix), &wire, 0, view).expect("an integer");
            assert_eq!(end, wire.len());
        });
        let integer = tree.one(&path(&["integer"]));
        assert_eq!(integer.value, Kept::Number(number.into()));
        assert_eq!(integer.span, whole(&wire));
    }
}

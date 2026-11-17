use dhcproto::{Decodable, Decoder, Encodable, Encoder};
use fictionet_codec::{Layout, Parse, emit::Emit};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_dhcp::dhcp::{Message, OptionFragment};
use std::hint::black_box;

fn cpu_ns() -> u64 {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .expect("thread CPU accounting")
        .split_whitespace()
        .next()
        .expect("scheduled CPU time")
        .parse()
        .expect("nanoseconds")
}

fn measure<T>(name: &str, bytes: usize, iterations: usize, mut call: impl FnMut() -> T) {
    for _ in 0..1000 {
        black_box(call());
    }
    let start = cpu_ns();
    for _ in 0..iterations {
        black_box(call());
    }
    let elapsed = cpu_ns() - start;
    println!(
        "{name}: {bytes} bytes, {iterations} calls, {elapsed} CPU ns, {:.3} CPU ns/call",
        elapsed as f64 / iterations as f64
    );
}

fn read(bytes: &[u8], chunk: usize) -> Message {
    let mut parser = Message::parser();
    for part in bytes.chunks(chunk) {
        parser.step(Time(0), &mut Piece::new(part));
    }
    parser.end().expect("complete message");
    parser
        .next()
        .expect("message")
        .expect("valid input")
        .found()
}

fn fixture(options: &[u8], length: usize) -> Vec<u8> {
    let mut bytes = vec![0; 240];
    bytes[..4].copy_from_slice(&[1, 1, 6, 0]);
    bytes[4..8].copy_from_slice(&0x12345678u32.to_be_bytes());
    bytes[10] = 128;
    bytes[28..34].copy_from_slice(&[2, 0, 0, 0, 0, 1]);
    bytes[236..240].copy_from_slice(&[99, 130, 83, 99]);
    bytes.extend_from_slice(options);
    bytes.resize(length.max(bytes.len()), 0);
    bytes
}

fn message_cost(name: &str, bytes: &[u8]) {
    let ours = read(bytes, bytes.len());
    let theirs = dhcproto::v4::Message::decode(&mut Decoder::new(bytes)).expect("reference input");
    assert_eq!(ours.xid, theirs.xid());
    assert_eq!(ours.chaddr[..6], *theirs.chaddr());
    let iterations = if bytes.len() > 4096 { 10_000 } else { 200_000 };
    measure(
        &format!("{name}/fictionet/decode"),
        bytes.len(),
        iterations,
        || read(black_box(bytes), bytes.len()),
    );
    measure(
        &format!("{name}/dhcproto/decode"),
        bytes.len(),
        iterations,
        || dhcproto::v4::Message::decode(&mut Decoder::new(black_box(bytes))),
    );
    measure(
        &format!("{name}/fictionet/byte-delivery"),
        bytes.len(),
        iterations / 10,
        || read(black_box(bytes), 1),
    );
    let mut room = vec![0; bytes.len() + 1024];
    let mut emitter = ours.emitter(bytes).expect("message emitter");
    let (written, done) = emitter.emit(&mut room);
    assert!(done);
    assert_eq!(&room[..written], bytes);
    measure(
        &format!("{name}/fictionet/encode"),
        written,
        iterations,
        || {
            let mut emitter = black_box(&ours)
                .emitter(black_box(bytes))
                .expect("message emitter");
            let result = emitter.emit(black_box(&mut room));
            black_box(&room);
            result
        },
    );
    let mut output = Vec::with_capacity(room.len());
    theirs
        .encode(&mut Encoder::new(&mut output))
        .expect("reference emitter");
    let written = output.len();
    measure(
        &format!("{name}/dhcproto/encode"),
        written,
        iterations,
        || {
            output.clear();
            let result = black_box(&theirs).encode(&mut Encoder::new(black_box(&mut output)));
            black_box(&output);
            result
        },
    );
}

fn option_cost(length: u8) {
    let mut bytes = vec![224, length];
    bytes.extend((0..length).map(|n| n ^ 0x5a));
    let mut parser = OptionFragment::parser();
    parser.step(Time(0), &mut Piece::new(bytes.as_slice()));
    let option = parser
        .next()
        .expect("fragment")
        .expect("fragment value")
        .found();
    let reference =
        dhcproto::v4::DhcpOption::decode(&mut Decoder::new(&bytes)).expect("reference option");
    let name = format!("option-{length}");
    measure(
        &format!("{name}/fictionet/decode"),
        bytes.len(),
        1_000_000,
        || {
            let mut parser = OptionFragment::parser();
            parser.step(Time(0), &mut Piece::new(black_box(bytes.as_slice())));
            parser.next()
        },
    );
    measure(
        &format!("{name}/dhcproto/decode"),
        bytes.len(),
        1_000_000,
        || dhcproto::v4::DhcpOption::decode(&mut Decoder::new(black_box(&bytes))),
    );
    let mut room = [0; 257];
    let mut emitter = OptionFragment::emitter(&option, &bytes).expect("option emitter");
    let (written, done) = emitter.emit(&mut room);
    assert!(done);
    assert_eq!(&room[..written], bytes);
    measure(
        &format!("{name}/fictionet/encode"),
        written,
        1_000_000,
        || {
            let mut emitter = OptionFragment::emitter(black_box(&option), black_box(&bytes))
                .expect("option emitter");
            let result = emitter.emit(black_box(&mut room));
            black_box(&room);
            result
        },
    );
    let mut output = Vec::with_capacity(257);
    reference
        .encode(&mut Encoder::new(&mut output))
        .expect("reference option emitter");
    let reference_written = output.len();
    measure(
        &format!("{name}/dhcproto/encode"),
        reference_written,
        1_000_000,
        || {
            output.clear();
            let result = black_box(&reference).encode(&mut Encoder::new(black_box(&mut output)));
            black_box(&output);
            result
        },
    );
}

fn main() {
    println!("Linux thread CPU ns; build with fat LTO and one codegen unit");
    let discover = [
        53, 1, 1, 61, 7, 1, 2, 0, 0, 0, 0, 1, 55, 4, 1, 3, 6, 15, 57, 2, 5, 220, 255,
    ];
    message_cost("discover", &fixture(&discover, 300));
    message_cost("tiny", &fixture(&[53, 1, 1, 255], 244));
    message_cost("huge-padding", &fixture(&discover, 65_507));
    let mut small = vec![53, 1, 1];
    for code in 224..255 {
        small.extend([code, 1, 42]);
    }
    small.push(255);
    message_cost("many-small-options", &fixture(&small, 0));
    let mut opaque = vec![53, 1, 1];
    for code in 224..255 {
        opaque.extend([code, 255]);
        opaque.extend([42; 255]);
    }
    opaque.push(255);
    message_cost("large-opaque-options", &fixture(&opaque, 0));
    let mut fragments = vec![53, 1, 1];
    for _ in 0..1000 {
        fragments.extend([224, 1, 42]);
    }
    fragments.push(255);
    message_cost("split-option", &fixture(&fragments, 0));
    let mut maximum_opaque = vec![53, 1, 1];
    for _ in 0..253 {
        maximum_opaque.extend([224, 255]);
        maximum_opaque.extend([42; 255]);
    }
    maximum_opaque.extend([224, 240]);
    maximum_opaque.extend([42; 240]);
    maximum_opaque.push(255);
    message_cost("maximum-opaque", &fixture(&maximum_opaque, 65_507));
    let mut maximum_fragments = vec![53, 1, 1];
    for _ in 0..21_754 {
        maximum_fragments.extend([224, 1, 42]);
    }
    maximum_fragments.push(255);
    message_cost(
        "maximum-fragmentation",
        &fixture(&maximum_fragments, 65_507),
    );
    let mut empty_fragments = vec![53, 1, 1];
    for _ in 0..32_631 {
        empty_fragments.extend([224, 0]);
    }
    empty_fragments.push(255);
    message_cost(
        "maximum-empty-fragments",
        &fixture(&empty_fragments, 65_507),
    );
    for length in [0, 4, 64, 255] {
        option_cost(length);
    }
}

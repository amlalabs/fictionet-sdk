use fictionet_core::{Piece, Source};
use fictionet_engine_quic_shape::stream::control::{
    Config, Control, Parameters, Receive, SendLimits,
};
use fictionet_engine_quic_shape::stream::send::SendBuffer;
use fictionet_engine_quic_shape::stream::{Input, Names, Openings, PeerAdmission};
use std::{env, hint::black_box, mem::size_of, time::Instant};

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| String::from("existing"));
    let iterations = args
        .next()
        .map_or(2_000_000, |value| value.parse().unwrap());
    assert!(iterations > 0);
    assert!(iterations < 1_000_000_000);

    let mut names = Names::new(1 << 40).unwrap();
    let PeerAdmission::New(populated) = names.prepare(false, 4 * 127 + 1, false) else {
        panic!("expected initial names");
    };
    assert!(names.commit(&populated));
    let names = black_box(names);

    let mut control =
        Control::new(false, parameters(), parameters(), 1000, config(65_536)).unwrap();
    assert!(matches!(
        control.receive_stream_data_blocked(4 * 127 + 1, 0),
        Receive::Opened(_)
    ));
    let control = black_box(control);
    let mut send = populated_send();
    if mode == "repair" {
        for i in 0..WRITES {
            send.acknowledge((i * SEGMENT + SEGMENT / 2) as u64, (SEGMENT / 2) as u64);
        }
    } else if mode == "repair-next" {
        for i in 0..WRITES {
            send.acknowledge((i * SEGMENT) as u64, (SEGMENT / 2) as u64);
        }
        assert_eq!(
            send.repair_next(0, SEGMENT as u64, SEGMENT),
            Some(((SEGMENT / 2) as u64, &PAYLOAD[SEGMENT / 2..]))
        );
    }
    let start = Instant::now();
    match mode.as_str() {
        "driver" => driver(iterations),
        "existing" => existing(&names, iterations),
        "open-eight" => open_eight(names, iterations),
        "control-existing" => control_existing(control, iterations),
        "control-open-eight" => control_open_eight(control, iterations),
        "send-driver" => send_driver(iterations),
        "send-cycle" => send_cycle(send, iterations, false),
        "send-fragmented" => send_cycle(send, iterations, true),
        "repair-driver" => repair_driver(iterations),
        "repair" => repair(&send, iterations),
        "repair-next" => repair_next(&send, iterations),
        _ => {
            panic!("unknown stream benchmark mode")
        }
    }
    let nanos = start.elapsed().as_secs_f64() * 1e9 / iterations as f64;
    println!("{mode} {iterations} operations, {nanos:.2} ns/op");
    println!(
        "sizes (bytes) Names {} Openings {} PeerAdmission {} Input<Arc<[u8]>> {}",
        size_of::<Names>(),
        size_of::<Openings>(),
        size_of::<PeerAdmission>(),
        size_of::<Input<std::sync::Arc<[u8]>>>(),
    );
    println!(
        "sizes (bytes) Control {} Receive {} SendBuffer {} Piece {}",
        size_of::<Control>(),
        size_of::<Receive>(),
        size_of::<SendBuffer<&[u8]>>(),
        size_of::<Piece<&[u8]>>(),
    );
}

fn parameters() -> Parameters {
    Parameters {
        max_data: 8 * 1024 * 1024,
        bidi_local: 65_536,
        bidi_remote: 65_536,
        uni: 65_536,
        streams_bidi: 1 << 40,
        streams_uni: 128,
    }
}

fn driver(iterations: u64) {
    for i in 0..iterations {
        black_box(4 * (i % 128) + 1);
    }
}

fn existing(names: &Names, iterations: u64) {
    for i in 0..iterations {
        let id = black_box(4 * (i % 128) + 1);
        black_box(names.prepare(false, id, false));
    }
}

fn open_eight(mut names: Names, iterations: u64) {
    for i in 0..iterations {
        let last = black_box(4 * (135 + i * 8) + 1);
        let PeerAdmission::New(mut batch) = names.prepare(false, last, false) else {
            panic!("expected a batch of eight");
        };
        assert!(names.commit(&batch));
        while let Some(id) = batch.next() {
            black_box(id);
        }
    }
    black_box(names);
}

fn control_existing(mut control: Control, iterations: u64) {
    for i in 0..iterations {
        let id = black_box(4 * (i % 128) + 1);
        black_box(control.receive_stream_data_blocked(id, 65_536));
    }
}

fn control_open_eight(mut control: Control, iterations: u64) {
    for i in 0..iterations {
        let last = black_box(4 * (135 + i * 8) + 1);
        let Receive::Opened(mut batch) = control.receive_stream_data_blocked(last, 65_536) else {
            panic!("expected a batch of eight");
        };
        while let Some(id) = batch.next() {
            black_box(id);
        }
    }
    black_box(control);
}

const SEGMENT: usize = 1200;
const WRITES: usize = 16;
static PAYLOAD: [u8; SEGMENT] = [0x5a; SEGMENT];

fn populated_send() -> SendBuffer<&'static [u8]> {
    let mut send = SendBuffer::new(SendLimits {
        slots: WRITES,
        bytes: WRITES * SEGMENT,
        segment: SEGMENT,
        backing: SEGMENT,
    })
    .unwrap();
    for _ in 0..WRITES {
        send.write(Piece::new(PAYLOAD.as_slice())).unwrap();
    }
    black_box(send)
}

fn send_driver(iterations: u64) {
    for i in 0..iterations {
        black_box(i * SEGMENT as u64);
        black_box(Piece::new(black_box(PAYLOAD.as_slice())));
    }
}

fn send_cycle(mut send: SendBuffer<&'static [u8]>, iterations: u64, fragmented: bool) {
    for i in 0..iterations {
        let offset = black_box(i * SEGMENT as u64);
        if fragmented {
            send.acknowledge(offset + (SEGMENT / 2) as u64, (SEGMENT / 2) as u64);
            send.acknowledge(offset, (SEGMENT / 2) as u64);
        } else {
            send.acknowledge(offset, SEGMENT as u64);
        }
        send.write(Piece::new(black_box(PAYLOAD.as_slice())))
            .unwrap();
    }
    assert_eq!(send.end(), (iterations + WRITES as u64) * SEGMENT as u64);
    black_box(send);
}

fn repair_driver(iterations: u64) {
    for i in 0..iterations {
        let offset = black_box((i % WRITES as u64) * SEGMENT as u64);
        black_box(offset + SEGMENT as u64);
        black_box(&PAYLOAD[..SEGMENT / 2]);
    }
}

fn repair(send: &SendBuffer<&[u8]>, iterations: u64) {
    for i in 0..iterations {
        let offset = black_box((i % WRITES as u64) * SEGMENT as u64);
        let sent_end = black_box(offset + SEGMENT as u64);
        black_box(send.repair(offset, sent_end, SEGMENT));
    }
}

fn repair_next(send: &SendBuffer<&[u8]>, iterations: u64) {
    for i in 0..iterations {
        let offset = black_box((i % WRITES as u64) * SEGMENT as u64);
        let sent_end = black_box(offset + SEGMENT as u64);
        black_box(send.repair_next(offset, sent_end, SEGMENT));
    }
}

fn config(receive_window: u64) -> Config {
    Config {
        receive_window,
        connection_window: 8 * 1024 * 1024,
        send: SendLimits {
            slots: 16,
            bytes: 65536,
            segment: 16384,
            backing: 65536,
        },
        live_capacity: [1 << 60; 4],
    }
}

//! Memory for the decoders and lines of the tests and benches: vectors of
//! the lengths `layout` and `lines_layout` give. The crate allocates
//! nothing; these callers do.

// Each test crate that includes this module uses part of it.
#![allow(dead_code)]

use fictionet_proto_hpack::table::Row;
use fictionet_proto_qpack::decoder::{
    Decoder, Excess, Held, Limits, Line, Lines, layout, lines_layout,
};

/// A decoder on vectors.
pub type VecDecoder = Decoder<Vec<u8>, Vec<Row>, Vec<u8>, Vec<Held>>;

/// Lines on vectors.
pub type VecLines = Lines<Vec<u8>, Vec<Line>>;

/// A decoder that advertised `max_capacity` and `blocked_streams`, holding
/// at most `held_max` sections, on vectors.
pub fn decoder(
    max_capacity: usize,
    blocked_streams: usize,
    held_max: usize,
    limits: Limits,
    excess: Excess,
) -> Option<VecDecoder> {
    let memory = layout(max_capacity, held_max);
    let row = Row {
        start: 0,
        name: 0,
        value: 0,
    };
    let held = Held {
        stream: 0,
        required: 0,
        base: 0,
    };
    Decoder::new(
        vec![0; memory.table_octets],
        vec![row; memory.table_rows],
        vec![0; memory.scratch],
        vec![held; memory.held],
        blocked_streams,
        limits,
        excess,
    )
}

/// Lines with a budget of `budget`, on vectors.
pub fn lines(budget: usize) -> VecLines {
    let memory = lines_layout(budget);
    let line = Line {
        start: 0,
        name: 0,
        value: 0,
        never: false,
    };
    Lines::new(vec![0; memory.octets], vec![line; memory.rows]).expect("the layout's lengths")
}

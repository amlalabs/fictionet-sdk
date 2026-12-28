# fictionet-block

A fixed number of values in memory of any `Allocator`. A refusal is an
answer, not the end of the program, and nothing is left behind after it.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet).
It needs `core` and an allocator only. All its unsafe code is in
[`src/room.rs`](src/room.rs).

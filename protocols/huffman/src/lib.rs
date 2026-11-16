#![no_std]

//! The HPACK Huffman code on the wire: the messages, with their parsers and
//! encoders, and no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod huffman;

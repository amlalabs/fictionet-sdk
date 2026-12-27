#![no_std]
// `?` becomes a `Try::branch` step in the translation, which every proof
// about a caller then has to unfold; the slice decoder keeps explicit matches.
#![allow(clippy::question_mark)]

//! The HPACK Huffman code on the wire: an encoder and
//! a decoder, with no I/O.

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod huffman;

//! `#[derive(Fork)]` for `fictionet-core`.
//!
//! `#[derive(Fork)]` writes the copy of a machine that the copy of its
//! world holds. A field marked `#[fork]` is forked, and every other field
//! is cloned. The written code names `::fictionet_core`, so a crate that
//! derives depends on `fictionet-core` by that name.

mod fork;

use proc_macro::TokenStream;
use syn::{DeriveInput, parse_macro_input};

/// Writes a `Fork` that forks each field marked `#[fork]` and clones each
/// other field. A field whose type names one of the type's generic
/// parameters adds a bound on its type: `Fork` when it is marked, `Clone`
/// when it is not.
#[proc_macro_derive(Fork, attributes(fork))]
pub fn derive_fork(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    fork::expand(&input)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

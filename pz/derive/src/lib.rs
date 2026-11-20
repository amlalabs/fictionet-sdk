//! The derives of `fictionet-pz`. The field model and the Rust they write
//! are in `fictionet-pz-layout`, which also writes the Lean theorems about
//! that Rust's translation for `cargo xtask aeneas`.
use fictionet_pz_layout::Layout;
use proc_macro::TokenStream;
use quote::format_ident;
use syn::{DeriveInput, parse_macro_input};

fn layout(input: TokenStream) -> Result<(DeriveInput, Layout), TokenStream> {
    let input: DeriveInput =
        syn::parse(input).map_err(|e| TokenStream::from(e.to_compile_error()))?;
    let layout = Layout::of(&input).map_err(|e| TokenStream::from(e.to_compile_error()))?;
    Ok((input, layout))
}

/// `pz_read`, the bit-field accessors, `validate` and `parse` when the
/// struct has `#[pz(error = .., short = ..)]`, and the `FromWire` and
/// `FromBytes` impls.
#[proc_macro_derive(FromBytes, attributes(pz))]
pub fn derive_from_bytes(input: TokenStream) -> TokenStream {
    match layout(input) {
        Ok((_, l)) => l.from_bytes().into(),
        Err(e) => e,
    }
}

/// `pz_write`, and the `IntoWire` and `IntoBytes` impls.
#[proc_macro_derive(IntoBytes, attributes(pz))]
pub fn derive_into_bytes(input: TokenStream) -> TokenStream {
    match layout(input) {
        Ok((_, l)) => l.into_bytes().into(),
        Err(e) => e,
    }
}

/// `Choice` and `Read` on an enum, and its `tag`: the tag read at a fixed
/// width, then the reader of the arm it selects; the declared error for an
/// unknown tag.
#[proc_macro_derive(Choice, attributes(pz))]
pub fn derive_choice(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match fictionet_pz_layout::choice::Choice::of(&input) {
        Ok(c) => c.read().into(),
        Err(e) => e.to_compile_error().into(),
    }
}

fn marker(input: TokenStream, name: &str) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    if let Err(e) = Layout::of(&input) {
        return e.to_compile_error().into();
    }
    let ty = &input.ident;
    let tr = format_ident!("{}", name);
    quote::quote! { impl ::fictionet_pz::#tr for #ty {} }.into()
}

/// The marker zerocopy users derive; checks the layout.
#[proc_macro_derive(KnownLayout, attributes(pz))]
pub fn derive_known_layout(input: TokenStream) -> TokenStream {
    marker(input, "KnownLayout")
}

/// The marker zerocopy users derive; checks the layout.
#[proc_macro_derive(Immutable, attributes(pz))]
pub fn derive_immutable(input: TokenStream) -> TokenStream {
    marker(input, "Immutable")
}

/// The marker zerocopy users derive; checks the layout.
#[proc_macro_derive(Unaligned, attributes(pz))]
pub fn derive_unaligned(input: TokenStream) -> TokenStream {
    marker(input, "Unaligned")
}

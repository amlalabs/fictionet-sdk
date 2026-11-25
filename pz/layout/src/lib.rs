//! The field model of a `#[derive(FromBytes, IntoBytes)]` struct, the Rust
//! the derives write for it, and the Lean theorems about that Rust's Aeneas
//! translation ([`lean`]).
//!
//! Every emitted body is safe Rust with literal offsets: `pz_read` builds
//! the struct from `&[u8; N]` field by field, `pz_write` lists its octets.
//! The length checks are `fictionet_pz::split` on the read side and one
//! comparison in `write_to_prefix`.
use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::{BinOp, Data, DeriveInput, Expr, Fields, Ident, Lit, LitInt, Path, Token, Type};

pub mod choice;
pub mod lean;

/// What a field is on the wire.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Kind {
    /// A plain `u8`.
    Byte,
    /// `[u8; n]`.
    Bytes(usize),
    /// A big-endian `U16`, `U32` or `U64` of `n` octets, read through
    /// `FromWire<n>`.
    Int(usize),
    /// Another derived struct of `n` octets, read through `FromWire<n>`.
    /// The path names it from the crate root or the outer struct's module.
    Nested(usize, Path),
}

/// One bit field inside an `Int` word, numbered from the most significant bit.
#[derive(Clone, Debug)]
pub struct Bits {
    /// The getter's name; the setter is `set_<name>`.
    pub name: Ident,
    /// Width in bits.
    pub width: usize,
    /// Shift from the least significant bit.
    pub shift: usize,
}

/// A comparison a field's value must pass, and the error when it does not.
#[derive(Clone, Debug)]
pub struct Check {
    /// The comparison that must hold, as written: `>=`, `<=`, `>`, `<`,
    /// `==` or `!=`.
    pub holds: Cmp,
    /// The number the field is compared with.
    pub bound: u128,
    /// The error, a path to a unit variant or constant.
    pub error: Path,
}

/// A comparison operator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cmp {
    /// `>=`
    Ge,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `<`
    Lt,
    /// `==`
    Eq,
    /// `!=`
    Ne,
}

impl Cmp {
    /// The comparison that holds exactly when `self` does not.
    #[must_use]
    pub const fn negated(self) -> Self {
        match self {
            Self::Ge => Self::Lt,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Lt => Self::Ge,
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
        }
    }
    /// The operator as Rust and Lean both write it, `≠` aside.
    #[must_use]
    pub const fn rust(self) -> &'static str {
        match self {
            Self::Ge => ">=",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Lt => "<",
            Self::Eq => "==",
            Self::Ne => "!=",
        }
    }
}

/// One field.
#[derive(Clone, Debug)]
pub struct Field {
    /// The field's name.
    pub name: Ident,
    /// Its type, as written.
    pub ty: Type,
    /// What it is on the wire.
    pub kind: Kind,
    /// Its first octet.
    pub offset: usize,
    /// Its bit fields, when it has any.
    pub bits: Vec<Bits>,
    /// Its checks, in order.
    pub checks: Vec<Check>,
}

impl Field {
    /// Octets the field takes.
    #[must_use]
    pub const fn width(&self) -> usize {
        match self.kind {
            Kind::Byte => 1,
            Kind::Bytes(n) | Kind::Int(n) | Kind::Nested(n, _) => n,
        }
    }
}

/// The checked read: the error type and the error for a short input.
#[derive(Clone, Debug)]
pub struct Checked {
    /// The error type.
    pub error: Path,
    /// The error when the input is shorter than the struct.
    pub short: Path,
}

/// A struct the derives accept.
#[derive(Clone, Debug)]
pub struct Layout {
    /// The struct's name.
    pub name: Ident,
    /// Its fields, in wire order with no gaps.
    pub fields: Vec<Field>,
    /// `validate` and `parse`, when `#[pz(error = .., short = ..)]` is given.
    pub checked: Option<Checked>,
}

fn error(span: Span, message: &str) -> syn::Error {
    syn::Error::new(span, format!("fictionet-pz: {message}"))
}

/// The octet count of a `U16`, `U32` or `U64` named by `ty`'s last segment.
fn int_width(ty: &Type) -> Option<usize> {
    let Type::Path(p) = ty else { return None };
    match p.path.segments.last()?.ident.to_string().as_str() {
        "U16" => Some(2),
        "U32" => Some(4),
        "U64" => Some(8),
        _ => None,
    }
}

fn kind_of(ty: &Type, size: Option<usize>) -> syn::Result<Kind> {
    match ty {
        Type::Path(p) if p.qself.is_none() => {
            let last = p
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default();
            if let Some(n) = size {
                return Ok(Kind::Nested(n, p.path.clone()));
            }
            match last.as_str() {
                "u8" => Ok(Kind::Byte),
                _ if int_width(ty).is_some() => Ok(Kind::Int(int_width(ty).unwrap_or(0))),
                "u16" | "u32" | "u64" | "u128" | "i8" | "i16" | "i32" | "i64" | "i128" => {
                    Err(error(
                        ty.span(),
                        "native integers have no byte order; use network_endian::U16, U32 or U64",
                    ))
                }
                _ => Err(error(
                    ty.span(),
                    "a field of a derived struct type needs #[pz(size = N)], its octet count",
                )),
            }
        }
        Type::Array(a) => {
            let Type::Path(elem) = &*a.elem else {
                return Err(error(a.elem.span(), "only arrays of u8"));
            };
            if !elem.path.is_ident("u8") {
                return Err(error(a.elem.span(), "only arrays of u8"));
            }
            match &a.len {
                Expr::Lit(l) => match &l.lit {
                    Lit::Int(i) => Ok(Kind::Bytes(i.base10_parse::<usize>()?)),
                    _ => Err(error(a.len.span(), "array length must be a literal")),
                },
                _ => Err(error(a.len.span(), "array length must be a literal")),
            }
        }
        _ => Err(error(ty.span(), "unsupported field type")),
    }
}

struct BitSpec {
    name: Ident,
    width: usize,
}

impl Parse for BitSpec {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let name: Ident = input.parse()?;
        input.parse::<Token![:]>()?;
        let width: LitInt = input.parse()?;
        Ok(Self {
            name,
            width: width.base10_parse()?,
        })
    }
}

/// `check(>= 8, else Error::Length)`.
struct CheckSpec(Check);

impl Parse for CheckSpec {
    fn parse(input: ParseStream<'_>) -> syn::Result<Self> {
        let op: BinOp = input.parse()?;
        let holds = match op {
            BinOp::Ge(_) => Cmp::Ge,
            BinOp::Le(_) => Cmp::Le,
            BinOp::Gt(_) => Cmp::Gt,
            BinOp::Lt(_) => Cmp::Lt,
            BinOp::Eq(_) => Cmp::Eq,
            BinOp::Ne(_) => Cmp::Ne,
            _ => {
                return Err(error(
                    op.span(),
                    "a check compares with >=, <=, >, <, == or !=",
                ));
            }
        };
        let bound: LitInt = input.parse()?;
        input.parse::<Token![,]>()?;
        input.parse::<Token![else]>()?;
        let error: Path = input.parse()?;
        Ok(Self(Check {
            holds,
            bound: bound.base10_parse()?,
            error,
        }))
    }
}

/// The attributes of one field.
#[derive(Default)]
struct FieldAttrs {
    bits: Vec<(Ident, usize, Span)>,
    size: Option<usize>,
    checks: Vec<Check>,
}

fn field_attrs(f: &syn::Field) -> syn::Result<FieldAttrs> {
    let mut out = FieldAttrs::default();
    for attr in f.attrs.iter().filter(|a| a.path().is_ident("pz")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("bits") {
                let content;
                syn::parenthesized!(content in meta.input);
                let specs = Punctuated::<BitSpec, Token![,]>::parse_terminated(&content)?;
                for s in specs {
                    out.bits.push((s.name, s.width, attr.span()));
                }
                Ok(())
            } else if meta.path.is_ident("size") {
                let n: LitInt = meta.value()?.parse()?;
                out.size = Some(n.base10_parse()?);
                Ok(())
            } else if meta.path.is_ident("check") {
                let content;
                syn::parenthesized!(content in meta.input);
                let CheckSpec(c) = content.parse()?;
                out.checks.push(c);
                Ok(())
            } else {
                Err(meta.error("fictionet-pz: expected bits(..), size = N or check(..)"))
            }
        })?;
    }
    Ok(out)
}

fn struct_attrs(input: &DeriveInput) -> syn::Result<Option<Checked>> {
    let mut error_ty = None;
    let mut short = None;
    for attr in input.attrs.iter().filter(|a| a.path().is_ident("pz")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("error") {
                error_ty = Some(meta.value()?.parse::<Path>()?);
                Ok(())
            } else if meta.path.is_ident("short") {
                short = Some(meta.value()?.parse::<Path>()?);
                Ok(())
            } else {
                Err(meta.error("fictionet-pz: expected error = Type or short = Error::Variant"))
            }
        })?;
    }
    match (error_ty, short) {
        (Some(error), Some(short)) => Ok(Some(Checked { error, short })),
        (None, None) => Ok(None),
        _ => Err(error(
            input.ident.span(),
            "#[pz(error = ..)] and #[pz(short = ..)] go together",
        )),
    }
}

fn bits_of(attrs: &FieldAttrs, kind: &Kind, span: Span) -> syn::Result<Vec<Bits>> {
    if attrs.bits.is_empty() {
        return Ok(Vec::new());
    }
    let Kind::Int(n) = *kind else {
        return Err(error(span, "bits(..) needs a U16, U32 or U64 field"));
    };
    let total = n * 8;
    if attrs.bits.iter().map(|b| b.1).sum::<usize>() != total {
        return Err(error(
            attrs.bits[0].2,
            "bit widths must add up to the field's width",
        ));
    }
    let mut out = Vec::new();
    let mut at = 0;
    for (name, width, s) in &attrs.bits {
        if *width == 0 {
            return Err(error(*s, "a bit field is at least one bit wide"));
        }
        out.push(Bits {
            name: name.clone(),
            width: *width,
            shift: total - at - width,
        });
        at += width;
    }
    Ok(out)
}

impl Layout {
    /// The layout of a struct the derives accept: `#[repr(C)]`, named fields,
    /// no generics.
    ///
    /// # Errors
    ///
    /// A message at the offending tokens for anything else.
    pub fn of(input: &DeriveInput) -> syn::Result<Self> {
        if !input.generics.params.is_empty() {
            return Err(error(
                input.generics.span(),
                "generic structs are not supported",
            ));
        }
        let Data::Struct(s) = &input.data else {
            return Err(error(input.ident.span(), "only structs"));
        };
        let Fields::Named(named) = &s.fields else {
            return Err(error(input.ident.span(), "only named fields"));
        };
        let has_repr_c = input.attrs.iter().any(|a| {
            a.path().is_ident("repr")
                && a.meta
                    .require_list()
                    .is_ok_and(|l| l.tokens.to_string().split(',').any(|t| t.trim() == "C"))
        });
        if !has_repr_c {
            return Err(error(input.ident.span(), "the struct must be #[repr(C)]"));
        }
        let checked = struct_attrs(input)?;
        let mut offset = 0;
        let mut fields = Vec::new();
        for f in &named.named {
            let attrs = field_attrs(f)?;
            let kind = kind_of(&f.ty, attrs.size)?;
            let bits = bits_of(&attrs, &kind, f.span())?;
            if !attrs.checks.is_empty() {
                if !matches!(kind, Kind::Byte | Kind::Int(_)) {
                    return Err(error(
                        f.span(),
                        "check(..) needs a u8, U16, U32 or U64 field",
                    ));
                }
                if checked.is_none() {
                    return Err(error(
                        f.span(),
                        "check(..) needs #[pz(error = .., short = ..)] on the struct",
                    ));
                }
            }
            let name = f
                .ident
                .clone()
                .ok_or_else(|| error(f.span(), "only named fields"))?;
            let field = Self::field(name, f.ty.clone(), kind, offset, bits, attrs.checks);
            offset += field.width();
            fields.push(field);
        }
        if fields.is_empty() {
            return Err(error(input.ident.span(), "a struct with no fields"));
        }
        Ok(Self {
            name: input.ident.clone(),
            fields,
            checked,
        })
    }

    const fn field(
        name: Ident,
        ty: Type,
        kind: Kind,
        offset: usize,
        bits: Vec<Bits>,
        checks: Vec<Check>,
    ) -> Field {
        Field {
            name,
            ty,
            kind,
            offset,
            bits,
            checks,
        }
    }

    /// Octets the struct takes.
    #[must_use]
    pub fn size(&self) -> usize {
        self.fields.iter().map(Field::width).sum()
    }

    /// `pz_read`, the bit-field accessors, `validate` and `parse`, and the
    /// `FromWire` and `FromBytes` impls.
    #[must_use]
    pub fn from_bytes(&self) -> TokenStream {
        let name = &self.name;
        let size = self.size();
        let inits = self.fields.iter().map(|f| {
            let n = &f.name;
            let e = read_expr(f);
            quote! { #n: #e }
        });
        let bits = self.fields.iter().map(bit_accessors);
        let checked = self.checked_fns();
        quote! {
            impl #name {
                /// The struct the `N` octets `a` give, field by field at fixed offsets.
                #[cfg_attr(not(feature = "small"), inline(always))]
                #[must_use]
                pub fn pz_read(a: &[u8; #size]) -> Self {
                    Self { #(#inits),* }
                }
                #(#bits)*
                #checked
            }
            impl ::fictionet_pz::FromWire<#size> for #name {
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn from_wire(octets: [u8; #size]) -> Self {
                    Self::pz_read(&octets)
                }
            }
            impl ::fictionet_pz::FromBytes for #name {
                const SIZE: usize = #size;
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn read_from_prefix(source: &[u8]) -> ::core::result::Result<(Self, &[u8]), ::fictionet_pz::SizeError> {
                    match ::fictionet_pz::split::<#size>(source) {
                        ::core::option::Option::Some((a, rest)) => ::core::result::Result::Ok((Self::pz_read(a), rest)),
                        ::core::option::Option::None => ::core::result::Result::Err(::fictionet_pz::SizeError),
                    }
                }
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn ref_from_prefix(source: &[u8]) -> ::core::result::Result<(::fictionet_pz::Ref<&[u8], Self>, &[u8]), ::fictionet_pz::SizeError> {
                    match <Self as ::fictionet_pz::FromBytes>::read_from_prefix(source) {
                        ::core::result::Result::Ok((v, rest)) => ::core::result::Result::Ok((::fictionet_pz::Ref::from_parts(v, &source[..#size]), rest)),
                        ::core::result::Result::Err(e) => ::core::result::Result::Err(e),
                    }
                }
            }
        }
    }

    fn checked_fns(&self) -> TokenStream {
        let Some(Checked { error, short }) = &self.checked else {
            return quote! {};
        };
        let size = self.size();
        let tests = self
            .fields
            .iter()
            .filter(|f| !f.checks.is_empty())
            .map(|f| {
                let name = &f.name;
                let local = format_ident!("pz_{}", f.name);
                let value = if matches!(f.kind, Kind::Int(_)) {
                    quote! { self.#name.get() }
                } else {
                    quote! { self.#name }
                };
                let ifs = f.checks.iter().map(|c| {
                    let op: TokenStream = c.holds.negated().rust().parse().unwrap_or_default();
                    let bound = int_lit(c.bound, &f.kind);
                    let e = &c.error;
                    quote! {
                        if #local #op #bound {
                            return ::core::result::Result::Err(#e);
                        }
                    }
                });
                quote! {
                    let #local = #value;
                    #(#ifs)*
                }
            });
        quote! {
            /// The struct's checks, in field order: the first that fails,
            /// or `Ok`.
            ///
            /// # Errors
            ///
            /// The error of the first check that fails.
            #[cfg_attr(not(feature = "small"), inline(always))]
            pub const fn validate(&self) -> ::core::result::Result<(), #error> {
                #(#tests)*
                ::core::result::Result::Ok(())
            }
            /// The struct the first octets of `source` give, if it passes its
            /// checks, and the rest.
            ///
            /// # Errors
            ///
            /// The short error when `source` is shorter than the struct,
            /// else the first check that fails.
            #[cfg_attr(not(feature = "small"), inline(always))]
            pub fn parse(source: &[u8]) -> ::core::result::Result<(Self, &[u8]), #error> {
                match ::fictionet_pz::split::<#size>(source) {
                    ::core::option::Option::Some((a, rest)) => {
                        let v = Self::pz_read(a);
                        match v.validate() {
                            ::core::result::Result::Ok(()) => ::core::result::Result::Ok((v, rest)),
                            ::core::result::Result::Err(e) => ::core::result::Result::Err(e),
                        }
                    }
                    ::core::option::Option::None => ::core::result::Result::Err(#short),
                }
            }
        }
    }

    /// `pz_write`, and the `IntoWire` and `IntoBytes` impls.
    #[must_use]
    pub fn into_bytes(&self) -> TokenStream {
        let name = &self.name;
        let size = self.size();
        let lets = self.fields.iter().filter_map(|f| {
            let (Kind::Int(n) | Kind::Nested(n, _)) = f.kind else { return None };
            let fname = &f.name;
            let local = format_ident!("pz_{}", f.name);
            let ty = &f.ty;
            Some(quote! { let #local = <#ty as ::fictionet_pz::IntoWire<#n>>::to_wire(&self.#fname); })
        });
        let bytes: Vec<TokenStream> = self.fields.iter().flat_map(byte_exprs).collect();
        quote! {
            impl #name {
                /// The octets of `self`, field by field at fixed offsets.
                #[cfg_attr(not(feature = "small"), inline(always))]
                #[must_use]
                pub fn pz_write(&self) -> [u8; #size] {
                    #(#lets)*
                    [#(#bytes),*]
                }
            }
            impl ::fictionet_pz::IntoWire<#size> for #name {
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn to_wire(&self) -> [u8; #size] {
                    self.pz_write()
                }
            }
            impl ::fictionet_pz::IntoBytes for #name {
                type Bytes = [u8; #size];
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn as_bytes(&self) -> [u8; #size] {
                    self.pz_write()
                }
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn write_to_prefix(&self, dst: &mut [u8]) -> ::core::result::Result<(), ::fictionet_pz::SizeError> {
                    if dst.len() < #size {
                        return ::core::result::Result::Err(::fictionet_pz::SizeError);
                    }
                    dst[..#size].copy_from_slice(&self.pz_write());
                    ::core::result::Result::Ok(())
                }
            }
        }
    }
}

/// `bound` typed as `kind`'s value: `8u16`.
fn int_lit(bound: u128, kind: &Kind) -> TokenStream {
    let suffix = match kind {
        Kind::Int(n) => format!("u{}", n * 8),
        _ => "u8".to_owned(),
    };
    format!("{bound}{suffix}").parse().unwrap_or_default()
}

/// The expression that reads field `f` from the array `a`.
fn read_expr(f: &Field) -> TokenStream {
    let idx: Vec<TokenStream> = (f.offset..f.offset + f.width())
        .map(|i| quote! { a[#i] })
        .collect();
    let ty = &f.ty;
    match f.kind {
        Kind::Byte => {
            let o = f.offset;
            quote! { a[#o] }
        }
        Kind::Bytes(_) => quote! { [#(#idx),*] },
        Kind::Int(n) | Kind::Nested(n, _) => {
            quote! { <#ty as ::fictionet_pz::FromWire<#n>>::from_wire([#(#idx),*]) }
        }
    }
}

/// The octet expressions of field `f` of `self`, in order.
fn byte_exprs(f: &Field) -> Vec<TokenStream> {
    let name = &f.name;
    let local = format_ident!("pz_{}", f.name);
    match f.kind {
        Kind::Byte => vec![quote! { self.#name }],
        Kind::Bytes(n) => (0..n).map(|i| quote! { self.#name[#i] }).collect(),
        Kind::Int(n) | Kind::Nested(n, _) => (0..n).map(|i| quote! { #local[#i] }).collect(),
    }
}

/// The unsigned type that holds `bits` bits.
fn uint(bits: usize) -> Ident {
    format_ident!("u{}", bits.next_power_of_two().max(8))
}

/// The mask of the low `width` bits, as a literal of `ty`.
fn mask(width: usize, ty: &Ident) -> TokenStream {
    format!("{:#x}{ty}", (1u128 << width) - 1)
        .parse()
        .unwrap_or_default()
}

/// Getter and setter for each bit field.
fn bit_accessors(f: &Field) -> TokenStream {
    let word = &f.name;
    let wbits = f.width() * 8;
    let wty = uint(wbits);
    let accs = f.bits.iter().map(|b| {
        let get = &b.name;
        let set = format_ident!("set_{}", b.name);
        let ty = uint(b.width);
        let shift = u32::try_from(b.shift).unwrap_or(0);
        let mask_lit = mask(b.width, &wty);
        let doc = format!(
            "Bits {}..{} of `{}`, counted from the most significant bit.",
            wbits - b.shift - b.width,
            wbits - b.shift,
            word
        );
        let sdoc = "Sets those bits from the low bits of `v`; higher bits of `v` are dropped.";
        let n = f.width();
        let octet = b.shift / 8;
        // A word whose every bit field lies inside one octet is read from its
        // octets, with no byte swap of the whole number. A word with a field
        // across two octets keeps one swapped read: the compiler would split
        // that load otherwise.
        let single = f
            .bits
            .iter()
            .all(|c| c.shift / 8 == (c.shift + c.width - 1) / 8);
        let index = n - 1 - octet;
        let local = u32::try_from(b.shift % 8).unwrap_or(0);
        let mask8 = mask(b.width, &format_ident!("u8"));
        let (widen, narrow) = if ty == wty {
            (quote! { v }, quote! { self.#word.bits(#shift, #mask_lit) })
        } else {
            (
                quote! { v as #wty },
                quote! { self.#word.bits(#shift, #mask_lit) as #ty },
            )
        };
        let read = if single {
            quote! { self.#word.octet_bits(#index, #local, #mask8) }
        } else {
            narrow
        };
        quote! {
            #[doc = #doc]
            #[cfg_attr(not(feature = "small"), inline(always))]
            #[must_use]
            pub const fn #get(&self) -> #ty {
                #read
            }
            #[doc = #sdoc]
            #[cfg_attr(not(feature = "small"), inline(always))]
            pub const fn #set(&mut self, v: #ty) {
                self.#word.set_bits(#shift, #mask_lit, #widen);
            }
        }
    });
    quote! { #(#accs)* }
}

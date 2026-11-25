//! The model of a `#[derive(Choice)]` enum and the Rust the derive writes
//! for it: the tag read at a fixed width, then a `match` on its number that
//! hands the octets after it to the selected arm's reader.
use proc_macro2::{Span, TokenStream};
use quote::{format_ident, quote};
use syn::spanned::Spanned;
use syn::{Data, DeriveInput, Fields, GenericParam, Ident, Lifetime, LitInt, Path, Type};

/// One arm: its tag number, its variant, and the type its reader reads,
/// if it carries one.
#[derive(Clone, Debug)]
pub struct Arm {
    /// The tag number that selects it.
    pub tag: u128,
    /// The variant.
    pub name: Ident,
    /// The value it carries, read with `Read`.
    pub payload: Option<Type>,
}

/// An enum the derive accepts.
#[derive(Clone, Debug)]
pub struct Choice {
    /// The enum's name.
    pub name: Ident,
    /// Its one lifetime, if it borrows.
    pub lifetime: Option<Lifetime>,
    /// The tag's type, as written.
    pub tag: Type,
    /// The tag's octets.
    pub width: usize,
    /// The error type.
    pub error: Path,
    /// The error for a cut tag.
    pub short: Path,
    /// The error for an unknown tag.
    pub unknown: Path,
    /// The arms, in declaration order.
    pub arms: Vec<Arm>,
}

fn error(span: Span, message: &str) -> syn::Error {
    syn::Error::new(span, format!("fictionet-pz: {message}"))
}

fn tag_width(ty: &Type) -> Option<usize> {
    let Type::Path(p) = ty else { return None };
    match p.path.segments.last()?.ident.to_string().as_str() {
        "u8" => Some(1),
        "U16" => Some(2),
        "U24" => Some(3),
        "U32" => Some(4),
        "U64" => Some(8),
        _ => None,
    }
}

struct Attrs {
    tag: Option<Type>,
    error: Option<Path>,
    short: Option<Path>,
    unknown: Option<Path>,
}

fn enum_attrs(input: &DeriveInput) -> syn::Result<Attrs> {
    let mut a = Attrs {
        tag: None,
        error: None,
        short: None,
        unknown: None,
    };
    for attr in input.attrs.iter().filter(|a| a.path().is_ident("pz")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("tag") {
                a.tag = Some(meta.value()?.parse()?);
            } else if meta.path.is_ident("error") {
                a.error = Some(meta.value()?.parse()?);
            } else if meta.path.is_ident("short") {
                a.short = Some(meta.value()?.parse()?);
            } else if meta.path.is_ident("unknown") {
                a.unknown = Some(meta.value()?.parse()?);
            } else {
                return Err(meta.error(
                    "fictionet-pz: expected tag = Type, error = Type, short = .. or unknown = ..",
                ));
            }
            Ok(())
        })?;
    }
    Ok(a)
}

fn arm_tag(v: &syn::Variant) -> syn::Result<u128> {
    let mut tag = None;
    for attr in v.attrs.iter().filter(|a| a.path().is_ident("pz")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("tag") {
                let n: LitInt = meta.value()?.parse()?;
                tag = Some(n.base10_parse()?);
                Ok(())
            } else {
                Err(meta.error("fictionet-pz: expected tag = N"))
            }
        })?;
    }
    tag.ok_or_else(|| error(v.span(), "every arm needs #[pz(tag = N)]"))
}

impl Choice {
    /// The model of an enum the derive accepts: at most one lifetime, no
    /// other generics, `#[pz(tag = .., error = .., short = .., unknown = ..)]`,
    /// and each variant a unit or one unnamed field, with a distinct
    /// `#[pz(tag = N)]`.
    ///
    /// # Errors
    ///
    /// A message at the offending tokens for anything else.
    pub fn of(input: &DeriveInput) -> syn::Result<Self> {
        let Data::Enum(e) = &input.data else {
            return Err(error(input.ident.span(), "Choice is derived on enums"));
        };
        let mut lifetime = None;
        for p in &input.generics.params {
            match p {
                GenericParam::Lifetime(l) if lifetime.is_none() => {
                    lifetime = Some(l.lifetime.clone());
                }
                _ => return Err(error(p.span(), "only one lifetime parameter")),
            }
        }
        let a = enum_attrs(input)?;
        let span = input.ident.span();
        let tag = a
            .tag
            .ok_or_else(|| error(span, "needs #[pz(tag = u8)] (or U16, U24, U32, U64)"))?;
        let width = tag_width(&tag)
            .ok_or_else(|| error(tag.span(), "the tag is u8, U16, U24, U32 or U64"))?;
        let (Some(err), Some(short), Some(unknown)) = (a.error, a.short, a.unknown) else {
            return Err(error(
                span,
                "needs #[pz(error = .., short = .., unknown = ..)]",
            ));
        };
        let mut arms: Vec<Arm> = Vec::new();
        for v in &e.variants {
            let t = arm_tag(v)?;
            if width < 16 && t >> (width * 8) != 0 {
                return Err(error(v.span(), "the tag does not fit the tag's type"));
            }
            if arms.iter().any(|x| x.tag == t) {
                return Err(error(v.span(), "two arms with one tag"));
            }
            let payload = match &v.fields {
                Fields::Unit => None,
                Fields::Unnamed(u) if u.unnamed.len() == 1 => Some(u.unnamed[0].ty.clone()),
                _ => return Err(error(v.span(), "an arm is a unit or carries one value")),
            };
            arms.push(Arm {
                tag: t,
                name: v.ident.clone(),
                payload,
            });
        }
        if arms.is_empty() {
            return Err(error(span, "an enum with no arms"));
        }
        Ok(Self {
            name: input.ident.clone(),
            lifetime,
            tag,
            width,
            error: err,
            short,
            unknown,
            arms,
        })
    }

    /// The tag number's Rust type.
    fn number(&self) -> Ident {
        match self.width {
            1 => format_ident!("u8"),
            2 => format_ident!("u16"),
            3 | 4 => format_ident!("u32"),
            _ => format_ident!("u64"),
        }
    }

    /// `t` as a literal of the tag number's type.
    fn lit(&self, t: u128) -> TokenStream {
        format!("{t}{}", self.number()).parse().unwrap_or_default()
    }

    /// The `match` arms of `arm`: each tag to its variant, with the value
    /// its reader reads from `rest`.
    fn match_arms(&self, lt: &TokenStream) -> Vec<TokenStream> {
        self.arms
            .iter()
            .map(|a| {
                let v = &a.name;
                let t = self.lit(a.tag);
                a.payload.as_ref().map_or_else(
                    || quote! { #t => ::core::result::Result::Ok((Self::#v, rest)), },
                    |p| {
                        quote! {
                            #t => match <#p as ::fictionet_pz::Read<#lt>>::read(rest) {
                                ::core::result::Result::Ok((value, after)) => ::core::result::Result::Ok((Self::#v(value), after)),
                                ::core::result::Result::Err(e) => ::core::result::Result::Err(e),
                            },
                        }
                    },
                )
            })
            .collect()
    }

    /// `Choice` and `Read` for the enum, and `tag`, the number of a
    /// value's arm.
    #[must_use]
    pub fn read(&self) -> TokenStream {
        let name = &self.name;
        let (lt, ty) = self.lifetime.as_ref().map_or_else(
            || (quote! { 'pz }, quote! { #name }),
            |l| (quote! { #l }, quote! { #name<#l> }),
        );
        let impl_lt = quote! { impl<#lt> };
        let tag_ty = &self.tag;
        let n = self.width;
        let (err, short, unknown) = (&self.error, &self.short, &self.unknown);
        let num = self.number();
        let value = if self.width == 1 {
            quote! { tag }
        } else {
            quote! { tag.get() }
        };
        let arms = self.match_arms(&lt);
        let tags = self.arms.iter().map(|a| {
            let v = &a.name;
            let t = self.lit(a.tag);
            if a.payload.is_some() {
                quote! { Self::#v(_) => #t, }
            } else {
                quote! { Self::#v => #t, }
            }
        });
        let tag_impl = self
            .lifetime
            .as_ref()
            .map_or_else(|| quote! { impl #name }, |l| quote! { impl<#l> #name<#l> });
        quote! {
            #tag_impl {
                /// The tag number of this value's arm.
                #[cfg_attr(not(feature = "small"), inline(always))]
                #[must_use]
                pub const fn tag(&self) -> #num {
                    match self { #(#tags)* }
                }
            }
            #impl_lt ::fictionet_pz::Choice<#lt, #n> for #ty {
                type Tag = #tag_ty;
                type Error = #err;
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn short() -> #err {
                    #short
                }
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn arm(tag: #tag_ty, rest: &#lt [u8]) -> ::core::result::Result<(Self, &#lt [u8]), #err> {
                    match #value {
                        #(#arms)*
                        _ => ::core::result::Result::Err(#unknown),
                    }
                }
            }
            #impl_lt ::fictionet_pz::Read<#lt> for #ty {
                type Error = #err;
                #[cfg_attr(not(feature = "small"), inline(always))]
                fn read(source: &#lt [u8]) -> ::core::result::Result<(Self, &#lt [u8]), #err> {
                    ::fictionet_pz::choose::<#n, Self>(source)
                }
            }
        }
    }
}

//! Derives for the traits in `fictionet-buf`.
//!
//! `#[derive(Audit)]` writes an `Audit` that visits every field of a
//! struct, or every field of the variant an enum holds, so the charges a
//! value holds are found wherever they sit in it. A field whose type cannot
//! implement `Audit` and holds no charge, such as a type from a crate that
//! knows nothing of budgets, is marked `#[audit(skip)]`. A skipped field
//! that does hold a charge is found by the audit too: the budget then
//! counts bytes that nothing the audit reaches holds, and the check fails.
//!
//! `#[derive(Fork)]` writes a `Fork` that forks every field. A field that
//! is an `Arc` around something never written is marked `#[fork(share)]`,
//! and its fork is a clone of the pointer. The mark is refused on a field
//! whose type is not written as an `Arc`, and a field written as an `Arc`
//! without it is refused too.
//!
//! The written code names `::fictionet_buf`, so a crate that derives
//! depends on `fictionet-buf` by that name.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote, quote_spanned};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Data, DeriveInput, Fields, Ident, Type, parse_macro_input};

/// Writes an `Audit` that visits each field not marked `#[audit(skip)]`.
/// A field whose type names one of the type's generic parameters adds a
/// bound that its type is `Audit`, so a field of an associated type, such
/// as a layer's event, needs nothing more. A field whose type names the
/// type itself, as a list's next node does, bounds the parameters it names
/// instead, since a bound on the field's type would ask for the impl being
/// written.
#[proc_macro_derive(Audit, attributes(audit))]
pub fn derive_audit(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match audit(&input) {
        Ok(tokens) => tokens.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

fn audit(input: &DeriveInput) -> syn::Result<Tokens> {
    let params: Vec<Ident> = input
        .generics
        .type_params()
        .map(|param| param.ident.clone())
        .collect();
    let mut bounds = Bounds {
        name: &input.ident,
        params: &params,
        types: Vec::new(),
    };
    let body = match &input.data {
        Data::Struct(data) => {
            let mut visits = Vec::new();
            for (index, field) in data.fields.iter().enumerate() {
                if skipped(field)? {
                    continue;
                }
                bounds.note(&field.ty);
                let member = match &field.ident {
                    Some(name) => syn::Member::Named(name.clone()),
                    None => syn::Member::Unnamed(index.into()),
                };
                // A field that exists only in some builds is visited only there.
                let cfgs = field.attrs.iter().filter(|a| a.path().is_ident("cfg"));
                visits.push(quote!(#(#cfgs)* ::fictionet_buf::Audit::audit(&self.#member, held);));
            }
            quote!(#(#visits)*)
        }
        Data::Enum(data) if data.variants.is_empty() => quote!(match *self {}),
        Data::Enum(data) => {
            let mut arms = Vec::new();
            for variant in &data.variants {
                let name = &variant.ident;
                let (pattern, visits) =
                    visit_fields(quote!(Self::#name), &variant.fields, &mut bounds)?;
                arms.push(quote!(#pattern => { #(#visits)* }));
            }
            quote!(match self { #(#arms)* })
        }
        Data::Union(data) => {
            return Err(syn::Error::new(
                data.union_token.span,
                "Audit cannot be derived for a union: which field is live is not known",
            ));
        }
    };
    let name = &input.ident;
    let (impl_generics, type_generics, _) = input.generics.split_for_impl();
    let predicates = bounds.predicates(&input.generics, quote!(::fictionet_buf::Audit));
    Ok(quote! {
        impl #impl_generics ::fictionet_buf::Audit for #name #type_generics
        where #(#predicates,)*
        {
            // A type with nothing to visit never reads `held`.
            #[allow(unused_variables)]
            fn audit(&self, held: &mut ::fictionet_buf::Held) {
                #body
            }
        }
    })
}

/// Writes a `Fork` that forks each field, with the same bounds as the
/// `Audit` derive. A field marked `#[fork(share)]` must have a type
/// written as a path ending in `Arc` with one type argument, such as
/// `Arc<T>` or `std::sync::Arc<T>`; an alias is refused, since a derive
/// sees only how a type is written. Its fork is a clone of the pointer,
/// which a type of that name that is not std's `Arc` fails to match, and
/// it adds no bound. A field written as an `Arc` without the mark is
/// refused, since `Arc` has no `Fork`: the error says to mark it, or to
/// hold the value itself.
#[proc_macro_derive(Fork, attributes(fork))]
pub fn derive_fork(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match fork(&input) {
        Ok(tokens) => tokens.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

fn fork(input: &DeriveInput) -> syn::Result<Tokens> {
    let params: Vec<Ident> = input
        .generics
        .type_params()
        .map(|param| param.ident.clone())
        .collect();
    let mut bounds = Bounds {
        name: &input.ident,
        params: &params,
        types: Vec::new(),
    };
    let kind = match &input.data {
        Data::Enum(_) => "an enum",
        Data::Struct(_) => "a struct",
        Data::Union(_) => "a union",
    };
    misplaced(&input.attrs, kind)?;
    let body = match &input.data {
        Data::Struct(data) => {
            let (pattern, forked) = fork_fields(quote!(Self), &data.fields, &mut bounds)?;
            quote!(let #pattern = self; #forked)
        }
        Data::Enum(data) if data.variants.is_empty() => quote!(match *self {}),
        Data::Enum(data) => {
            let mut arms = Vec::new();
            for variant in &data.variants {
                misplaced(&variant.attrs, "a variant")?;
                let name = &variant.ident;
                let (pattern, forked) =
                    fork_fields(quote!(Self::#name), &variant.fields, &mut bounds)?;
                arms.push(quote!(#pattern => #forked,));
            }
            quote!(match self { #(#arms)* })
        }
        Data::Union(data) => {
            return Err(syn::Error::new(
                data.union_token.span,
                "Fork cannot be derived for a union: which field is live is not known",
            ));
        }
    };
    let name = &input.ident;
    let (impl_generics, type_generics, _) = input.generics.split_for_impl();
    let predicates = bounds.predicates(&input.generics, quote!(::fictionet_buf::Fork));
    Ok(quote! {
        impl #impl_generics ::fictionet_buf::Fork for #name #type_generics
        where #(#predicates,)*
        {
            fn fork(&self) -> Self {
                #body
            }
        }
    })
}

/// A pattern that binds every field by reference, written with braces so
/// it fits named, tuple and unit shapes alike, and the value built from
/// their forks.
fn fork_fields(
    path: Tokens,
    fields: &Fields,
    bounds: &mut Bounds<'_>,
) -> syn::Result<(Tokens, Tokens)> {
    let mut parts = Vec::new();
    let mut forks = Vec::new();
    for (index, field) in fields.iter().enumerate() {
        let binding = format_ident!("__fork_{}", index);
        let (member, named) = match &field.ident {
            Some(name) => (syn::Member::Named(name.clone()), format!("`{name}`")),
            None => (syn::Member::Unnamed(index.into()), format!("field {index}")),
        };
        let forked = if shared(field)? {
            if !is_arc(&field.ty) {
                return Err(syn::Error::new_spanned(
                    &field.ty,
                    format!(
                        "{named} is marked #[fork(share)], but its type is not written as \
                         `Arc<..>` or a path ending in `Arc<..>`, such as `std::sync::Arc<..>`: \
                         only what an `Arc` points to can be shared between forks, and an alias \
                         for one is not accepted, since the derive sees only how a type is \
                         written"
                    ),
                ));
            }
            // A clone of the pointer, which a type written as `Arc<..>`
            // that is not std's `Arc` fails to match, at the field.
            quote_spanned!(field.ty.span()=> ::std::sync::Arc::clone(#binding))
        } else {
            if is_arc(&field.ty) {
                return Err(syn::Error::new_spanned(
                    &field.ty,
                    format!(
                        "{named} is written as an `Arc`, which has no Fork: mark it \
                         #[fork(share)] if what it points to is never written, or hold the value \
                         itself so that each fork has its own"
                    ),
                ));
            }
            bounds.note(&field.ty);
            quote!(::fictionet_buf::Fork::fork(#binding))
        };
        parts.push(quote!(#member: #binding));
        forks.push(quote!(#member: #forked));
    }
    Ok((quote!(#path { #(#parts,)* }), quote!(#path { #(#forks,)* })))
}

/// Whether the field is marked `#[fork(share)]`.
fn shared(field: &syn::Field) -> syn::Result<bool> {
    let mut share = false;
    for attr in field.attrs.iter().filter(|a| a.path().is_ident("fork")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("share") {
                share = true;
                Ok(())
            } else {
                let name = meta
                    .path
                    .get_ident()
                    .map_or_else(|| "this".to_string(), |ident| format!("`{ident}`"));
                Err(meta.error(format!(
                    "#[fork(..)] on a field takes only `share`, not {name}"
                )))
            }
        })?;
    }
    Ok(share)
}

/// Refuses `#[fork(..)]` among `attrs`, which belong to `kind`: a struct,
/// an enum or a variant. The attribute means something only on a field.
fn misplaced(attrs: &[syn::Attribute], kind: &str) -> syn::Result<()> {
    match attrs.iter().find(|a| a.path().is_ident("fork")) {
        Some(attr) => Err(syn::Error::new_spanned(
            attr,
            format!("#[fork(..)] goes on a field, not on {kind}"),
        )),
        None => Ok(()),
    }
}

/// Whether a field's type is written as an `Arc`: a path whose last part
/// is `Arc` with one type argument. An alias is not seen through. What
/// the path names is checked by the compiler, through the clone the
/// derive writes for it.
fn is_arc(ty: &Type) -> bool {
    match ty {
        Type::Group(group) => is_arc(&group.elem),
        Type::Paren(paren) => is_arc(&paren.elem),
        Type::Path(path) if path.qself.is_none() => path.path.segments.last().is_some_and(|last| {
            last.ident == "Arc"
                && matches!(&last.arguments, syn::PathArguments::AngleBracketed(args)
                        if args.args.len() == 1)
        }),
        _ => false,
    }
}

/// The types that need the derived trait as a bound: the field types that
/// name a generic parameter, or, for a field whose type names the type
/// being derived, the parameters it names.
struct Bounds<'a> {
    name: &'a Ident,
    params: &'a [Ident],
    types: Vec<Type>,
}

impl Bounds<'_> {
    fn note(&mut self, ty: &Type) {
        let mut finds = Finds {
            name: self.name,
            params: self.params,
            found: Vec::new(),
            recursive: false,
        };
        finds.visit_type(ty);
        if finds.recursive {
            for param in finds.found {
                self.bound(syn::parse_quote!(#param));
            }
        } else if !finds.found.is_empty() {
            self.bound(ty.clone());
        }
    }

    fn bound(&mut self, ty: Type) {
        if !self.types.contains(&ty) {
            self.types.push(ty);
        }
    }

    /// The type's own where clause, and a bound that each noted type
    /// implements `bound`.
    fn predicates(&self, generics: &syn::Generics, bound: Tokens) -> Vec<Tokens> {
        let mut predicates: Vec<Tokens> = generics
            .where_clause
            .iter()
            .flat_map(|clause| clause.predicates.iter().map(|p| quote!(#p)))
            .collect();
        for ty in &self.types {
            predicates.push(quote!(#ty: #bound));
        }
        predicates
    }
}

/// The generic parameters a type names, and whether it names the type
/// being derived.
struct Finds<'a> {
    name: &'a Ident,
    params: &'a [Ident],
    found: Vec<Ident>,
    recursive: bool,
}

impl<'ast> Visit<'ast> for Finds<'_> {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        if let Some(first) = path.segments.first()
            && self.params.contains(&first.ident)
            && !self.found.contains(&first.ident)
        {
            self.found.push(first.ident.clone());
        }
        if path
            .segments
            .iter()
            .any(|segment| segment.ident == *self.name)
            || path.is_ident("Self")
        {
            self.recursive = true;
        }
        syn::visit::visit_path(self, path);
    }
}

/// A pattern that binds every field to visit, by reference, and the visits.
fn visit_fields(
    path: Tokens,
    fields: &Fields,
    bounds: &mut Bounds<'_>,
) -> syn::Result<(Tokens, Vec<Tokens>)> {
    let mut visits = Vec::new();
    let mut parts = Vec::new();
    for (index, field) in fields.iter().enumerate() {
        let binding = format_ident!("__audit_{}", index);
        let skipped = skipped(field)?;
        let cfgs: Vec<_> = field
            .attrs
            .iter()
            .filter(|a| a.path().is_ident("cfg"))
            .collect();
        match &field.ident {
            // A named field is bound only when it is visited, and, like
            // its visit, only in the builds it exists in; the pattern's
            // `..` covers the rest.
            Some(name) => {
                if !skipped {
                    parts.push(quote!(#(#cfgs)* #name: #binding));
                }
            }
            None if !cfgs.is_empty() => {
                return Err(syn::Error::new_spanned(
                    field,
                    "Audit cannot be derived for a tuple variant with a field under #[cfg]; name its fields",
                ));
            }
            None => parts.push(if skipped { quote!(_) } else { quote!(#binding) }),
        }
        if !skipped {
            bounds.note(&field.ty);
            visits.push(quote!(#(#cfgs)* ::fictionet_buf::Audit::audit(#binding, held);));
        }
    }
    let pattern = match fields {
        Fields::Named(_) => quote!(#path { #(#parts,)* .. }),
        Fields::Unnamed(_) => quote!(#path ( #(#parts),* )),
        Fields::Unit => path,
    };
    Ok((pattern, visits))
}

/// Whether the field is marked `#[audit(skip)]`.
fn skipped(field: &syn::Field) -> syn::Result<bool> {
    let mut skip = false;
    for attr in field.attrs.iter().filter(|a| a.path().is_ident("audit")) {
        attr.parse_nested_meta(|meta| {
            if meta.path.is_ident("skip") {
                skip = true;
                Ok(())
            } else {
                Err(meta.error("the one audit field attribute is `skip`"))
            }
        })?;
    }
    Ok(skip)
}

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
//! The written code names `::fictionet_buf`, so a crate that derives
//! depends on `fictionet-buf` by that name.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote};
use syn::visit::Visit;
use syn::{Data, DeriveInput, Fields, Ident, Type, parse_macro_input};

/// Writes an `Audit` that visits each field not marked `#[audit(skip)]`.
/// A field whose type names one of the type's generic parameters adds a
/// bound that its type is `Audit`, so a field of an associated type, such
/// as a layer's event, needs nothing more.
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
    let (impl_generics, type_generics, where_clause) = input.generics.split_for_impl();
    let mut predicates: Vec<Tokens> = where_clause
        .map(|clause| clause.predicates.iter().map(|p| quote!(#p)).collect())
        .unwrap_or_default();
    for ty in &bounds.types {
        predicates.push(quote!(#ty: ::fictionet_buf::Audit));
    }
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

/// The field types that need an `Audit` bound: those that name a generic
/// parameter.
struct Bounds<'a> {
    params: &'a [Ident],
    types: Vec<Type>,
}

impl Bounds<'_> {
    fn note(&mut self, ty: &Type) {
        let mut finds = Finds {
            params: self.params,
            found: false,
        };
        finds.visit_type(ty);
        if finds.found && !self.types.contains(ty) {
            self.types.push(ty.clone());
        }
    }
}

/// Whether a type names one of the generic parameters.
struct Finds<'a> {
    params: &'a [Ident],
    found: bool,
}

impl<'ast> Visit<'ast> for Finds<'_> {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        if let Some(first) = path.segments.first()
            && self.params.contains(&first.ident)
        {
            self.found = true;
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
        if !skipped {
            bounds.note(&field.ty);
            visits.push(quote!(::fictionet_buf::Audit::audit(#binding, held);));
        }
        let bound = if skipped { quote!(_) } else { quote!(#binding) };
        parts.push(match &field.ident {
            Some(name) => quote!(#name: #bound),
            None => bound,
        });
    }
    let pattern = match fields {
        Fields::Named(_) => quote!(#path { #(#parts),* }),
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

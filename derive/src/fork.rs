//! `#[derive(Fork)]`: the copy of a machine that the copy of its world
//! holds.
//!
//! A field marked `#[fork]` holds buffers, directly or inside what it
//! holds, and is forked: its buffers keep their ids, which name the same
//! bytes in the copy of the memory. Every other field is plain and is
//! cloned. A buffer is not `Clone`, so a field that holds one and is not
//! marked does not compile.

use proc_macro2::TokenStream as Tokens;
use quote::{format_ident, quote, quote_spanned};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{Data, DeriveInput, Fields, Ident, Type};

/// The `Fork` of a struct or an enum.
pub fn expand(input: &DeriveInput) -> syn::Result<Tokens> {
    let params: Vec<Ident> = input
        .generics
        .type_params()
        .map(|param| param.ident.clone())
        .collect();
    let mut bounds = Bounds {
        name: &input.ident,
        params: &params,
        forked: Vec::new(),
        cloned: Vec::new(),
    };
    let kind = match &input.data {
        Data::Enum(_) => "an enum",
        Data::Struct(_) => "a struct",
        Data::Union(_) => "a union",
    };
    misplaced(&input.attrs, kind)?;
    let body = match &input.data {
        Data::Struct(data) => {
            let (pattern, copy) = fields(quote!(Self), &data.fields, &mut bounds)?;
            quote!(let #pattern = self; #copy)
        }
        Data::Enum(data) if data.variants.is_empty() => quote!(match *self {}),
        Data::Enum(data) => {
            let mut arms = Vec::new();
            for variant in &data.variants {
                misplaced(&variant.attrs, "a variant")?;
                let name = &variant.ident;
                let (pattern, copy) = fields(quote!(Self::#name), &variant.fields, &mut bounds)?;
                arms.push(quote!(#pattern => #copy,));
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
    let predicates = bounds.predicates(&input.generics);
    Ok(quote! {
        #[automatically_derived]
        impl #impl_generics ::fictionet_core::fork::Fork for #name #type_generics
        where #(#predicates,)*
        {
            // A type with no forked field never reads `__forking`, and a
            // plain field is cloned whether or not it is `Copy`.
            #[allow(unused_variables, clippy::clone_on_copy)]
            fn fork(&self, __forking: &::fictionet_core::fork::Forking) -> Self {
                #body
            }
        }
    })
}

/// A pattern that binds every field by reference, written with braces so
/// it fits named, tuple and unit shapes alike, and the value built from
/// the copies of the fields.
fn fields(path: Tokens, fields: &Fields, bounds: &mut Bounds<'_>) -> syn::Result<(Tokens, Tokens)> {
    let mut parts = Vec::new();
    let mut copies = Vec::new();
    for (index, field) in fields.iter().enumerate() {
        let binding = format_ident!("__fork_{}", index);
        let member = match &field.ident {
            Some(name) => syn::Member::Named(name.clone()),
            None => syn::Member::Unnamed(index.into()),
        };
        let copy = if forked(field)? {
            bounds.note(&field.ty, true);
            quote_spanned!(field.ty.span()=> ::fictionet_core::fork::Fork::fork(#binding, __forking))
        } else {
            bounds.note(&field.ty, false);
            quote_spanned!(field.ty.span()=> ::core::clone::Clone::clone(#binding))
        };
        parts.push(quote!(#member: #binding));
        copies.push(quote!(#member: #copy));
    }
    Ok((
        quote!(#path { #(#parts,)* }),
        quote!(#path { #(#copies,)* }),
    ))
}

/// Whether the field is marked `#[fork]`.
fn forked(field: &syn::Field) -> syn::Result<bool> {
    let mut marked = false;
    for attr in field.attrs.iter().filter(|a| a.path().is_ident("fork")) {
        attr.meta
            .require_path_only()
            .map_err(|error| syn::Error::new(error.span(), "#[fork] on a field takes nothing"))?;
        marked = true;
    }
    Ok(marked)
}

/// Refuses `#[fork]` among `attrs`, which belong to `kind`: a struct, an
/// enum or a variant. The attribute means something only on a field.
fn misplaced(attrs: &[syn::Attribute], kind: &str) -> syn::Result<()> {
    match attrs.iter().find(|a| a.path().is_ident("fork")) {
        Some(attr) => Err(syn::Error::new_spanned(
            attr,
            format!("#[fork] goes on a field, not on {kind}"),
        )),
        None => Ok(()),
    }
}

/// The types that need a bound: the field types that name a generic
/// parameter, or, for a field whose type names the type being derived,
/// the parameters it names, since a bound on the field's type would ask
/// for the impl being written. A forked field is bound by `Fork`, a
/// cloned one by `Clone`.
struct Bounds<'a> {
    name: &'a Ident,
    params: &'a [Ident],
    forked: Vec<Type>,
    cloned: Vec<Type>,
}

impl Bounds<'_> {
    fn note(&mut self, ty: &Type, forked: bool) {
        let mut finds = Finds {
            name: self.name,
            params: self.params,
            found: Vec::new(),
            recursive: false,
        };
        finds.visit_type(ty);
        let types = if forked {
            &mut self.forked
        } else {
            &mut self.cloned
        };
        let mut bound = |ty: Type| {
            if !types.contains(&ty) {
                types.push(ty);
            }
        };
        if finds.recursive {
            for param in finds.found {
                bound(syn::parse_quote!(#param));
            }
        } else if !finds.found.is_empty() {
            bound(ty.clone());
        }
    }

    /// The type's own where clause, and the bound of each noted type.
    fn predicates(&self, generics: &syn::Generics) -> Vec<Tokens> {
        let mut predicates: Vec<Tokens> = generics
            .where_clause
            .iter()
            .flat_map(|clause| clause.predicates.iter().map(|p| quote!(#p)))
            .collect();
        for ty in &self.forked {
            predicates.push(quote!(#ty: ::fictionet_core::fork::Fork));
        }
        for ty in &self.cloned {
            predicates.push(quote!(#ty: ::core::clone::Clone));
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

//! Derives for the traits in `fictionet-buf`, and `steps!` for the world
//! core.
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
//!
//! `steps!` writes a script of waits as a plain enum that is a step of a
//! Fictionet world, with one variant for each wait. Its code names
//! `::fictionet::world`, and `fictionet` re-exports it there.

mod steps;

use proc_macro::TokenStream;

/// Writes a script of waits as a plain enum: a step of a Fictionet world
/// with a variant for each wait, which holds the step waited on and the
/// values kept across it.
///
/// ```text
/// steps! {
///     /// What the script does.
///     #[derive(Fork)]
///     pub struct Echo: Step<State, Procs>(end: LinkEnd) -> u8 {
///         let got = <- recv(end): Recv;          // waits on a step, and binds its output
///         let byte: u8 = match got {             // an ordinary statement, with a branch
///             Ok(packet) => packet[0],
///             Err(Closed) => 0,
///         };
///         <- send(end, Packet::new([byte])): SendPacket;   // waits for ()
///         byte                                   // the script's value
///     }
/// }
/// ```
///
/// The head names the enum, the world it runs in as `Step<State, Procs>`
/// (generic parameters go after the name, as in `Echo<S, P>: Step<S, P>`,
/// with a `where` clause after the output), the script's inputs, which
/// `new` takes, and its output. Attributes, such as a derive of `Fork`
/// for a script whose steps and kept values fork, go on the enum. A wait
/// is `<- step: Type;`, with the type of the step it waits on.
///
/// Which values cross each wait is worked out from the script: a value
/// bound before a wait and used after it is kept in that wait's variant,
/// respecting shadowing by the wait's output and by local scopes. A
/// kept value needs a type the enum can name: an input's, the type
/// written in its `let`, or, for what a wait binds, the output of the
/// step waited on.
///
/// The script's limits, each refused with an error that names the value
/// or the construct:
///
/// - Code between waits is straight-line, with ordinary branches and
///   loops that do not wait. A wait is a statement of the script itself:
///   a loop that waits goes through `repeat`, whose body is a script of
///   its own.
/// - No `return` and no `?` in the script itself: it runs inside a step,
///   a part between waits at a time. Closures and local functions have
///   their own control flow. Its value is its last expression.
///   `break` and `continue` must target a loop or labelled block written
///   in the script. There are no `async` blocks in the script itself.
/// - Nothing is borrowed across a wait: kept values are moved into the
///   enum, which has no lifetime parameters. Explicit reference types
///   in inputs and kept values are refused by name; Rust checks types
///   hidden behind aliases and step outputs.
/// - A value kept across a wait is bound by itself, not inside a larger
///   pattern, and its type is known as above.
/// - A top-level `let` has an initializer and no `else`.
///
/// Macros are not expanded during this analysis. Their argument names
/// and format captures (including named widths and precisions) are
/// conservatively treated as uses. Do not hide bindings, control flow,
/// or uses absent from their arguments inside macros; put such code in
/// a function or a separate step. Ordinary Rust expressions keep only
/// the values they use after the wait.
///
/// The enum's `Step` steps the wait it is at, and when that is done runs
/// the code up to the next wait and steps that at once. Its `cancel`
/// cancels the step it waits on and gives back every value it keeps,
/// each of which is `GiveBack`. It is `Rebase` when its steps and kept
/// values are. The written code names `::fictionet::world`.
#[proc_macro]
pub fn steps(input: TokenStream) -> TokenStream {
    let script = parse_macro_input!(input as steps::Script);
    steps::expand(script)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}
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
/// `Audit` derive, and a `fork_into` that forks each field into the budget
/// it is given. A field marked `#[fork(share)]` must have a type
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
    let (body, body_into) = match &input.data {
        Data::Struct(data) => {
            let (pattern, forked, forked_into) =
                fork_fields(quote!(Self), &data.fields, &mut bounds)?;
            (
                quote!(let #pattern = self; #forked),
                quote!(let #pattern = self; #forked_into),
            )
        }
        Data::Enum(data) if data.variants.is_empty() => {
            (quote!(match *self {}), quote!(match *self {}))
        }
        Data::Enum(data) => {
            let mut arms = Vec::new();
            let mut arms_into = Vec::new();
            for variant in &data.variants {
                misplaced(&variant.attrs, "a variant")?;
                let name = &variant.ident;
                let (pattern, forked, forked_into) =
                    fork_fields(quote!(Self::#name), &variant.fields, &mut bounds)?;
                arms.push(quote!(#pattern => #forked,));
                arms_into.push(quote!(#pattern => #forked_into,));
            }
            (
                quote!(match self { #(#arms)* }),
                quote!(match self { #(#arms_into)* }),
            )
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

            fn fork_into(&self, __fork_budget: &::fictionet_buf::Budget) -> Self {
                #body_into
            }
        }
    })
}

/// A pattern that binds every field by reference, written with braces so
/// it fits named, tuple and unit shapes alike, and the value built from
/// their forks: by [`Fork::fork`], and by [`Fork::fork_into`] with the
/// budget it is given.
fn fork_fields(
    path: Tokens,
    fields: &Fields,
    bounds: &mut Bounds<'_>,
) -> syn::Result<(Tokens, Tokens, Tokens)> {
    let mut parts = Vec::new();
    let mut forks = Vec::new();
    let mut forks_into = Vec::new();
    for (index, field) in fields.iter().enumerate() {
        let binding = format_ident!("__fork_{}", index);
        let (member, named) = match &field.ident {
            Some(name) => (syn::Member::Named(name.clone()), format!("`{name}`")),
            None => (syn::Member::Unnamed(index.into()), format!("field {index}")),
        };
        let (forked, forked_into) = if shared(field)? {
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
            let shared = quote_spanned!(field.ty.span()=> ::fictionet_buf::__fork_share(#binding));
            (shared.clone(), shared)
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
            (
                quote!(::fictionet_buf::Fork::fork(#binding)),
                quote!(::fictionet_buf::Fork::fork_into(#binding, __fork_budget)),
            )
        };
        parts.push(quote!(#member: #binding));
        forks.push(quote!(#member: #forked));
        forks_into.push(quote!(#member: #forked_into));
    }
    Ok((
        quote!(#path { #(#parts,)* }),
        quote!(#path { #(#forks,)* }),
        quote!(#path { #(#forks_into,)* }),
    ))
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

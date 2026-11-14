//! `steps!`: a script of waits, written as a plain enum with one variant
//! per wait.
//!
//! The script is parsed into its inputs and a list of parts: ordinary
//! statements, and waits, each a step the script waits on. Which values
//! cross each wait is worked out from the names the script uses after
//! it: a name bound before a wait and used after it, with no `let` of the
//! same name between, is kept in that wait's variant. The variant holds
//! the step and those values, so its type must be written: the step's in
//! the wait, and each kept value's in its `let` or the script's inputs,
//! or, for what a wait binds, the output of the step it waited on.

use std::collections::BTreeSet;

use proc_macro2::{Span, TokenStream as Tokens, TokenTree};
use quote::{format_ident, quote, quote_spanned};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{
    Attribute, Expr, Generics, Ident, Pat, Stmt, Token, Type, Visibility, braced, parenthesized,
};

/// A whole script, as written.
pub(crate) struct Script {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    generics: Generics,
    state: Type,
    procs: Type,
    inputs: Vec<Input>,
    output: Type,
    parts: Vec<Part>,
    /// The script's value: its last expression, or `()` if it ends with a
    /// statement.
    tail: Option<Expr>,
}

/// One input of a script: a name, whether it is `mut`, and its type.
struct Input {
    name: Ident,
    mutable: bool,
    ty: Type,
}

/// One part of a script's body.
enum Part {
    /// An ordinary statement other than a `let`.
    Plain(Box<Stmt>),
    /// An ordinary `let`.
    Let(Box<Let>),
    /// A wait.
    Wait(Box<Wait>),
}

/// An ordinary `let`.
struct Let {
    pat: Pat,
    ty: Option<Type>,
    init: Expr,
}

/// A wait: `<- step: Type;`, or `let pattern = <- step: Type;`.
struct Wait {
    pat: Option<Pat>,
    ty: Option<Type>,
    step: Expr,
    step_ty: Type,
    span: Span,
}

impl Parse for Input {
    fn parse(input: ParseStream<'_>) -> syn::Result<Input> {
        let mutable = input.parse::<Option<Token![mut]>>()?.is_some();
        let name = input.parse()?;
        input.parse::<Token![:]>()?;
        Ok(Input {
            name,
            mutable,
            ty: input.parse()?,
        })
    }
}

/// Why a wait inside a group is refused.
const NESTED: &str = "a wait is a statement of the script itself, not inside a branch, a \
                      block or a loop: a loop that waits goes through `repeat`, and a branch \
                      that waits is a step of its own";

/// Whether the input goes on with a wait: `<-`.
fn at_wait(input: ParseStream<'_>) -> bool {
    input.peek(Token![<]) && input.peek2(Token![-])
}

/// Parses `<- step: Type;`, the `<-` not yet taken.
fn wait(input: ParseStream<'_>) -> syn::Result<(Expr, Type, Span)> {
    let arrow = input.parse::<Token![<]>()?;
    input.parse::<Token![-]>()?;
    let step: Expr = input.parse()?;
    if !input.peek(Token![:]) {
        return Err(syn::Error::new(
            step.span(),
            "write the type of the step this waits on after it, as in \
             `<- recv(end): Recv;`: the script keeps the step while it waits",
        ));
    }
    input.parse::<Token![:]>()?;
    let step_ty: Type = input.parse()?;
    if !input.peek(Token![;]) {
        return Err(input
            .error("end a wait with `;`: a script's value is an expression after its last wait"));
    }
    input.parse::<Token![;]>()?;
    Ok((step, step_ty, arrow.span))
}

impl Parse for Script {
    fn parse(input: ParseStream<'_>) -> syn::Result<Script> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis = input.parse()?;
        input.parse::<Token![struct]>()?;
        let name = input.parse()?;
        let mut generics: Generics = input.parse()?;
        input.parse::<Token![:]>()?;
        let step: Ident = input.parse()?;
        if step != "Step" {
            return Err(syn::Error::new(
                step.span(),
                "name the world the script runs in as `Step<State, Procs>`",
            ));
        }
        input.parse::<Token![<]>()?;
        let state = input.parse()?;
        input.parse::<Token![,]>()?;
        let procs = input.parse()?;
        input.parse::<Token![>]>()?;
        let inner;
        parenthesized!(inner in input);
        let inputs = Punctuated::<Input, Token![,]>::parse_terminated(&inner)?
            .into_iter()
            .collect();
        input.parse::<Token![->]>()?;
        let output = input.parse()?;
        generics.where_clause = input.parse()?;
        let body;
        braced!(body in input);
        if let Some(span) = nested_wait(body.fork().parse()?, false) {
            return Err(syn::Error::new(span, NESTED));
        }
        let mut parts = Vec::new();
        let mut tail = None;
        while !body.is_empty() {
            // The script's last expression, its value.
            let ahead = body.fork();
            if let Ok(expr) = ahead.parse::<Expr>()
                && ahead.is_empty()
            {
                use syn::parse::discouraged::Speculative;
                body.advance_to(&ahead);
                tail = Some(expr);
                break;
            }
            if at_wait(&body) {
                let (step, step_ty, span) = wait(&body)?;
                parts.push(Part::Wait(Box::new(Wait {
                    pat: None,
                    ty: None,
                    step,
                    step_ty,
                    span,
                })));
                continue;
            }
            if body.peek(Token![let]) {
                let ahead = body.fork();
                ahead.parse::<Token![let]>()?;
                let pat = Pat::parse_single(&ahead)?;
                let ty = if ahead.peek(Token![:]) {
                    ahead.parse::<Token![:]>()?;
                    Some(ahead.parse::<Type>()?)
                } else {
                    None
                };
                if ahead.peek(Token![=]) {
                    ahead.parse::<Token![=]>()?;
                    if at_wait(&ahead) {
                        let (step, step_ty, span) = wait(&ahead)?;
                        use syn::parse::discouraged::Speculative;
                        body.advance_to(&ahead);
                        parts.push(Part::Wait(Box::new(Wait {
                            pat: Some(pat),
                            ty,
                            step,
                            step_ty,
                            span,
                        })));
                        continue;
                    }
                }
            }
            let stmt: Stmt = body.parse()?;
            match stmt {
                Stmt::Local(local) => {
                    let Some(init) = local.init else {
                        return Err(syn::Error::new(
                            local.let_token.span,
                            "a script's `let` gives its value where it is written",
                        ));
                    };
                    if let Some((else_token, _)) = init.diverge {
                        return Err(syn::Error::new(
                            else_token.span,
                            "a script cannot use `let ... else`: its `else` would have to \
                             leave the script, which runs in a step; match on the value",
                        ));
                    }
                    let (pat, ty) = match local.pat {
                        Pat::Type(typed) => (*typed.pat, Some(*typed.ty)),
                        pat => (pat, None),
                    };
                    parts.push(Part::Let(Box::new(Let {
                        pat,
                        ty,
                        init: *init.expr,
                    })));
                }
                Stmt::Expr(expr, None) if body.is_empty() => tail = Some(expr),
                stmt => parts.push(Part::Plain(Box::new(stmt))),
            }
        }
        Ok(Script {
            attrs,
            vis,
            name,
            generics,
            state,
            procs,
            inputs,
            output,
            parts,
            tail,
        })
    }
}

/// What a script may not do, found in its code: a `return` or a `?`,
/// which would leave the step the script runs in, and a wait anywhere but
/// as a statement of the script itself. Closures and items written in the
/// script are their own code, and are not looked into.
struct Refused {
    errors: Vec<syn::Error>,
    loops: usize,
}

impl<'ast> Visit<'ast> for Refused {
    fn visit_expr_break(&mut self, node: &'ast syn::ExprBreak) {
        if self.loops == 0 && node.label.is_none() {
            self.errors.push(syn::Error::new_spanned(
                node,
                "a script's `break` must target a loop or labelled block written in the script",
            ));
        }
        syn::visit::visit_expr_break(self, node);
    }

    fn visit_expr_continue(&mut self, node: &'ast syn::ExprContinue) {
        if self.loops == 0 && node.label.is_none() {
            self.errors.push(syn::Error::new_spanned(
                node,
                "a script's `continue` must target a loop written in the script",
            ));
        }
    }

    fn visit_expr_loop(&mut self, node: &'ast syn::ExprLoop) {
        self.loops += 1;
        syn::visit::visit_expr_loop(self, node);
        self.loops -= 1;
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.loops += 1;
        syn::visit::visit_expr_while(self, node);
        self.loops -= 1;
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.loops += 1;
        self.visit_block(&node.body);
        self.loops -= 1;
    }

    fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
        self.errors.push(syn::Error::new(
            node.return_token.span,
            "a script cannot `return`: it runs in a step, one part between waits at a \
             time. End the script with its value as its last expression",
        ));
    }

    fn visit_expr_try(&mut self, node: &'ast syn::ExprTry) {
        self.errors.push(syn::Error::new(
            node.question_token.span,
            "a script cannot use `?`: it runs in a step, one part between waits at a \
             time. Match on the value instead",
        ));
    }

    fn visit_expr_closure(&mut self, _: &'ast syn::ExprClosure) {}

    fn visit_expr_async(&mut self, node: &'ast syn::ExprAsync) {
        self.errors.push(syn::Error::new(
            node.async_token.span,
            "a script has no `async` blocks: it waits with `<-`",
        ));
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}
}

/// A wait found inside a group, such as a branch, a block or a loop, in
/// `tokens`: `<` joined to `-`.
fn nested_wait(tokens: Tokens, nested: bool) -> Option<Span> {
    let mut previous: Option<proc_macro2::Punct> = None;
    for tree in tokens {
        match tree {
            TokenTree::Group(group) => {
                if let Some(span) = nested_wait(group.stream(), true) {
                    return Some(span);
                }
                previous = None;
            }
            TokenTree::Punct(punct) => {
                if nested
                    && punct.as_char() == '-'
                    && previous.as_ref().is_some_and(|before| {
                        before.as_char() == '<' && before.spacing() == proc_macro2::Spacing::Joint
                    })
                {
                    return previous.map(|before| before.span());
                }
                previous = Some(punct);
            }
            TokenTree::Ident(_) | TokenTree::Literal(_) => previous = None,
        }
    }
    None
}

/// The names code uses: single names in expressions, those in the tokens
/// of a macro, and those a format string names in braces.
#[derive(Default)]
struct Uses {
    names: BTreeSet<String>,
    bound: BTreeSet<String>,
}

impl Uses {
    fn name(&mut self, name: String) {
        if !self.bound.contains(&name) {
            self.names.insert(name);
        }
    }

    fn bind(&mut self, pat: &Pat) {
        self.bound.extend(
            bound_by(pat, None, None)
                .into_iter()
                .map(|binding| binding.name.unraw().to_string()),
        );
    }

    fn scope(&mut self, visit: impl FnOnce(&mut Self)) {
        let outer = self.bound.clone();
        visit(self);
        self.bound = outer;
    }

    fn tokens(&mut self, tokens: Tokens) {
        for tree in tokens {
            match tree {
                TokenTree::Ident(ident) => {
                    self.name(ident.unraw().to_string());
                }
                TokenTree::Group(group) => self.tokens(group.stream()),
                TokenTree::Literal(literal) => self.format_string(&literal.to_string()),
                TokenTree::Punct(_) => {}
            }
        }
    }

    /// Captures and named widths and precisions in a format string.
    fn format_string(&mut self, literal: &str) {
        let Ok(literal) = syn::parse_str::<syn::LitStr>(literal) else {
            return;
        };
        let value = literal.value();
        let mut rest = value.as_str();
        while let Some(open) = rest.find('{') {
            rest = &rest[open + 1..];
            if let Some(escaped) = rest.strip_prefix('{') {
                rest = escaped;
                continue;
            }
            let Some(close) = rest.find('}') else {
                break;
            };
            let field = &rest[..close];
            rest = &rest[close + 1..];
            let (argument, format) = field.split_once(':').unwrap_or((field, ""));
            if let Ok(name) = syn::parse_str::<Ident>(&format!("r#{}", argument.trim())) {
                self.name(name.unraw().to_string());
            }
            for before in format.split('$').take(format.matches('$').count()) {
                let name: String = before
                    .chars()
                    .rev()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect::<String>()
                    .chars()
                    .rev()
                    .collect();
                if !name.is_empty() {
                    self.name(name);
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for Uses {
    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if node.qself.is_none()
            && let Some(name) = node.path.get_ident()
        {
            self.name(name.unraw().to_string());
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_macro(&mut self, node: &'ast syn::Macro) {
        self.tokens(node.tokens.clone());
    }

    fn visit_block(&mut self, node: &'ast syn::Block) {
        self.scope(|uses| syn::visit::visit_block(uses, node));
    }

    fn visit_local(&mut self, node: &'ast syn::Local) {
        if let Some(init) = &node.init {
            self.visit_expr(&init.expr);
            if let Some((_, diverge)) = &init.diverge {
                self.visit_expr(diverge);
            }
        }
        self.bind(&node.pat);
    }

    fn visit_expr_closure(&mut self, node: &'ast syn::ExprClosure) {
        self.scope(|uses| {
            for pat in &node.inputs {
                uses.bind(pat);
            }
            uses.visit_expr(&node.body);
        });
    }

    fn visit_arm(&mut self, node: &'ast syn::Arm) {
        self.scope(|uses| {
            uses.bind(&node.pat);
            if let Some((_, guard)) = &node.guard {
                uses.visit_expr(guard);
            }
            uses.visit_expr(&node.body);
        });
    }

    fn visit_expr_for_loop(&mut self, node: &'ast syn::ExprForLoop) {
        self.visit_expr(&node.expr);
        self.scope(|uses| {
            uses.bind(&node.pat);
            uses.visit_block(&node.body);
        });
    }

    fn visit_expr_let(&mut self, node: &'ast syn::ExprLet) {
        self.visit_expr(&node.expr);
        self.bind(&node.pat);
    }

    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        self.scope(|uses| {
            uses.visit_expr(&node.cond);
            uses.visit_block(&node.then_branch);
        });
        if let Some((_, otherwise)) = &node.else_branch {
            self.visit_expr(otherwise);
        }
    }

    fn visit_expr_while(&mut self, node: &'ast syn::ExprWhile) {
        self.scope(|uses| {
            uses.visit_expr(&node.cond);
            uses.visit_block(&node.body);
        });
    }

    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr_const(&mut self, _: &'ast syn::ExprConst) {}
}

/// The names `code` uses.
fn uses_of(visit: impl FnOnce(&mut Uses)) -> BTreeSet<String> {
    let mut uses = Uses::default();
    visit(&mut uses);
    uses.names
}

/// A name bound before a wait.
#[derive(Clone)]
struct Binding {
    name: Ident,
    mutable: bool,
    /// Its type, if it is known: written, or the output of the step it was
    /// waited for.
    ty: Option<Type>,
    /// Bound alone, not inside a larger pattern.
    alone: bool,
}

/// The names a pattern binds.
fn bound_by(pat: &Pat, ty: Option<&Type>, output: Option<&Type>) -> Vec<Binding> {
    #[derive(Default)]
    struct Names(Vec<(Ident, bool)>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_pat_ident(&mut self, node: &'ast syn::PatIdent) {
            self.0.push((node.ident.clone(), node.mutability.is_some()));
            syn::visit::visit_pat_ident(self, node);
        }
    }
    let alone =
        matches!(pat, Pat::Ident(ident) if ident.subpat.is_none() && ident.by_ref.is_none());
    let mut names = Names::default();
    names.visit_pat(pat);
    names
        .0
        .into_iter()
        .map(|(name, mutable)| Binding {
            name,
            mutable,
            ty: if alone { ty.or(output).cloned() } else { None },
            alone,
        })
        .collect()
}

/// One wait, with what crosses it.
struct Crossing<'s> {
    /// The variant that holds it.
    variant: Ident,
    step: &'s Expr,
    step_ty: &'s Type,
    pat: Option<&'s Pat>,
    ty: Option<&'s Type>,
    kept: Vec<Binding>,
}

impl Script {
    /// Every error the script's code makes against the limits.
    fn refused(&self) -> Vec<syn::Error> {
        let mut refused = Refused {
            errors: Vec::new(),
            loops: 0,
        };
        for lifetime in self.generics.lifetimes() {
            refused.errors.push(syn::Error::new_spanned(
                lifetime,
                "a script has no lifetime parameters: it owns the values kept across waits",
            ));
        }
        for input in &self.inputs {
            if let Err(error) = owned(&input.ty, &input.name) {
                refused.errors.push(error);
            }
        }
        for part in &self.parts {
            match part {
                Part::Plain(stmt) => refused.visit_stmt(stmt),
                Part::Let(part) => refused.visit_expr(&part.init),
                Part::Wait(part) => refused.visit_expr(&part.step),
            }
        }
        if let Some(tail) = &self.tail {
            refused.visit_expr(tail);
        }
        refused.errors
    }

    /// The waits in order, each with the values kept across it.
    fn crossings(&self) -> syn::Result<Vec<Crossing<'_>>> {
        let world = (&self.state, &self.procs);
        let mut bound: Vec<Binding> = self
            .inputs
            .iter()
            .map(|input| Binding {
                name: input.name.clone(),
                mutable: input.mutable,
                ty: Some(input.ty.clone()),
                alone: true,
            })
            .collect();
        let mut crossings = Vec::new();
        for (at, part) in self.parts.iter().enumerate() {
            match part {
                Part::Plain(_) => {}
                Part::Let(part) => bind(&mut bound, bound_by(&part.pat, part.ty.as_ref(), None)),
                Part::Wait(part) => {
                    let Wait {
                        pat,
                        ty,
                        step,
                        step_ty,
                        span,
                    } = &**part;
                    let used = self.used_after(at);
                    let mut kept = Vec::new();
                    for binding in &bound {
                        if !used.contains(&binding.name.unraw().to_string()) {
                            continue;
                        }
                        if binding.ty.is_none() {
                            let mut error = syn::Error::new(
                                binding.name.span(),
                                if binding.alone {
                                    format!(
                                        "`{}` is used after a wait, so the script keeps it \
                                         across the wait: write its type, as in \
                                         `let {}: Type = ...`",
                                        binding.name, binding.name
                                    )
                                } else {
                                    format!(
                                        "`{}` is bound inside a pattern and used after a \
                                         wait: bind it by itself, with its type, to keep it \
                                         across the wait",
                                        binding.name
                                    )
                                },
                            );
                            error.combine(syn::Error::new(*span, "the wait it crosses"));
                            return Err(error);
                        }
                        owned(binding.ty.as_ref().expect("checked above"), &binding.name)?;
                        kept.push(binding.clone());
                    }
                    crossings.push(Crossing {
                        variant: format_ident!("Wait{}", crossings.len() + 1),
                        step,
                        step_ty,
                        pat: pat.as_ref(),
                        ty: ty.as_ref(),
                        kept,
                    });
                    if let Some(pat) = pat {
                        let (state, procs) = world;
                        let output: Type = syn::parse_quote!(
                            <#step_ty as ::fictionet_world::world::Step<#state, #procs>>::Output
                        );
                        bind(&mut bound, bound_by(pat, ty.as_ref(), Some(&output)));
                    }
                }
            }
        }
        Ok(crossings)
    }

    /// The names used after part `at` before a `let` of the script binds
    /// them again.
    fn used_after(&self, at: usize) -> BTreeSet<String> {
        let mut used = BTreeSet::new();
        let mut rebound = BTreeSet::new();
        if let Part::Wait(part) = &self.parts[at]
            && let Some(pat) = &part.pat
        {
            rebound.extend(
                bound_by(pat, None, None)
                    .into_iter()
                    .map(|binding| binding.name.unraw().to_string()),
            );
        }
        let mut note = |names: BTreeSet<String>, rebound: &BTreeSet<String>| {
            used.extend(names.into_iter().filter(|name| !rebound.contains(name)));
        };
        for part in &self.parts[at + 1..] {
            match part {
                Part::Plain(stmt) => note(uses_of(|uses| uses.visit_stmt(stmt)), &rebound),
                Part::Let(part) => {
                    note(uses_of(|uses| uses.visit_expr(&part.init)), &rebound);
                    for binding in bound_by(&part.pat, None, None) {
                        rebound.insert(binding.name.unraw().to_string());
                    }
                }
                Part::Wait(part) => {
                    note(uses_of(|uses| uses.visit_expr(&part.step)), &rebound);
                    for binding in part.pat.iter().flat_map(|pat| bound_by(pat, None, None)) {
                        rebound.insert(binding.name.unraw().to_string());
                    }
                }
            }
        }
        if let Some(tail) = &self.tail {
            note(uses_of(|uses| uses.visit_expr(tail)), &rebound);
        }
        used
    }
}

/// Stored values cannot contain a reference. Function signatures do not
/// store the values they borrow when called.
fn owned(ty: &Type, name: &Ident) -> syn::Result<()> {
    struct References(bool);
    impl<'ast> Visit<'ast> for References {
        fn visit_type_reference(&mut self, _: &'ast syn::TypeReference) {
            self.0 = true;
        }

        fn visit_type_bare_fn(&mut self, _: &'ast syn::TypeBareFn) {}
    }
    let mut references = References(false);
    references.visit_type(ty);
    if references.0 {
        Err(syn::Error::new_spanned(
            name,
            format!(
                "`{name}` contains a borrow: a script owns its inputs and the values kept across waits"
            ),
        ))
    } else {
        Ok(())
    }
}

/// Adds `new` to what is bound, a name bound again replacing the old.
fn bind(bound: &mut Vec<Binding>, new: Vec<Binding>) {
    for binding in new {
        bound.retain(|old| old.name.unraw() != binding.name.unraw());
        bound.push(binding);
    }
}

/// A name as a pattern that binds it, `mut` if it was.
fn binder(binding: &Binding) -> Tokens {
    let name = &binding.name;
    if binding.mutable {
        quote!(mut #name)
    } else {
        quote!(#name)
    }
}

/// Writes the enum, its constructor, its `Step` and its `Rebase`.
pub(crate) fn expand(script: Script) -> syn::Result<Tokens> {
    let mut refused = script.refused().into_iter();
    if let Some(mut error) = refused.next() {
        for more in refused {
            error.combine(more);
        }
        return Err(error);
    }
    let crossings = script.crossings()?;
    let Script {
        attrs,
        vis,
        name,
        generics,
        state,
        procs,
        inputs,
        output,
        parts,
        tail,
    } = &script;
    let env = Ident::new("env", Span::mixed_site());
    let step = Ident::new("step", Span::mixed_site());
    let done = Ident::new("output", Span::mixed_site());
    let now = Ident::new("basis", Span::mixed_site());
    let world = quote!(::fictionet_world::world);
    let phantom = quote!(::core::marker::PhantomData<fn(&mut #state, &mut #procs)>);

    let (impl_generics, type_generics, _) = generics.split_for_impl();
    let user_where: Vec<Tokens> = generics
        .where_clause
        .iter()
        .flat_map(|clause| clause.predicates.iter().map(|p| quote!(#p)))
        .collect();
    let input_types: Vec<&Type> = inputs.iter().map(|input| &input.ty).collect();
    let input_names: Vec<&Ident> = inputs.iter().map(|input| &input.name).collect();
    let input_binders: Vec<Tokens> = inputs
        .iter()
        .map(|input| {
            binder(&Binding {
                name: input.name.clone(),
                mutable: input.mutable,
                ty: None,
                alone: true,
            })
        })
        .collect();
    let kept_types = |crossing: &Crossing<'_>| -> Vec<Type> {
        crossing
            .kept
            .iter()
            .map(|binding| binding.ty.clone().expect("checked when kept"))
            .collect()
    };
    let every_held: Vec<Type> = input_types
        .iter()
        .map(|ty| (*ty).clone())
        .chain(crossings.iter().flat_map(kept_types))
        .collect();
    let give_back_bounds: Vec<Tokens> = every_held
        .iter()
        .map(|ty| quote_spanned!(ty.span()=> #ty: #world::GiveBack))
        .collect();
    let rebase_bounds: Vec<Tokens> = every_held
        .iter()
        .chain(crossings.iter().map(|crossing| crossing.step_ty))
        .map(|ty| quote!(for<'__rebase> #ty: #world::Rebase))
        .collect();

    // The variants.
    let wait_variants = crossings.iter().enumerate().map(|(index, crossing)| {
        let variant = &crossing.variant;
        let step_ty = crossing.step_ty;
        let kept = kept_types(crossing);
        let doc = format!(
            "Waiting at wait {} of the script: the step it waits on, then the values \
             kept across it.",
            index + 1
        );
        quote!(#[doc = #doc] #variant(#step_ty #(, #kept)*),)
    });

    // The code from one wait, or the start, to the next.
    let segment = |from: usize, to: usize| -> Tokens {
        let statements = parts[from..to].iter().map(|part| match part {
            Part::Plain(stmt) if matches!(&**stmt, Stmt::Item(_)) => quote!(),
            Part::Plain(stmt) => quote!(#stmt),
            Part::Let(part) => {
                let Let { pat, ty, init } = &**part;
                match ty {
                    Some(ty) => quote!(let #pat: #ty = #init;),
                    None => quote!(let #pat = #init;),
                }
            }
            Part::Wait(_) => unreachable!("a segment ends at a wait"),
        });
        let next = crossings
            .iter()
            .zip(wait_positions(parts))
            .find(|(_, position)| *position == to)
            .map(|(crossing, _)| crossing);
        let end = match next {
            Some(next) => {
                let variant = &next.variant;
                let make = next.step;
                let kept = next.kept.iter().map(|binding| &binding.name);
                quote! {
                    let #step = #make;
                    *self = #name::#variant(#step #(, #kept)*);
                    continue;
                }
            }
            None => match tail {
                Some(tail) => quote!(return ::core::task::Poll::Ready(#tail);),
                None => quote!(return ::core::task::Poll::Ready(());),
            },
        };
        quote!(#(#statements)* #end)
    };
    let positions: Vec<usize> = wait_positions(parts).collect();
    let mut bounds = positions.clone();
    bounds.push(parts.len());
    let start_segment = segment(0, bounds[0]);
    let wait_arms = crossings.iter().enumerate().map(|(index, crossing)| {
        let variant = &crossing.variant;
        let binders: Vec<Tokens> = crossing.kept.iter().map(binder).collect();
        let names: Vec<&Ident> = crossing.kept.iter().map(|binding| &binding.name).collect();
        let bind_output = match (crossing.pat, crossing.ty) {
            (Some(pat), Some(ty)) => quote!(let #pat: #ty = #done;),
            (Some(pat), None) => quote!(let #pat = #done;),
            (None, _) => quote!(let () = #done;),
        };
        let rest = segment(positions[index] + 1, bounds[index + 1]);
        quote! {
            #name::#variant(mut #step #(, #binders)*) => {
                match #world::Step::<#state, #procs>::step(&mut #step, #env) {
                    ::core::task::Poll::Pending => {
                        *self = #name::#variant(#step #(, #names)*);
                        return ::core::task::Poll::Pending;
                    }
                    ::core::task::Poll::Ready(#done) => {
                        #bind_output
                        #rest
                    }
                }
            }
        }
    });
    let cancel_arms = crossings.iter().map(|crossing| {
        let variant = &crossing.variant;
        let names: Vec<&Ident> = crossing.kept.iter().map(|binding| &binding.name).collect();
        quote! {
            #name::#variant(#step #(, #names)*) => {
                #world::Step::<#state, #procs>::cancel(#step, #env);
                #(#world::GiveBack::give_back(#names, #env);)*
            }
        }
    });
    let rebase_arms = crossings.iter().map(|crossing| {
        let variant = &crossing.variant;
        let names: Vec<&Ident> = crossing.kept.iter().map(|binding| &binding.name).collect();
        quote! {
            #name::#variant(#step #(, #names)*) => {
                #world::Rebase::rebase(#step, #now);
                #(#world::Rebase::rebase(#names, #now);)*
            }
        }
    });
    let new_doc = "Makes the script from its inputs. Its first step runs the script up to \
                   its first wait.";
    let items = parts.iter().filter_map(|part| match part {
        Part::Plain(stmt) if matches!(&**stmt, Stmt::Item(_)) => Some(stmt),
        _ => None,
    });

    Ok(quote! {
        #(#attrs)*
        #vis enum #name #generics
        where #(#user_where,)*
        {
            /// Not stepped yet: the script's inputs.
            Start(#(#input_types),*),
            #(#wait_variants)*
            /// Done, or between two of its parts while it is stepped.
            Done(#phantom),
        }

        impl #impl_generics #name #type_generics
        where #(#user_where,)*
        {
            #[doc = #new_doc]
            #[allow(clippy::too_many_arguments, reason = "one argument for each input of the script")]
            #vis fn new(#(#input_names: #input_types),*) -> Self {
                #name::Start(#(#input_names),*)
            }
        }

        impl #impl_generics #world::Step<#state, #procs> for #name #type_generics
        where #(#user_where,)* #(#give_back_bounds,)*
        {
            type Output = #output;

            fn step(
                &mut self,
                #env: &mut #world::Env<'_, #state, #procs>,
            ) -> ::core::task::Poll<#output> {
                #(#items)*
                loop {
                    match ::core::mem::replace(self, #name::Done(::core::marker::PhantomData)) {
                        #name::Start(#(#input_binders),*) => {
                            #start_segment
                        }
                        #(#wait_arms)*
                        #name::Done(_) => panic!("a script is not stepped after it is done"),
                    }
                }
            }

            fn cancel(self, #env: &mut #world::Env<'_, #state, #procs>) {
                match self {
                    #name::Start(#(#input_names),*) => {
                        #(#world::GiveBack::give_back(#input_names, #env);)*
                    }
                    #(#cancel_arms)*
                    #name::Done(_) => {}
                }
            }
        }

        impl #impl_generics #world::Rebase for #name #type_generics
        where #(#user_where,)* #(#rebase_bounds,)*
        {
            fn rebase(&mut self, #now: &mut #world::Basis) {
                match self {
                    #name::Start(#(#input_names),*) => {
                        #(#world::Rebase::rebase(#input_names, #now);)*
                    }
                    #(#rebase_arms)*
                    #name::Done(_) => {}
                }
            }
        }
    })
}

/// Where the waits are among the parts.
fn wait_positions(parts: &[Part]) -> impl Iterator<Item = usize> + '_ {
    parts
        .iter()
        .enumerate()
        .filter(|(_, part)| matches!(part, Part::Wait(_)))
        .map(|(at, _)| at)
}

#[cfg(test)]
mod tests;

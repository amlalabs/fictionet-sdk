//! `#[traced(module::name, after_args...)]`: records a call of the TCP
//! layer for the clause checker (feature `trace` of `fictionet-layer-tcp`).
//!
//! The layer puts it on its entry points as
//! `#[cfg_attr(feature = "trace", fictionet_layer_tcp_trace_derive::traced(...))]`,
//! so without the feature the source the compiler (and Charon) reads is
//! unchanged. With it, the function's body runs as a labelled block (each
//! `return` becomes a `break` out of it), between two calls into the
//! layer's `trace` module:
//!
//! ```text
//! let mark = crate::trace::module::name_before(&mut *self, &arg1, &arg2, ...);
//! let mut ret = 'body: { ...the body... };
//! crate::trace::module::name_after(mark, &mut *self, &after_arg..., &mut ret);
//! ret
//! ```
//!
//! The body must not use `?`, which would leave it without the second call.

use proc_macro::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};

/// How a function takes `self`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum SelfKind {
    None,
    Ref,
    Mut,
    Value,
}

fn error(message: &str) -> TokenStream {
    format!("compile_error!({message:?});")
        .parse()
        .unwrap_or_default()
}

fn is_punct(t: &TokenTree, c: char) -> bool {
    matches!(t, TokenTree::Punct(p) if p.as_char() == c)
}

fn is_ident(t: &TokenTree, s: &str) -> bool {
    matches!(t, TokenTree::Ident(i) if i.to_string() == s)
}

/// Splits a parameter list at its top-level commas (commas inside `<...>`
/// belong to a type).
fn split_params(stream: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut out = Vec::new();
    let mut current = Vec::new();
    let mut angle = 0usize;
    let mut previous_dash = false;
    for t in stream {
        let dash = is_punct(&t, '-');
        if is_punct(&t, '<') {
            angle += 1;
        } else if is_punct(&t, '>') && !previous_dash {
            angle = angle.saturating_sub(1);
        }
        previous_dash = dash;
        if is_punct(&t, ',') && angle == 0 {
            out.push(core::mem::take(&mut current));
        } else {
            current.push(t);
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

/// The name a parameter binds, and whether it is `self`.
fn param_name(param: &[TokenTree]) -> Option<(String, SelfKind)> {
    // The first `:` that is not half of `::`.
    let mut colon = None;
    let mut i = 0;
    while i < param.len() {
        if let TokenTree::Punct(p) = &param[i]
            && p.as_char() == ':'
        {
            if p.spacing() == Spacing::Joint && i + 1 < param.len() && is_punct(&param[i + 1], ':')
            {
                i += 2;
                continue;
            }
            colon = Some(i);
            break;
        }
        i += 1;
    }
    let head = &param[..colon.unwrap_or(param.len())];
    let name = head.iter().rev().find_map(|t| match t {
        TokenTree::Ident(i) if i.to_string() != "mut" => Some(i.to_string()),
        _ => None,
    })?;
    if name == "self" {
        let reference = head.iter().any(|t| is_punct(t, '&'));
        let mutable = head.iter().any(|t| is_ident(t, "mut"));
        let kind = match (reference, mutable) {
            (true, true) => SelfKind::Mut,
            (true, false) => SelfKind::Ref,
            _ => SelfKind::Value,
        };
        return Some((name, kind));
    }
    Some((name, SelfKind::None))
}

/// The body with each `return` made a `break` out of the labelled block;
/// `false` when it uses `?`.
fn rewrite(stream: TokenStream, ok: &mut bool) -> TokenStream {
    let mut out = Vec::new();
    for t in stream {
        match t {
            TokenTree::Ident(i) if i.to_string() == "return" => {
                out.push(TokenTree::Ident(Ident::new("break", i.span())));
                let label: TokenStream = "'__trace_body".parse().unwrap_or_default();
                out.extend(label);
            }
            TokenTree::Punct(p) if p.as_char() == '?' => {
                *ok = false;
                out.push(TokenTree::Punct(p));
            }
            TokenTree::Group(g) => {
                let mut inner = Group::new(g.delimiter(), rewrite(g.stream(), ok));
                inner.set_span(g.span());
                out.push(TokenTree::Group(inner));
            }
            other => out.push(other),
        }
    }
    out.into_iter().collect()
}

fn ident(s: &str) -> TokenTree {
    TokenTree::Ident(Ident::new(s, Span::call_site()))
}

fn punct(c: char) -> TokenTree {
    TokenTree::Punct(Punct::new(c, Spacing::Alone))
}

/// `&mut *self`, `&*self`, `&self` or `&name`.
fn borrow(name: &str, kind: SelfKind) -> Vec<TokenTree> {
    match kind {
        SelfKind::Mut => vec![punct('&'), ident("mut"), punct('*'), ident("self")],
        SelfKind::Ref => vec![punct('&'), punct('*'), ident("self")],
        SelfKind::Value => vec![punct('&'), ident("self")],
        SelfKind::None => vec![punct('&'), ident(name)],
    }
}

fn hook(module: &[String], name: &str, suffix: &str) -> Vec<TokenTree> {
    let mut path = String::from("crate::trace");
    for m in module {
        path.push_str("::");
        path.push_str(m);
    }
    path.push_str("::");
    path.push_str(name);
    path.push_str(suffix);
    path.parse::<TokenStream>()
        .unwrap_or_default()
        .into_iter()
        .collect()
}

fn call(callee: Vec<TokenTree>, args: Vec<Vec<TokenTree>>) -> Vec<TokenTree> {
    let mut inner = Vec::new();
    for (i, a) in args.into_iter().enumerate() {
        if i > 0 {
            inner.push(punct(','));
        }
        inner.extend(a);
    }
    let mut out = callee;
    out.push(TokenTree::Group(Group::new(
        Delimiter::Parenthesis,
        inner.into_iter().collect(),
    )));
    out
}

/// The attribute's words: the hook's path, then the names of the
/// arguments the second call reads.
fn attribute(attr: TokenStream) -> (Vec<String>, Vec<String>) {
    let mut path = Vec::new();
    let mut after_names = Vec::new();
    let mut in_path = true;
    for t in attr {
        match &t {
            TokenTree::Punct(p) if p.as_char() == ',' => in_path = false,
            TokenTree::Ident(i) if in_path => path.push(i.to_string()),
            TokenTree::Ident(i) => after_names.push(i.to_string()),
            _ => {}
        }
    }
    (path, after_names)
}

/// The new body: the two calls around the old one.
fn body_with_hooks(
    (module, name): (&[String], &str),
    before_args: Vec<Vec<TokenTree>>,
    after_args: Vec<Vec<TokenTree>>,
    rewritten: TokenStream,
) -> TokenStream {
    let mut new_body: Vec<TokenTree> = Vec::new();
    new_body.extend([ident("let"), ident("__trace_mark"), punct('=')]);
    new_body.extend(call(hook(module, name, "_before"), before_args));
    new_body.push(punct(';'));
    new_body.extend(
        "#[allow(unused_mut, clippy::let_and_return, clippy::needless_late_init)] let mut __trace_ret = '__trace_body:"
            .parse::<TokenStream>()
            .unwrap_or_default(),
    );
    new_body.push(TokenTree::Group(Group::new(Delimiter::Brace, rewritten)));
    new_body.push(punct(';'));
    new_body.extend(call(hook(module, name, "_after"), after_args));
    new_body.push(punct(';'));
    new_body.push(ident("__trace_ret"));
    new_body.into_iter().collect()
}

/// See the crate documentation.
#[proc_macro_attribute]
pub fn traced(attr: TokenStream, item: TokenStream) -> TokenStream {
    let (path, after_names) = attribute(attr);
    let Some((name, module)) = path.split_last() else {
        return error("traced: name the hook, as `module::name`");
    };
    let tokens: Vec<TokenTree> = item.into_iter().collect();
    let Some(fn_at) = tokens.iter().position(|t| is_ident(t, "fn")) else {
        return error("traced: not a function");
    };
    let Some(params) = tokens[fn_at..].iter().find_map(|t| match t {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Parenthesis => Some(g.stream()),
        _ => None,
    }) else {
        return error("traced: no parameters");
    };
    let Some(TokenTree::Group(body)) = tokens.last() else {
        return error("traced: no body");
    };
    if body.delimiter() != Delimiter::Brace {
        return error("traced: no body");
    }

    let mut before_args = Vec::new();
    let mut self_kind = SelfKind::None;
    for p in split_params(params) {
        let Some((n, kind)) = param_name(&p) else {
            return error("traced: a parameter without a name");
        };
        if kind != SelfKind::None {
            self_kind = kind;
        }
        before_args.push(borrow(&n, kind));
    }
    let mut ok = true;
    let rewritten = rewrite(body.stream(), &mut ok);
    if !ok {
        return error("traced: the body uses `?`");
    }
    let mut after_args = vec![vec![ident("__trace_mark")]];
    if self_kind != SelfKind::None {
        after_args.push(borrow("self", self_kind));
    }
    for n in &after_names {
        after_args.push(borrow(n, SelfKind::None));
    }
    after_args.push(vec![punct('&'), ident("mut"), ident("__trace_ret")]);

    let mut out: Vec<TokenTree> = tokens[..tokens.len() - 1].to_vec();
    let new_body = body_with_hooks((module, name), before_args, after_args, rewritten);
    let mut g = Group::new(Delimiter::Brace, new_body);
    g.set_span(body.span());
    out.push(TokenTree::Group(g));
    out.into_iter().collect()
}

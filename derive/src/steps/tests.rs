//! Exercises the macro's refusals without invoking a separate compiler.

use super::{Script, expand};
use proc_macro2::TokenStream;
use quote::quote;

fn refuses(script: TokenStream, construct: &str) {
    let error = syn::parse2::<Script>(script).and_then(expand).unwrap_err();
    assert!(
        error.to_string().contains(construct),
        "the diagnostic must name {construct}: {error}"
    );
}

#[test]
fn an_untyped_value_crossing_a_wait_is_named() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> u32 {
                let carried = 1;
                <- sleep(ms(1)): Sleep;
                carried
            }
        },
        "carried",
    );
}

#[test]
fn destructured_values_crossing_a_wait_are_named() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> u32 {
                let (carried, _): (u32, u32) = (1, 2);
                <- sleep(ms(1)): Sleep;
                carried
            }
        },
        "carried",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> u32 {
                let (carried, _) = <- done((1u32, 2u32)): Done<(u32, u32)>;
                <- sleep(ms(1)): Sleep;
                carried
            }
        },
        "carried",
    );
}

#[test]
fn waits_inside_branches_blocks_loops_and_closures_are_refused() {
    for body in [
        quote! { if true { <- sleep(ms(1)): Sleep; } },
        quote! { { <- sleep(ms(1)): Sleep; } },
        quote! { loop { <- sleep(ms(1)): Sleep; } },
        quote! { while true { <- sleep(ms(1)): Sleep; } },
        quote! { for _ in 0..1 { <- sleep(ms(1)): Sleep; } },
        quote! { match true { true => { <- sleep(ms(1)): Sleep; }, false => {} } },
        quote! { let closure = || { <- sleep(ms(1)): Sleep; }; },
    ] {
        refuses(
            quote! { struct Example: Step<(), Example>() -> () { #body } },
            "wait",
        );
    }
}

#[test]
fn return_and_try_cannot_leave_a_script_segment() {
    for body in [
        quote! { return; },
        quote! { if true { return; } },
        quote! { <- { return; done(()) }: Done<()>; },
    ] {
        refuses(
            quote! { struct Example: Step<(), Example>() -> () { #body } },
            "return",
        );
    }
    for body in [
        quote! { let value = Some(1)?; },
        quote! { <- done(Some(())?): Done<()>; },
        quote! { Some(())? },
    ] {
        refuses(
            quote! { struct Example: Step<(), Example>() -> () { #body } },
            "?",
        );
    }
}

#[test]
fn independent_closures_and_items_can_return_and_use_try() {
    let script = syn::parse2::<Script>(quote! {
        struct Example: Step<(), Example>() -> () {
            fn helper() -> Option<()> { Some(())?; return Some(()); }
            let helper = || -> Option<()> { Some(())?; return Some(()); };
            let _ = helper();
            <- done(()): Done<()>;
        }
    })
    .unwrap();
    expand(script).unwrap();
}

#[test]
fn async_and_escaping_let_else_are_refused() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { let task = async {}; }
        },
        "async",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { let Some(value) = Some(1) else { return; }; }
        },
        "let ... else",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { let value: u32; }
        },
        "let",
    );
}

#[test]
fn wait_syntax_errors_name_the_missing_construct() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { <- sleep(ms(1)); }
        },
        "type",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { <- sleep(ms(1)): Sleep }
        },
        ";",
    );
    refuses(
        quote! {
            struct Example: Future<(), Example>() -> () {}
        },
        "Step",
    );
}

#[test]
fn borrowed_values_are_refused_by_name() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> usize {
                let owned = String::from("hello");
                let borrowed: &str = &owned;
                <- sleep(ms(1)): Sleep;
                borrowed.len()
            }
        },
        "borrowed",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>(borrowed: &'static str) -> usize {
                <- sleep(ms(1)): Sleep;
                borrowed.len()
            }
        },
        "borrowed",
    );
}

#[test]
fn lifetime_parameters_are_refused() {
    refuses(
        quote! {
            struct Example<'a>: Step<(), Example<'a>>(value: &'a str) -> () {}
        },
        "lifetime",
    );
}

#[test]
fn loop_control_must_target_a_loop_written_in_the_script() {
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { continue; }
        },
        "continue",
    );
    refuses(
        quote! {
            struct Example: Step<(), Example>() -> () { break Poll::Ready(()); }
        },
        "break",
    );
}

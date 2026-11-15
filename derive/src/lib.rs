//! `#[derive(Fork)]` for `fictionet-core`, and `steps!` for the world
//! core.
//!
//! `#[derive(Fork)]` writes the copy of a machine that the copy of its
//! world holds. A field marked `#[fork]` is forked, and every other field
//! is cloned. The written code names `::fictionet_core`, so a crate that
//! derives depends on `fictionet-core` by that name.
//!
//! `steps!` writes a script of waits as a plain enum that is a step of a
//! Fictionet world, with one variant for each wait. Its code names
//! `::fictionet_world::world`, the world core's crate.

mod fork;
mod steps;

use proc_macro::TokenStream;
use syn::{DeriveInput, parse_macro_input};

/// Writes a `Fork` that forks each field marked `#[fork]` and clones each
/// other field. A field whose type names one of the type's generic
/// parameters adds a bound on its type: `Fork` when it is marked, `Clone`
/// when it is not.
#[proc_macro_derive(Fork, attributes(fork))]
pub fn derive_fork(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    fork::expand(&input)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

/// Writes a script of waits as a plain enum: a step of a Fictionet world
/// with a variant for each wait, which holds the step waited on and the
/// values kept across it.
///
/// ```text
/// steps! {
///     /// What the script does.
///     #[derive(Clone)]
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
/// `new` takes, and its output. Attributes, such as a derive of `Clone`
/// for a script whose steps and kept values clone, go on the enum. A wait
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
/// values are. The written code names `::fictionet_world::world`.
#[proc_macro]
pub fn steps(input: TokenStream) -> TokenStream {
    let script = parse_macro_input!(input as steps::Script);
    steps::expand(script)
        .unwrap_or_else(syn::Error::into_compile_error)
        .into()
}

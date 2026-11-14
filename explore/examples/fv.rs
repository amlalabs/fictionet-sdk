//! Explores the `fv/` specifications that are written as a
//! [`Spec`](fictionet_fv::spec::Spec): every choice in every state, within
//! bounds, through `fictionet_explore`, with the same check the fuzz
//! target runs.
//!
//! ```sh
//! cargo run --release -p fictionet-explore --example fv -- [states] [depth] [spec]...
//! ```
//!
//! It lives here, not in `fv/`, so that the fuzz targets and the breakage
//! runner build `fictionet` without the explorer's `explore` feature.

use fictionet_explore::{Bounds, Model, StateKey, explore};
use fictionet_fv::spec::Spec;

/// A spec as the explorer's model.
struct Explored<S>(S);

/// A spec's state, with its key and clock kept beside it.
struct Kept<S: Spec> {
    state: S::State,
    key: S::Key,
    clock: u64,
}

impl<S: Spec> StateKey for Kept<S> {
    type Key = S::Key;
    type Clock = u64;

    fn key(&self) -> S::Key {
        self.key.clone()
    }

    fn clock(&self) -> u64 {
        self.clock
    }
}

impl<S: Spec> Model for Explored<S> {
    type State = Kept<S>;
    type Choice = S::Choice;
    type Violation = fictionet_fv::spec::Why;

    fn start(&self) -> Kept<S> {
        let state = self.0.start();
        Kept {
            key: self.0.key(&state),
            clock: self.0.clock(&state),
            state,
        }
    }

    fn choices(&self, state: &Kept<S>, out: &mut Vec<S::Choice>) {
        self.0.choices(&state.state, out);
    }

    fn apply(&self, state: &mut Kept<S>, choice: S::Choice) {
        self.0.apply(&mut state.state, choice);
        state.key = self.0.key(&state.state);
        state.clock = self.0.clock(&state.state);
    }

    fn check(&self, state: &Kept<S>) -> Result<(), Self::Violation> {
        self.0.check(&state.state)
    }

    fn settled(&self, state: &Kept<S>) -> bool {
        self.0.settled(&state.state)
    }

    fn eventually(&self, state: &Kept<S>) -> bool {
        self.0.eventually(&state.state)
    }

    fn recurring(&self, state: &Kept<S>) -> bool {
        self.0.recurring(&state.state)
    }

    fn fair_choice(&self, state: &Kept<S>, choice: &S::Choice) -> bool {
        self.0.fair_choice(&state.state, choice)
    }
}

/// Explores `spec` if `only` is empty or names it, and says whether every
/// property held.
fn run<S: Spec>(name: &str, spec: S, bounds: Bounds, only: &[String]) -> bool {
    if !only.is_empty() && !only.iter().any(|o| o == name) {
        return true;
    }
    let report = explore(&Explored(spec), bounds);
    println!("{name}: {report}");
    matches!(report.verdict, fictionet_explore::Verdict::Holds)
}

fn main() {
    let mut args = std::env::args().skip(1);
    let states = args
        .next()
        .map_or(100_000, |n| n.parse().expect("a state count"));
    let depth = args.next().map_or(12, |n| n.parse().expect("a depth"));
    let only: Vec<String> = args.collect();
    let bounds = Bounds { states, depth };
    let results = [
        run("tcp_seq", fictionet_fv::tcp_seq::Seq, bounds, &only),
        run("hpack", fictionet_fv::hpack::Hpack, bounds, &only),
        run(
            "ip_reassembly",
            fictionet_fv::ip_reassembly::Reassemble,
            bounds,
            &only,
        ),
        run("mptcp", fictionet_fv::mptcp::Mptcp, bounds, &only),
        run("dns", fictionet_fv::dns::Dns, bounds, &only),
        run(
            "websocket",
            fictionet_fv::websocket::WebSocket,
            bounds,
            &only,
        ),
        run(
            "http1_framing",
            fictionet_fv::http1_framing::Framing,
            bounds,
            &only,
        ),
        run("qpack", fictionet_fv::qpack::Qpack, bounds, &only),
        run("http3", fictionet_fv::http3::Http3Spec, bounds, &only),
        run("ssh", fictionet_fv::ssh::Ssh, bounds, &only),
        run("http2", fictionet_fv::http2::Http2, bounds, &only),
    ];
    if results.iter().any(|held| !held) {
        std::process::exit(1);
    }
}

//! Exploring Fictionet's own code under every choice its environment may
//! make.
//!
//! A [`Model`] says where a piece of the real code starts, what its
//! environment may do next in any state (deliver a datagram, close a
//! socket, let a lab take one more turn), and what must hold. [`explore`]
//! walks every state reachable within its [`Bounds`] and returns a
//! [`Report`]: how many states and transitions it saw, and a [`Verdict`].
//! Two states with the same [key](StateKey::key) are one state, and are
//! explored once. The search keeps a 128-bit fingerprint of each key, as
//! TLC does, so a large real state costs it a few bytes. Where the state
//! has no end, [`explore_to_depth`] bounds the walk by the number of
//! choices from the start instead, and explores each state from its
//! shortest distance so that none within that number is missed. Where
//! the graph would not fit in memory, [`explore_set`] walks every state
//! keeping only the fingerprints and the path it is on: it checks every
//! state, finds deadlocks, and finds a cycle that closes on the path it
//! walks, which catches every cycle with the clock still where the clock
//! follows from the key.
//!
//! Safety is [`Model::check`], run on every arrival before merging. Liveness is checked
//! on the graph once it is built:
//!
//! - a state that is not [settled](Model::settled) and has no choice is a
//!   deadlock;
//! - a cycle along which the [clock](StateKey::clock) never moves is a
//!   cycle with the clock still: a lab in it never reaches its next
//!   deadline;
//! - a cycle among states that are not settled is a livelock;
//! - every execution eventually reaches [`Model::eventually`]. Finite
//!   executions end only where no choice remains. Infinite executions are
//!   assumed to let time advance infinitely often. If the model selects
//!   a group with [`Model::fair_choice`], that group is weakly fair: while
//!   [`Model::fair_pending`] stays true it must run eventually. This does not promise
//!   fairness between different choices in the group. A fair cycle avoiding
//!   the predicate is a counterexample. Reaching the predicate once
//!   discharges this obligation, even if it becomes false later.
//! - [`Model::recurring`] must hold infinitely often on every fair infinite
//!   execution, and at the end of every finite execution.
//!
//! Deadlocks, cycles with the clock still, and unsettled cycles are checked
//! independently of eventuality. In particular, an unfair cycle with the
//! clock still is still a failure, not silently discarded.
//!
//! Every failure comes with the list of choices that leads to it from the
//! start, and for a cycle the choices that go round it. [`replay`] runs such
//! a list again, so a failing path is also an ordinary test. An exploration
//! that reaches its ceiling has no verdict: it is not a pass.
//!
//! The explorer reaches a state by running its path again from the start.
//! A lab is repeatable, so the same path gives the same state, and the
//! explorer checks that it does: a model whose replay reaches another state
//! is reported as [`Verdict::Nondeterministic`]. Exploring by replay is slow
//! next to forking a state, and it needs no change to the code under test.
//!
//! Explorations of the real code live here, and `cargo xtask explore`
//! runs them:
//!
//! - [`arena`]: the real `Arena` from empty through every order of a few
//!   inserts and removes. A removed id must resolve to nothing, every other
//!   id to its own value, and the count and order must match lowest-first
//!   placement.
//! - [`budget_retry`]: two of a budget's real compare-and-swap retries on
//!   one count, in every order of their steps, applying the budget's real
//!   changes. No update may be lost or counted twice, `Ok` must hand back
//!   the value swapped out, `Err` only a value the change refuses, and
//!   takes must stay within the limit. A count whose compare-exchange is a
//!   plain store must lose an update. Each case also runs on a count whose
//!   weak compare-exchange fails spuriously once.
//! - [`budget_wake`]: the budget's real wake protocol (`take_with`,
//!   `release`, `wake_when_freed`) on runner threads, one atomic operation
//!   at a time in every order, a scheduler standing in for the counts and
//!   the waiter list. No charge may be lost or counted twice, the count
//!   stays within the limit, a need past the limit never waits, no
//!   refused runner sleeps for good while its need fits, and no runner is
//!   woken over and over while nothing frees, also with a weak
//!   compare-exchange that fails spuriously. Each rule taken out of the
//!   protocol finds what it guards broken.
//! - [`runners`]: the real datagram and stream runners over a small family
//!   of layers, some of which do nothing when their timer fires and one of
//!   which asks for a timer at the time of its call. The property is that
//!   no cycle keeps the clock still, that the lab never stalls while a
//!   layer has a timer armed, that the datagram runner's idle limit never
//!   ends a run while the layer's timer is due, and that a run ends the
//!   way its layer calls for. A layer that never gives its timer to its
//!   environment is the control: under the datagram runner the explorer
//!   must report its timer's wake lost, and under the stream runner a
//!   deadlock.
//! - [`lab_clock`]: a lab with a task that wakes itself on every poll. A lab
//!   cannot stop a task from spinning, so the explorer must report a cycle
//!   with the clock still. That one is a control, and it fails for good.
//!   Beside it, a task that waits for nothing must be reported as a
//!   deadlock, and a task that sleeps must hold. A layer stack whose layer
//!   reports a change with nothing moved must hold too: the driver stops it.
//! - [`world_core`]: the world core, `World<S, P>`, one proc's step at a
//!   time, each step of each proc a free choice among the core's
//!   primitives within a bound, keyed on the world itself.
//!   The step guarantee, no lost wake, a fired wake delivered once, no
//!   wait naming a retired proc, a proc waiting for room readied once
//!   its bytes fit, and a large wait at a shared node served or ended by
//!   its timer in time must hold on every state, and so must a tree's
//!   cancels reaching every proc under the one ended, children first;
//!   no cycle may keep the clock still. Two cases of a shared node, one
//!   whose only way out is a timer, and the tree must hold too. Ten
//!   controls, a wrong proc, a wrong lab or a skip bound never reached,
//!   must each break the one property they name.
//! - [`world_edge`]: two attachments' frames through devices, lanes, the
//!   core's edge and a world that may refuse. Frames must stay in order,
//!   none may be lost, and what a device and the world hold must stay
//!   bounded. An adapter with one shared queue must break the order, and a
//!   device that pulls into a full lane must break the bound.
//! - [`route`]: the real `Chain`, `Switch` and `Driver` carrying tokens
//!   both ways between scripted parts that take what the explorer lets
//!   them, across a handover. Every token must be in exactly one place and
//!   in order, the handover must happen once, and a run must end with
//!   nothing moving. Beside it, a write completion must pass data that
//!   waits for it. Eight wrong parts, and parts that send the completion
//!   behind their data, must each break the property they name.
//! - [`children`]: the real `Children` over a mux that keeps its children
//!   in the real `Slots`, with scripted child layers. Stale ids, credit
//!   both ways, the reserve for control, bounded places and jobs must hold
//!   on every state, and control, connection, command, completion and
//!   credit progress where each setup calls for it. Ten wrong parts must
//!   each break the property they name.
//! - [`ssh_channel`]: every interleaving of receiving a full channel window,
//!   returning child credit and advertising on the production SSH channel.
//!   The adjustment count and receive credit properties hold; coverage
//!   reaches the bound, and a per-release policy exceeds it.
//! - [`stream`]: the real stream runner over a connection that may refuse,
//!   split, close and reset, under an echo stack, with memory others fill
//!   and free and a region that may be cancelled. Every byte read is taken
//!   once and in order, writes are reported once, the end goes out after
//!   them, the limits give up only after their whole time, every end has
//!   its cause and every run ends. Wrong parts, limits and production
//!   mutations must each find what they name. A stack rearming its timer
//!   forever must fail eventuality even while it repeatedly becomes idle.
//! - [`datagrams`]: the real datagram runner over a socket that queues and
//!   may close, under a stack the shape of the Search time server. Every
//!   datagram is taken in order once, what the stack sends goes out at
//!   once in order and nothing after its close, a closed socket gets
//!   everything the stack has and then ends the run at once, the idle
//!   limit ends a run only after the whole limit with nothing moving,
//!   timers fire and every run ends.
//! - [`websocket_messages`], [`websocket_assembly`] and [`websocket_echo`]:
//!   receive rules on the message decoder, measured assembly allocations,
//!   and the asynchronous echo handlers used by the transport tests.
//! - [`qpack_sync`], [`qpack_table`] and [`qpack_storage`]: encoder and
//!   decoder agreement, feedback ownership, and storage allocation through
//!   the public QPACK API, including deliberately wrong callers.
//! - [`codec`]: bounded owner calls on the production demultiplexer. Its
//!   accounting, scheduling and ownership of excess bytes must hold.
//! - [`observer`]: bounded captures through the production passive TCP
//!   observer. Bytes must come once and in order with holes marked, FIN in
//!   order, incomplete ends reported, and every child closed once capture
//!   ends. Wrong event adapters must each break the property they name.
//! - [`dissector`]: stream framing and placement, HTTP request pairing and
//!   passive HPACK tables, on production drivers and readers. Wrong public
//!   adapters must each break the property they name.
//! - [`dissector_tls`]: independently encrypted records through the
//!   production passive TLS session, with early and refused data and key
//!   updates. Wrong inner protocols must break the property they name.
//! - [`http2_detect`] and [`http2_flow`]: the production HTTP/2 version
//!   detector and frame reader, under every fragmentation of bounded
//!   inputs. Wrong callers must each break the property they name.
//! - [`http2_flow_rules`], [`http2_layer_flow`] and [`http2_session`]:
//!   RFC 9113's flow control and SETTINGS written from the RFC, and the
//!   server connection `Http2`, in both directions with its SETTINGS
//!   deadline, and the directional `Session` judged by them against a peer
//!   that sends any frame of an alphabet. Each rule broken in the
//!   production code must break the rule it names.
//! - [`http2_stream_rules`], [`http2_layer_streams`] and
//!   [`http2_session_streams`]: RFC 9113's stream rules written from the
//!   RFC, and the server connection `Http2` and the directional `Session`
//!   judged by them against a client that sends any frame of an alphabet.
//!   Each rule broken in the production code must break the rule it names.
//! - [`quic_protocol_amplification`], [`quic_layers`], [`quic_flight`],
//!   [`quic_receive`], [`quic_storage`], [`quic_protocol`],
//!   [`quic_protocol_information`], [`quic_http3`] and
//!   [`quic_send_storage`]: production QUIC amplification accounting,
//!   datagram completion and handoff, datagram and stream receive, token
//!   version binding, version selection and transport parameters, the
//!   HTTP/3 critical stream guards and send descriptor lifetimes. Wrong
//!   adapters must each break the property they name, and one that
//!   withholds urgent completion must deadlock.
//! - [`tls_layer`] and [`tls_write`]: TLS handshake, accounting, close,
//!   failure and cancellation through the production layer and opened stream.
//! - [`tls_contract_secure`], [`tls_contract_listener`], [`tls_contract_dns`]
//!   and [`tls_starttls`]: replacement negotiation, listener selection,
//!   encrypted DNS and the actual mail session's STARTTLS handoff.

#[allow(unsafe_code)]
#[path = "../../verification/resources/alloc.rs"]
mod alloc;
pub mod arena;
pub mod budget_retry;
pub mod budget_wake;
pub mod children;
pub mod child_memory;
pub mod attachments;
pub mod codec;
pub mod datagrams;
pub mod dissector;
pub mod dissector_tls;
pub mod http2_detect;
pub mod http2_flow;
pub mod http2_layer_children;
pub mod http2_layer_flow;
pub mod http2_layer_streams;
pub mod http2_refusal;
pub mod http2_session;
pub mod http2_session_streams;
pub mod http2_switch;
pub mod lab;
pub mod lab_clock;
pub mod observer;
pub mod qpack;
pub mod qpack_feedback;
pub mod qpack_storage;
pub mod qpack_sync;
pub mod qpack_table;
pub mod quic_flight;
pub mod quic_http3;
pub mod quic_layers;
pub mod quic_protocol;
pub mod quic_protocol_amplification;
pub mod quic_protocol_information;
pub mod quic_receive;
pub mod quic_send_storage;
pub mod quic_storage;
pub mod route;
pub mod runners;
mod search;
pub mod ssh_channel;
pub mod stream;
pub mod tcp_connection;
pub mod tcp_port_zero_binding;
pub mod tcp_port_zero_socket;
pub mod tls_contract_dns;
pub mod tls_contract_listener;
pub mod tls_contract_secure;
pub mod tls_layer;
pub mod tls_starttls;
pub mod tls_write;
pub mod udp_socket;
pub mod websocket_assembly;
pub mod websocket_echo;
pub mod websocket_messages;
pub mod world;
pub mod world_core;
pub mod world_edge;

/// RFC 9113's rules, in their own crate so that the fv specifications
/// judge by the same ones.
pub use fictionet_http2_rules::{
    flow as http2_flow_rules, goaway as http2_goaway_rules, streams as http2_stream_rules,
};
pub use search::{
    After, Begun, Bounds, Ceiling, CopyApart, FromStates, Pieces, Report, Then, Verdict, audit,
    audit_in_pieces, audit_to_depth, copies_step_alike, explore, explore_in_pieces, explore_set,
    explore_to_depth, prefixes, replay,
};

use std::fmt::Debug;
use std::hash::Hash;

/// What a state means, apart from when it is.
pub trait StateKey {
    /// Equal for two states that behave the same from here on. Every time
    /// in it is taken relative to [`clock`](Self::clock), so two states
    /// that differ only in the clock have one key.
    /// Equal keys must preserve enabled choices, their successor keys and
    /// clock movement, safety, settledness, temporal predicates and fairness.
    /// A history of choices is not a substitute for the stored state.
    type Key: Clone + Eq + Hash + Debug;
    /// The clock the state runs on.
    type Clock: Copy + Ord + Debug;

    /// The state's key.
    fn key(&self) -> Self::Key;

    /// The time now, in this state. Applying a choice must not move it backwards.
    fn clock(&self) -> Self::Clock;
}

/// A piece of the real code, and everything its environment may do to it.
pub trait Model {
    /// The real thing: a running lab, a harness, a stack.
    type State: StateKey;
    /// One thing the environment may do.
    type Choice: Clone + Debug;
    /// Why a state is wrong.
    type Violation: Debug;

    /// The state everything starts from. Each call makes a fresh one, and
    /// the same choices from it reach the same state.
    fn start(&self) -> Self::State;

    /// What the environment may do in `state`, written to `out`, which is
    /// empty.
    fn choices(&self, state: &Self::State, out: &mut Vec<Self::Choice>);

    /// Does `choice` to `state`.
    fn apply(&self, state: &mut Self::State, choice: Self::Choice);

    /// The safety property, checked on every state the explorer reaches.
    fn check(&self, state: &Self::State) -> Result<(), Self::Violation>;

    /// Whether `state` is an acceptable place to stop: waiting for the
    /// environment, or finished.
    fn settled(&self, state: &Self::State) -> bool;

    /// A copy of `state` that goes on as `state` would, if the model can
    /// make one. The explorer goes back to a state it left by its copy;
    /// without one, it runs the choices to it again from the start.
    fn copy(&self, _state: &Self::State) -> Option<Self::State> {
        None
    }

    /// The state that every execution must eventually reach, under the
    /// time fairness described in the crate documentation. This predicate
    /// is independent of being settled: waiting can be acceptable without
    /// completing the run. Once true, the obligation stays discharged on
    /// that execution. The default imposes no eventuality obligation.
    /// Like safety and settledness, its value must agree for equal keys.
    fn eventually(&self, _state: &Self::State) -> bool {
        true
    }

    /// A predicate that must recur on every fair infinite execution and
    /// hold at every terminal state. Unlike eventuality, satisfying it
    /// does not discharge the obligation for the remainder of the run.
    /// Its value must agree for equal keys.
    fn recurring(&self, _state: &Self::State) -> bool {
        true
    }

    /// Selects choices belonging to one weakly fair action group. While
    /// `fair_pending` stays true, a selected choice must eventually run.
    /// Individual choices within the group need not all
    /// run. The default selects no group and imposes only time fairness.
    /// Selection and enabledness must agree for equal keys.
    fn fair_choice(&self, _state: &Self::State, _choice: &Self::Choice) -> bool {
        false
    }

    /// Whether the fair action group owes progress. By default this means
    /// some selected choice is enabled. A model with scheduler microsteps
    /// can keep an environment obligation pending between opportunities
    /// to execute it. This predicate must depend on stored state and agree
    /// for equal keys, and a selected choice must discharge or advance the
    /// obligation it describes.
    fn fair_pending(&self, state: &Self::State) -> bool {
        let mut choices = Vec::new();
        self.choices(state, &mut choices);
        choices.iter().any(|choice| self.fair_choice(state, choice))
    }
}

/// What an exploration is expected to find.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expect {
    /// Every property holds on every state reached, and the exploration
    /// finished within its bounds.
    Holds,
    /// A cycle with the clock still: the verdict of a control that must
    /// fail.
    ClockStill,
    /// A deadlock: the verdict of a control that leaves a task waiting
    /// with nothing due to wake it.
    Deadlock,
    /// A cycle among unsettled states: the verdict of a control that goes
    /// round for ever without getting where it should.
    Livelock,
    /// A terminal state or time advancing cycle reached without ever
    /// satisfying the eventuality predicate.
    Eventually,
    /// A terminal state or fair cycle that misses the recurring predicate.
    Recurrence,
    /// From [`explore_set`]: every state passed the check and none is a
    /// deadlock, and no cycle on its path kept the clock still or stayed
    /// among unsettled states.
    HoldsBySet,
}

impl Expect {
    /// Whether `verdict` is what was expected.
    pub fn met_by<C, V>(self, verdict: &Verdict<C, V>) -> bool {
        match self {
            Expect::Holds => matches!(verdict, Verdict::Holds),
            Expect::ClockStill => matches!(verdict, Verdict::ClockStill { .. }),
            Expect::Deadlock => matches!(verdict, Verdict::Deadlock { .. }),
            Expect::Livelock => matches!(verdict, Verdict::Livelock { .. }),
            Expect::Eventually => matches!(verdict, Verdict::Eventually { .. }),
            Expect::Recurrence => matches!(verdict, Verdict::Recurrence { .. }),
            Expect::HoldsBySet => matches!(verdict, Verdict::HoldsBySet),
        }
    }
}

/// A model whose check names every property a state breaks, explored for
/// one of them only. A state that breaks other properties is explored on,
/// so the search answers whether `property` can be broken at all, as a TLC
/// configuration that lists one invariant does. The model's own check
/// decides; this only reads its answer.
pub struct Watch<'m, M, P> {
    /// The model.
    pub model: &'m M,
    /// The one property the search looks for.
    pub property: P,
}

impl<M, P> Model for Watch<'_, M, P>
where
    M: Model<Violation = Vec<P>>,
    P: Clone + Debug + PartialEq,
{
    type State = M::State;
    type Choice = M::Choice;
    type Violation = P;
    fn start(&self) -> M::State {
        self.model.start()
    }
    fn choices(&self, state: &M::State, out: &mut Vec<M::Choice>) {
        self.model.choices(state, out);
    }
    fn apply(&self, state: &mut M::State, choice: M::Choice) {
        self.model.apply(state, choice);
    }
    fn check(&self, state: &M::State) -> Result<(), P> {
        match self.model.check(state) {
            Err(broken) if broken.contains(&self.property) => Err(self.property.clone()),
            _ => Ok(()),
        }
    }
    fn settled(&self, state: &M::State) -> bool {
        self.model.settled(state)
    }
    fn copy(&self, state: &M::State) -> Option<M::State> {
        self.model.copy(state)
    }
    fn eventually(&self, state: &M::State) -> bool {
        self.model.eventually(state)
    }
    fn recurring(&self, state: &M::State) -> bool {
        self.model.recurring(state)
    }
    fn fair_choice(&self, state: &M::State, choice: &M::Choice) -> bool {
        self.model.fair_choice(state, choice)
    }
    fn fair_pending(&self, state: &M::State) -> bool {
        self.model.fair_pending(state)
    }
}

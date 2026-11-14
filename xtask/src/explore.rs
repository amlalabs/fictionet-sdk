//! `cargo xtask explore [EXPLORATION]...`: the explorations of the real
//! code in `fictionet-explore`, each with the verdict it expects. `cargo
//! xtask explore --help` lists them.
//!
//! | Exploration | Explores | Expects |
//! | --- | --- | --- |
//! | `arena` | the real `Arena` from empty through every order of seven inserts and removes | holds: a removed id resolves to nothing, every other id to its own value, and the count and order match lowest-first placement |
//! | `budget-retry` | two of a budget's real compare-and-swap retries on one plain count, every order of their loads and compare-exchanges, applying the budget's real changes in five cases (two takes that both fit, takes of which one fits, takes of ranges, two needs noted, a need noted beside a release meeting it), each also on a count whose weak compare-exchange fails spuriously once where the explorer chooses; then a count whose compare-exchange is a plain store, in the first two cases | holds: no update lost or counted twice, `Ok` hands back the value swapped out, `Err` only a value the change refuses, takes within the limit, and both threads finish; the plain store breaks the first (controls) |
//! | `budget-wake` | the budget's real wake protocol (`take_with`, `release`, `wake_when_freed`) with runners that charge, sleep when refused, hold, may keep their bytes for good, and release, one atomic operation at a time in every order, in four cases on the graph walk (a taker and a releaser; two runners, one charging twice; a runner past the limit; three runners), each again with a weak compare-exchange that fails spuriously once; then, on the set walk, which keeps only fingerprints and finds a cycle that closes on its path (every cycle here keeps the clock still, as the clock follows from the key), four runners, one past the limit, with and without the failure, three runners charging twice each with and without it, and four runners twice each, as the TLA+ model ran them (the last three do not finish under 6 GB); then three controls, and the places three runners stop with every operation a step against those with the reduction | holds: no charge lost or counted twice, the count within the limit, a need past the limit waits like any other, no runner asleep for good while its need fits, no runner woken over and over while nothing frees; without the last try, and ignoring a wake since the mark, a wake is lost (deadlocks); an asker that wakes itself at once spins (a cycle with the clock still); the reduction keeps every place a run stops |
//! | `runners` | the datagram and stream runners over a family of layers, some of which do nothing for a due timer, and over a layer that never declares its timer; the datagram runner with an idle limit past every timer, the stream runner with none | every one of the family holds: no cycle keeps the clock still, the lab never stalls while a timer is armed, the idle limit never ends a run while the layer's timer is due, and each run ends as its layer calls for, idle only once earned; the last loses its timer's wake under the datagram runner and is a deadlock under the stream runner (controls) |
//! | `lab-clock` | a lab beside a task that wakes itself on every poll, beside one that waits for nothing, beside one that sleeps, and beside a layer stack whose layer reports a change from every advance with nothing moved, run again while its allowance runs out | the first keeps the clock still and the second is a deadlock (both controls), the third holds, and the fourth holds because the driver ends the stack (a control: without that it keeps the clock still) |
//! | `world-core` | the world core one proc's step at a time, each step of each proc the explorer's free choice among the core's primitives (sleep, read, send, close, charge, release, spawn into a node, into its own or under no proc, post, ask, await, end; a step that made progress goes again), in a bound of three procs, two of them on a link, two spawns and five steps in all, under a lab that may move time to the deadline or past it, answer asks, step the world once at a clock reading gone stale, and close an end of the link whose owner waits there; then the free procs and a tree on a core with each of twenty-one rules taken out (`fictionet::world::Mutation`), and with every rule kept; then seven controls beside the free procs: a proc that declares nothing, a proc that goes again for nothing, one that also arms a wake, one that also spawns, two procs that each wait for the other, a lab that moves time with procs ready, and an allocator that sleeps and retries | holds: the step guarantee, no lost wake or post, a fired wake delivered once, no stale wait, a proc waiting for room readied once the core says it fits, and no cycle with the clock still; the controls are a deadlock, three cycles with the clock still, a deadlock, a broken WakeOnce and a broken RoomFits; the core with every rule kept holds, and each core without a rule breaks the property `world_core::CONTROLS` names for it |
//! | `world-edge` | two attachments' frames from their devices through the lanes and the core's edge to a world that echoes them and may refuse, and back | holds: in order, none lost, and bounded; an adapter with one shared queue that skips a refused frame breaks the order, and a device that pulls into a full lane breaks the bound (both controls) |
//! | `stream` | the real stream runner over a connection that may refuse, split, close and reset, under an echo stack that may pause, end early, reset, starve or have a child wait for memory, with a budget others fill and free and a region that may be cancelled, in three setups; then five controls | holds: reads only while the stack took what it read, input kept in order, writes reported once, the end after every write, the idle and write limits only after their whole time, one reset on a break, every end earned, a finish only with input over, a cancelled run ends cancelled, and every run ends; a stack that ends before it writes breaks the end after writes, one that hides its child's wait breaks the idle rule, one whose child has no waiter and no write limit are deadlocks, and one terminal while it reads breaks the finish (controls) |
//! | `datagrams` | the real datagram runner over a socket that queues and may close, under a time-server stack that answers, waits on its timer, closes, and owes more replies than one turn's rounds, with a budget others fill and free, a region that may be cancelled, and an idle limit a millisecond past the stack's timer | holds: every datagram taken in order once unless dropped, every return with its reason, what the stack hands down sent at once in order, nothing after its close, everything sent before a closed socket finishes the run, a closed socket with nothing left finishes the run at once, the idle limit only after its whole time with nothing moving, a cancelled run ends cancelled, every timer fires and a closed socket ends the run |
//! | `route` | the real `Chain<L, Switch<A, B>>` and `Driver` carrying three tokens up and two down between scripted parts that take, refuse or close as the explorer lets them, across `A`'s handover to `B`; then the same with a wrong part in each of eight places; and a write completion from a lower part to the owner past data that waits for it | holds: every token in exactly one place and in order, one handover, every run ending with nothing moving; the eight controls each break the property they name; the completion arrives, and parts that send it behind their data are a deadlock (a control) |
//! | `children` | the real `Children` in a `Driver` over a mux that keeps its children in the real `Slots`, with scripted child layers, in ten setups from the old model's configurations (slot reuse, the limit, a mux past its credit, stalled children, budget refusals, commands within and beyond the window, retained payload, overloaded children, a stuck child beside connection traffic) and one that fills the queue; then ten wrong parts | holds: stale ids, credit both ways, the reserve, bounded places and jobs on every state, and control, connection, command, completion and credit progress where each setup calls for it; the ten controls each break the property they name |
//! | `websocket` | the message decoder, measured assembly allocations and the echo handlers used by the transport tests | the receive, storage and close properties hold; wrong decoders and handlers break their named properties |
//! | `qpack` | the encoder and decoder pair, feedback queues, dynamic table allocation, and caller-owned blocked sections at production limits | agreement, ordered accounting, protected references, capacity bounds, and paid storage hold; wrong caller controls must violate their named ownership or bound property |
//! | `http2-layer` | the frame reader over every byte partition of fourteen frames | holds: frame errors scoped as specified, settings in order, completion independent of fragmentation |
//! | `http2-switch` | `Switch<Detect, Versions>` with `Http1`, its `h2c` switch and the upgraded `Http2`, under a client that sends pieces of the message one or two at a time; the detector alone under every byte partition | holds: each version takes the bytes it should, once, in order, the end last, and every byte reaches it; each production control breaks the property it names |
//! | `http2-streams` | `Http2` and `Session` under a client free to send any frame of the stream-rule alphabet, judged by RFC 9113's stream rules in Rust | holds; each production control breaks the rule it names |
//! | `http2-flow-rules` | `Http2` in both directions and `Session`, with SETTINGS, windows near 2^31 - 1 and the SETTINGS deadline, judged by RFC 9113's flow-control rules in Rust | holds; each production control breaks the rule it names, and a missing deadline is a deadlock owing the timeout |
//! | `http2-composition` | `Http2` under the production `Children` with child layers that read, stall and answer: flow control, lifecycle and refusals | holds; each production control breaks the property it names, liveness controls as deadlocks owing what they name |
//!
//! `tcp-port-zero` checks socket lifecycle, port reservations and host
//! preparation through production APIs. Its production reset guard control must
//! break passive listener restoration.
//! Stream and datagram cases also run standing mutations of the production
//! runners. Each must violate its named safety or temporal property. The
//! stream case with a layer rearming its timer forever must fail eventuality,
//! despite repeatedly reaching idle points as time advances. The datagram
//! and `runners` cases each run a layer that rearms its timer forever and
//! sends each time it fires, so that the idle limit never ends its run,
//! which must fail their recurring target.
//!
//! The test profile runs the checks with the same optimization as tests.
//! `ssh-adjust` explores every order of receiving one full SSH window,
//! returning child credit and advertising on the production channel.
//! It expects the adjustment bound and credit properties to hold, coverage
//! to reach the bound, and the per-release policy to exceed it.
//!
//! The QUIC cases are `quic-amplification`, `quic-completions`, `quic-flight`,
//! `quic-final-size`, `quic-receive`, `quic-tokens`, `quic-versions`,
//! `quic-version-information`, `quic-http3` and `quic-send-storage`.
//! They run production amplification accounting, UDP completion,
//! stream receive, token cache and token authentication code, and the version
//! and HTTP/3 decision guards. Each wrong adapter must break its named property;
//! the adapter withholding urgent completion must deadlock. The QUIC README
//! distinguishes complete model replacements from checks of individual guards.
//!
//! `codec` checks demultiplexer accounting and scheduling. `observer`
//! checks ordered bytes, holes and ends. `dissector` checks stream framing,
//! placement, HTTP pairing and passive HPACK tables. `dissector-tls`
//! checks independently encrypted records through the passive TLS session.
//! Their public adapters include wrong parts with named expected failures.
//!
//! `tls-layer` runs the real TLS layer against a rustls client: handshake,
//! accounting, close, failure and cancellation, and `tls-layer-baselines`
//! its large baselines in two parts. `tls-write` checks write
//! cancellation and flush completion on the opened stream, `tls-contract`
//! deferred secure application construction and listener selection,
//! `tls-starttls` the mail session's STARTTLS handoff, and `tls-dns`
//! encrypted DNS framing and response identity. Wrong public parts must
//! break the properties they name.
//!
//! With no names it runs them all. It prints each report, with its time
//! and the path to anything found, and fails if any exploration found
//! other than what it expects. A failing path is a list of choices that
//! `fictionet_explore::replay` runs again.

use std::path::Path;
use std::process::Command;

use crate::Result;

pub fn run(args: &[String]) -> Result {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let status = Command::new(cargo)
        .current_dir(root)
        // The test profile keeps assertions and overflow checks while
        // avoiding unoptimized graph traversal on the larger captures.
        .args([
            "run",
            "--quiet",
            "--profile",
            "test",
            "--package",
            "fictionet-explore",
            "--",
        ])
        .args(args)
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err("an exploration did not find what it should".into())
    }
}

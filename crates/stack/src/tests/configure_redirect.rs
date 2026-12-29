//! Whether `Stack::configure` keeps the IPv4 Redirect the host held, run
//! against two texts of `NativeStackConfigureStages.returned_redirect_iff`
//! (`crates/stack/verification/proofs/StackProofs/Top/Glue/PollNativeConfigureRedirect.lean`).
//!
//! The Redirect is held after the call (source, destination, TOS and gateway
//! as before) exactly when, with `firstHop` the first hop the Redirect was
//! taken out with:
//! - OLD: the four checks pass on the host right after `Ip::configured`, and
//!   that host's next hop for the path is `firstHop`;
//! - NEW: `firstHop` is the router the Redirect was taken for, the four checks pass on that host with the
//!   new IPv4 gateway written, its next hop for the path is that same hop,
//!   and the path is not direct (`Host::is_direct4` false).
//!
//! The four checks: the host sends from the source, the gateway is on one of
//! its networks, the gateway is no broadcast address, the host does not send
//! from the gateway.
//!
//! The hosts are inside `configure`, so the test keeps the steps that led to
//! each call and replays them on a second stack built the same way. On the
//! second stack it runs the steps `configure` runs on IP before
//! `Ip::set_gateway4` (`Host::take_redirect4`, `Host::add4`,
//! `install_routes`, `Ip::configured`), then writes the gateway as
//! `set_gateway4` does. `Host::next_hop4_for_at`, `Host::is_direct4` and
//! `Host::holds4` are IP's own. IP keeps the four checks to itself
//! (`sends_from4`, `v4::on_arrival_net`, `v4::broadcast_hop4`); here they
//! are written from IP's text over IP's own `lookup4`, `is_unicast4`,
//! `mask4` and `holds4`. The second stack then runs IP's own
//! `Host::keep_redirect4` on the host with the gateway written, and the test
//! counts where that and the NEW checks disagree, so the checks written
//! here are tried against IP's on every call.

extern crate std;

use std::boxed::Box;
use std::println;
use std::vec::Vec;

use fictionet_layer_ip::{Cidr4, Host, Memory, NO_CIDR4, NO_CIDR6, is_unicast4, lookup4, mask4};
use fictionet_layer_link::Medium as LinkMedium;

use crate::tests::configure_config::{
    Call, Draw, FAR, Making, Step, draw_call, draw_making, host_view, make, neighbour, redirect,
    replayed, take,
};
use crate::{HostStack, IFACE_MAX_ADDR_COUNT, Routing};

/// 169.254.1.1/16: a source from which every path is direct
/// (`Host::is_direct4`), whatever its first hop.
const LINK_LOCAL: Cidr4 = Cidr4 {
    address: 0xa9fe_0101,
    prefix: 16,
};
const LINK_LOCAL_GATEWAY: u32 = 0xa9fe_00fe;

/// A call with the host's addresses (or `addresses`), static routes and
/// IPv4 gateway as they are, and one change drawn: none, the held
/// Redirect's gateway made an address of the host, every prefix one bit
/// longer, or a network around the Redirect's destination added.
fn near_call(d: &mut Draw, stack: &HostStack) -> Call {
    let h = &stack.ip.host;
    let mut held: Vec<Cidr4> = h.v4.as_ref()[..h.v4_len].to_vec();
    match d.below(4) {
        0 => {}
        1 => held.push(Cidr4 {
            address: h.redirect4_gw,
            prefix: 32,
        }),
        2 => {
            for c in &mut held {
                if c.prefix < 30 {
                    c.prefix += 1;
                }
            }
        }
        _ => held.push(Cidr4 {
            address: (h.redirect4_dst & mask4(16)) | 1,
            prefix: 16,
        }),
    }
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    let n = held.len().min(IFACE_MAX_ADDR_COUNT);
    addrs4[..n].copy_from_slice(&held[..n]);
    let mut routing = Routing::NONE;
    routing.gateway4 = h.config.gateway4;
    let routes = h.routes4_len.min(routing.routes4.len());
    routing.routes4[..routes].copy_from_slice(&h.routes4.as_ref()[..routes]);
    routing.routes4_len = routes;
    Call {
        addrs4,
        addrs4_len: n,
        addrs6: [NO_CIDR6; IFACE_MAX_ADDR_COUNT],
        addrs6_len: 0,
        routing,
    }
}

/// A call that gives the host only `LINK_LOCAL`, its gateway on that network.
fn link_local_call() -> Call {
    let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    addrs4[0] = LINK_LOCAL;
    let mut routing = Routing::NONE;
    routing.gateway4 = LINK_LOCAL_GATEWAY;
    Call {
        addrs4,
        addrs4_len: 1,
        addrs6: [NO_CIDR6; IFACE_MAX_ADDR_COUNT],
        addrs6_len: 0,
        routing,
    }
}

/// Destinations of Redirects: far away, and on networks a later call may
/// make the host's own.
const DESTINATIONS: [u32; 8] = [
    FAR[0],
    FAR[1],
    FAR[2],
    FAR[3],
    0x0a09_0007, // 10.9.0.7
    0xac10_3301, // 172.16.51.1
    0xc0a8_0909, // 192.168.9.9
    0x0a00_0109, // 10.0.1.9
];

/// IP's `v4::broadcast_hop4`.
fn broadcast_hop4<M: Memory>(h: &Host<M>, address: u32) -> bool {
    address == 0xa9fe_ffff || broadcast4(h, address)
}

/// IP's `v4::broadcast4`.
fn broadcast4<M: Memory>(h: &Host<M>, address: u32) -> bool {
    address == u32::MAX
        || h.v4.as_ref()[..h.v4_len]
            .iter()
            .any(|c| c.prefix < 31 && (c.address & mask4(c.prefix)) | !mask4(c.prefix) == address)
}

/// IP's `v4::on_arrival_net`.
fn on_arrival_net<M: Memory>(h: &Host<M>, gateway: u32) -> bool {
    h.v4.as_ref()[..h.v4_len]
        .iter()
        .any(|c| c.address & mask4(c.prefix) == gateway & mask4(c.prefix))
}

/// IP's `Host::any_ip_ours4`.
fn any_ip_ours4<M: Memory>(h: &Host<M>, address: u32) -> bool {
    h.config.any_ip
        && is_unicast4(address)
        && lookup4(
            h.routes4.as_ref(),
            h.routes4_len,
            h.default4,
            address,
            h.now,
        )
        .is_some_and(|g| h.holds4(g))
}

/// IP's `Host::sends_from4`.
fn sends_from4<M: Memory>(h: &Host<M>, address: u32) -> bool {
    h.holds4(address) || (any_ip_ours4(h, address) && !broadcast4(h, address))
}

/// The Redirect the host held: source, destination, TOS, gateway.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Held {
    source: u32,
    destination: u32,
    tos: u8,
    gateway: u32,
}

fn held<M: Memory>(h: &Host<M>) -> Option<Held> {
    h.redirect4_set.then_some(Held {
        source: h.redirect4_src,
        destination: h.redirect4_dst,
        tos: h.redirect4_tos,
        gateway: h.redirect4_gw,
    })
}

const CHECKS: [&str; 4] = [
    "sends from source",
    "gateway on a network",
    "gateway no broadcast",
    "not sending from gateway",
];

/// The four checks on `h`, each passing or not.
fn checks<M: Memory>(h: &Host<M>, r: Held) -> [bool; 4] {
    [
        sends_from4(h, r.source),
        on_arrival_net(h, r.gateway),
        !broadcast_hop4(h, r.gateway),
        !sends_from4(h, r.gateway),
    ]
}

const ONLY: [&str; 7] = [
    "first hop not the router",
    "next hop not the first hop",
    "path direct",
    CHECKS[0],
    CHECKS[1],
    CHECKS[2],
    CHECKS[3],
];

#[derive(Default)]
struct Counts {
    calls: u64,
    refused: u64,
    without_redirect: u64,
    without_redirect_held_after: u64,
    with_redirect: u64,
    held_after: u64,
    router_none: u64,
    hop_none: u64,
    hop_equal: u64,
    hop_different: u64,
    direct: u64,
    not_direct: u64,
    check_fails: [u64; 4],
    /// Calls where only this conjunct of NEW fails: the first hop not the router, the
    /// next hop not the first hop, the path direct, each of the four checks.
    only_fails: [u64; 7],
    old_true: u64,
    new_true: u64,
    old_differs: u64,
    new_differs: u64,
    old_differs_router_none: u64,
    old_differs_direct: u64,
    old_differs_gateway: u64,
    ip_keep_differs_new: u64,
    ip_keep_differs_run: u64,
    replay_mismatch: u64,
    any_ip_on: u64,
    ethernet: u64,
}

/// A step drawn on `stack`, or none when the step drawn is a Redirect the
/// host has no path for. `now` is the clock the steps have moved to.
fn draw_step(draw: &mut Draw, stack: &HostStack, now: &mut u64) -> Option<Step> {
    let step = match draw.below(10) {
        0 => {
            *now += draw.pick(&[1u64, 100, 1000, 10_000]);
            Step::Clock(*now)
        }
        1 => Step::AnyIp(draw.bit()),
        2..=4 => {
            // A Redirect from the first hop of a path the host has.
            let host = &stack.ip.host;
            if host.v4_len == 0 {
                return None;
            }
            let me = host.v4.as_ref()[draw.below(host.v4_len)];
            let dst = draw.pick(&DESTINATIONS);
            let tos = draw.pick(&[0u8, 0x10]);
            let router = host.next_hop4_for_at(me.address, dst, tos, stack.last_now)?;
            // Sometimes the directed broadcast of the next longer
            // prefix: not a broadcast address now, one when the
            // prefix grows by a bit.
            let named = if me.prefix < 30 && draw.below(3) == 0 {
                let half = mask4(me.prefix + 1);
                (me.address & half) | !half
            } else {
                neighbour(draw, me)
            };
            Step::Arrive(redirect(router, me.address, me.address, dst, tos, named))
        }
        5 if draw.below(4) == 0 => Step::Configure(Box::new(link_local_call())),
        5..=7 if stack.ip.host.redirect4_set => Step::Configure(Box::new(near_call(draw, stack))),
        _ => {
            let host = &stack.ip.host;
            let addresses = host.v4.as_ref()[..host.v4_len].to_vec();
            Step::Configure(Box::new(draw_call(draw, &addresses)))
        }
    };
    Some(step)
}

/// What the replayed host says about the Redirect held before the call.
struct Verdict {
    /// The first hop `take_redirect4` takes the Redirect out with.
    first_hop: Option<u32>,
    /// The router the Redirect was taken for.
    router: u32,
    old_checks: [bool; 4],
    old_hop: Option<u32>,
    new_checks: [bool; 4],
    new_hop: Option<u32>,
    /// `Host::is_direct4` on the host with the new gateway written.
    direct: bool,
    /// IP's own `keep_redirect4` keeps the Redirect.
    ip_kept: bool,
}

/// Runs `configure`'s IP steps before the gateway for `call` on `twin`,
/// which holds `redirect_held`, and reads OLD, NEW and IP's own decision.
fn judge(twin: &mut HostStack, call: &Call, redirect_held: Held) -> Verdict {
    let at = twin.last_now;
    let host = &mut twin.ip.host;
    host.set_now(at);
    // The first hop `take_redirect4` takes the Redirect out with.
    let router = host.redirect4_router;
    host.redirect4_set = false;
    let first_hop = host.next_hop4_for_at(
        redirect_held.source,
        redirect_held.destination,
        redirect_held.tos,
        at,
    );
    host.redirect4_set = true;
    let taken = host.take_redirect4(at);
    host.v4_len = 0;
    let len4 = crate::address_count(call.addrs4_len);
    for cidr in &call.addrs4[..len4] {
        let _ = host.add4(*cidr);
    }
    crate::install_routes(host, at, &call.routing);
    twin.ip.configured();

    // OLD: on the host right after `Ip::configured`.
    let host = &twin.ip.host;
    let old_checks = checks(host, redirect_held);
    let old_hop = host.next_hop4_for_at(
        redirect_held.source,
        redirect_held.destination,
        redirect_held.tos,
        at,
    );

    // NEW: on that host with the new gateway written.
    let host = &mut twin.ip.host;
    host.config.gateway4 = call.routing.gateway4;
    host.last4 = (0, None);
    host.last4_until = u64::MAX;
    let new_checks = checks(host, redirect_held);
    let new_hop = host.next_hop4_for_at(
        redirect_held.source,
        redirect_held.destination,
        redirect_held.tos,
        at,
    );
    let direct = host.is_direct4(redirect_held.source, redirect_held.destination);

    // IP's own decision on the same host.
    host.keep_redirect4(at, taken);
    let ip_kept = held(host) == Some(redirect_held);
    Verdict {
        first_hop,
        router,
        old_checks,
        old_hop,
        new_checks,
        new_hop,
        direct,
        ip_kept,
    }
}

impl Verdict {
    /// OLD: the four checks pass on the host right after `Ip::configured`,
    /// and its next hop for the path is the first hop.
    fn old_holds(&self) -> bool {
        self.old_checks.iter().all(|pass| *pass) && self.old_hop == self.first_hop
    }

    /// NEW: the first hop is the Redirect's router, the four checks pass on the host with
    /// the new gateway written, its next hop is that same hop, and the path
    /// is not direct.
    fn new_holds(&self) -> bool {
        self.first_hop == Some(self.router)
            && self.new_checks.iter().all(|pass| *pass)
            && self.new_hop == self.first_hop
            && !self.direct
    }
}

/// Counts the arms `verdict` took and where it differs from the run, which
/// kept the Redirect or not (`kept`).
fn tally(counts: &mut Counts, verdict: &Verdict, kept: bool) {
    match (verdict.first_hop, verdict.new_hop) {
        (None, _) => counts.router_none += 1,
        (Some(_), None) => counts.hop_none += 1,
        (Some(first), Some(next)) if first == next => counts.hop_equal += 1,
        (Some(_), Some(_)) => counts.hop_different += 1,
    }
    if verdict.direct {
        counts.direct += 1;
    } else {
        counts.not_direct += 1;
    }
    for (check, pass) in verdict.new_checks.iter().enumerate() {
        if !pass {
            counts.check_fails[check] += 1;
        }
    }
    let conjuncts = [
        verdict.first_hop == Some(verdict.router),
        verdict.new_hop == verdict.first_hop,
        !verdict.direct,
        verdict.new_checks[0],
        verdict.new_checks[1],
        verdict.new_checks[2],
        verdict.new_checks[3],
    ];
    let failing = conjuncts.iter().filter(|holds| !**holds).count();
    if failing == 1 {
        let only = conjuncts.iter().position(|holds| !*holds).unwrap_or(0);
        counts.only_fails[only] += 1;
    }
    if verdict.old_holds() {
        counts.old_true += 1;
    }
    if verdict.new_holds() {
        counts.new_true += 1;
    }
    if verdict.old_holds() != kept {
        counts.old_differs += 1;
        if verdict.first_hop.is_none() {
            counts.old_differs_router_none += 1;
        }
        if verdict.direct {
            counts.old_differs_direct += 1;
        }
        if verdict.old_checks != verdict.new_checks || verdict.old_hop != verdict.new_hop {
            counts.old_differs_gateway += 1;
        }
    }
    if verdict.new_holds() != kept {
        counts.new_differs += 1;
    }
    if verdict.ip_kept != verdict.new_holds() {
        counts.ip_keep_differs_new += 1;
    }
    if verdict.ip_kept != kept {
        counts.ip_keep_differs_run += 1;
    }
}

/// Runs `call` on `stack` and on a replay of `steps`, and counts.
fn check_call(
    counts: &mut Counts,
    stack: &mut HostStack,
    making: Making,
    steps: &[Step],
    call: &Call,
) {
    // The replayed stack: the same making, the same steps.
    let mut twin = replayed(making, steps);
    if host_view(&twin) != host_view(stack) {
        counts.replay_mismatch += 1;
    }
    let before = held(&stack.ip.host);
    let any_ip = stack.ip.host.config.any_ip;
    let accepted = stack.configure(
        &call.addrs4,
        call.addrs4_len,
        &call.addrs6,
        call.addrs6_len,
        &call.routing,
    );
    counts.calls += 1;
    if !accepted {
        counts.refused += 1;
        return;
    }
    let after = held(&stack.ip.host);
    let Some(redirect_held) = before else {
        counts.without_redirect += 1;
        if after.is_some() {
            counts.without_redirect_held_after += 1;
        }
        return;
    };
    counts.with_redirect += 1;
    if any_ip {
        counts.any_ip_on += 1;
    }
    if matches!(making.medium, LinkMedium::Ethernet) {
        counts.ethernet += 1;
    }
    let kept = after == Some(redirect_held);
    if kept {
        counts.held_after += 1;
    }
    let verdict = judge(&mut twin, call, redirect_held);
    tally(counts, &verdict, kept);
}

/// Prints the counts.
fn report(counts: &Counts, seeds: u64) {
    let accepted = counts.calls - counts.refused;
    println!(
        "seeds {seeds}, configure calls {} (refused {}, accepted {accepted})",
        counts.calls, counts.refused
    );
    println!(
        "accepted without a Redirect held: {} (held after: {})",
        counts.without_redirect, counts.without_redirect_held_after
    );
    println!(
        "accepted with a Redirect held: {} (held after: {}; any_ip on {}, Ethernet {})",
        counts.with_redirect, counts.held_after, counts.any_ip_on, counts.ethernet
    );
    println!(
        "arms: first hop none {}, next hop none {}, next hop some equal {}, some different {}",
        counts.router_none, counts.hop_none, counts.hop_equal, counts.hop_different
    );
    println!(
        "arms: is_direct4 true {}, false {}",
        counts.direct, counts.not_direct
    );
    for (check, name) in CHECKS.iter().enumerate() {
        println!("arms: check fails ({name}): {}", counts.check_fails[check]);
    }
    for (conjunct, name) in ONLY.iter().enumerate() {
        println!(
            "only this conjunct of NEW fails ({name}): {}",
            counts.only_fails[conjunct]
        );
    }
    println!(
        "OLD true {}, differs from the run {} (first hop none {}, direct {}, checks or hop changed by the gateway {})",
        counts.old_true,
        counts.old_differs,
        counts.old_differs_router_none,
        counts.old_differs_direct,
        counts.old_differs_gateway
    );
    println!(
        "NEW true {}, differs from the run {}",
        counts.new_true, counts.new_differs
    );
    println!(
        "IP's keep_redirect4 on the replayed host: differs from NEW {}, from the run {}",
        counts.ip_keep_differs_new, counts.ip_keep_differs_run
    );
    println!(
        "replayed stack differs from the run before a call: {}",
        counts.replay_mismatch
    );
}

/// Over many seeds, at every accepted `Stack::configure` call: whether the
/// Redirect held before is held after, against OLD and NEW. Prints the
/// counts per arm and the differ counts. Fails if NEW differs from the run,
/// or if IP's own `keep_redirect4` on the replayed host differs from NEW or
/// from the run.
#[test]
fn configure_redirect_held_as_text_says() {
    let seeds: u64 = 6_000;
    let mut counts = Counts::default();
    for seed in 0..seeds {
        let mut draw = Draw(seed);
        let making = draw_making(&mut draw);
        let mut stack = make(making);
        let mut steps: Vec<Step> = Vec::new();
        let mut now = 0u64;
        let length = 4 + draw.below(24);
        for _ in 0..length {
            let Some(step) = draw_step(&mut draw, &stack, &mut now) else {
                continue;
            };
            if let Step::Configure(call) = &step {
                check_call(&mut counts, &mut stack, making, &steps, call);
            } else {
                take(&mut stack, &step);
            }
            steps.push(step);
        }
    }
    report(&counts, seeds);
    assert_eq!(
        counts.replay_mismatch, 0,
        "the replayed stack is not the run's"
    );
    assert_eq!(
        counts.without_redirect_held_after, 0,
        "a Redirect held from nowhere"
    );
    assert_eq!(
        counts.ip_keep_differs_run, 0,
        "the replayed keep is not the run's"
    );
    assert_eq!(
        counts.ip_keep_differs_new, 0,
        "the checks written here are not IP's"
    );
    assert_eq!(counts.new_differs, 0, "NEW differs from the run");
}

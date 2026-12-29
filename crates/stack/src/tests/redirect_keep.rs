//! Whether `Stack::configure` keeps a Redirect the host followed, run
//! against the stack's text `IpCommit.stands`
//! (`crates/stack/verification/proofs/StackProofs/Top/Glue/PollEntryIpCommit.lean`),
//! on hosts with static routes, `any_ip` on and off.
//!
//! Each seed builds a stack, configures it, has it follow a Redirect that
//! arrives from the path's first hop, then configures it again with a new
//! gateway, new static routes and maybe new addresses. The test compares
//! whether the host still holds the Redirect after that with what the text
//! says, and prints the counts.

extern crate std;

use core::fmt::Write;
use std::collections::BTreeMap;
use std::{format, println, string::String, vec, vec::Vec};

use fictionet_core::layer::Takes;
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{Cidr4, NO_CIDR4, NO_CIDR6, NO_ROUTE4, Route4};
use fictionet_layer_link::Medium as LinkMedium;

use crate::{HostStack, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Routing};

const ME: u32 = 0x0a00_0001; // 10.0.0.1
const SECOND: u32 = 0x0a00_0201; // 10.0.2.1
const G1: u32 = 0x0a00_00fe; // 10.0.0.254
const G3: u32 = 0x0a00_00fa; // 10.0.0.250
const TAKEN: u32 = 0x0a09_0007; // 10.9.0.7, taken in through a local route
const FAR: u32 = 0xc633_6405; // 198.51.100.5
const OTHER: u32 = 0xcb00_7109; // 203.0.113.9
const NEAR: u32 = 0x0a00_0109; // 10.0.1.9, off the link of 10.0.0.1/24 only

/// The Redirect gateways drawn: neighbours under /24; 10.0.0.127 is also the
/// directed broadcast of 10.0.0.0/25.
const REDIRECT_GATEWAYS: [u32; 3] = [0x0a00_00fd, 0x0a00_007f, G3];

/// A small seeded generator (splitmix64), local to each run.
struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len())]
    }
    fn bit(&mut self) -> bool {
        self.next() & 1 == 1
    }
}

fn cidr(address: u32, prefix: u8) -> Cidr4 {
    Cidr4 { address, prefix }
}

fn route(prefix: u32, prefix_len: u8, gateway: u32, expires_at: u64) -> Route4 {
    Route4 {
        prefix,
        prefix_len,
        gateway,
        expires_at,
    }
}

fn internet(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in bytes.chunks(2) {
        let word = u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        sum += word;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn v4(protocol: u8, source: u32, destination: u32, tos: u8, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + payload.len()];
    p[0] = 0x45;
    p[1] = tos;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(payload);
    p
}

/// An ICMP Redirect (host, code 1) from `by` to `to_host` about a datagram
/// from `from` to `to` with TOS `tos`, naming `named`.
fn redirect(by: u32, to_host: u32, from: u32, to: u32, tos: u8, named: u32) -> Vec<u8> {
    let mut m = vec![5, 1, 0, 0];
    m.extend(named.to_be_bytes());
    m.extend(v4(17, from, to, tos, &[0; 8]));
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(1, by, to_host, 0, &m)
}

fn configure(stack: &mut HostStack, addrs: &[Cidr4], gateway4: u32, routes: &[Route4]) -> bool {
    let mut a4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
    a4[..addrs.len()].copy_from_slice(addrs);
    let mut routing = Routing::NONE;
    routing.gateway4 = gateway4;
    routing.routes4 = [NO_ROUTE4; IFACE_MAX_ROUTE_COUNT];
    routing.routes4[..routes.len()].copy_from_slice(routes);
    routing.routes4_len = routes.len();
    stack.configure(
        &a4,
        addrs.len(),
        &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
        0,
        &routing,
    )
}

// ---- a transcription of the stack's text, for this test only ----
//
// Each function below follows the Lean definition of the same name in
// `PollEntryIpCommit.lean`, `PollNativeIpAdmissionView.lean`,
// `PollNativeIpAdmissionRoute4.lean`, the IP layer's `TakenSource4.lean`,
// `BroadcastHop4.lean`, `StaticRouteSelection.lean`, `IsDirect4Loop.lean`
// (`hostOf`, `maskOf`, `directed`) and `rfc/ip`'s `direct4`.

/// The IPv4 parts of `IpAdmissionView` / `IpRouting4` the text reads, with
/// `base.any_ip`.
#[derive(Clone, Debug)]
struct Reading {
    any_ip: bool,
    gateway4: u32,
    addrs4: Vec<Cidr4>,
    routes4: Vec<Route4>,
}

/// `maskOf` (`ipMask4`).
fn mask_of(k: u8) -> u32 {
    if k == 0 {
        0
    } else if k >= 32 {
        u32::MAX
    } else {
        u32::MAX << (32 - k)
    }
}

/// `directed` (`ipDirected`).
fn directed(e: Cidr4) -> u32 {
    (e.address & mask_of(e.prefix)) | !mask_of(e.prefix)
}

/// `IpAdmissionView.holds4`.
fn holds4(addrs: &[Cidr4], a: u32) -> bool {
    addrs.iter().any(|c| c.address == a)
}

/// `unicastSource4`.
fn unicast_source4(a: u32) -> bool {
    a >> 24 != 0 && a >> 24 != 127 && a >> 28 < 14
}

/// `selectRoute4` (`route4MatchesAt`, `selectRoute4Step`).
fn select_route4(rs: &[Route4], dst: u32, now: u64) -> Option<u32> {
    let mut acc: Option<(u8, u32)> = None;
    for r in rs {
        let matches = now < r.expires_at
            && r.prefix_len <= 32
            && r.gateway != 0
            && (r.prefix & mask_of(r.prefix_len)) == (dst & mask_of(r.prefix_len));
        if matches {
            acc = match acc {
                None => Some((r.prefix_len, r.gateway)),
                Some((best, gw)) => {
                    if best < r.prefix_len {
                        Some((r.prefix_len, r.gateway))
                    } else {
                        Some((best, gw))
                    }
                }
            };
        }
    }
    acc.map(|p| p.1)
}

/// `IpAdmissionView.takes4`, at the stored clock.
fn takes4(r: &Reading, stored: u64, a: u32) -> bool {
    r.any_ip
        && unicast_source4(a)
        && select_route4(&r.routes4, a, stored).is_some_and(|g| holds4(&r.addrs4, g))
}

/// `bcastHop4`.
fn bcast_hop4(e4: &[Cidr4], g: u32) -> bool {
    g == u32::MAX || e4.iter().any(|e| e.prefix < 31 && directed(*e) == g)
}

/// `IpAdmissionView.sends4`.
fn sends4(r: &Reading, stored: u64, s: u32) -> bool {
    holds4(&r.addrs4, s) || (takes4(r, stored, s) && !bcast_hop4(&r.addrs4, s))
}

/// `onNetwork4` (also `onNet4`).
fn on_network4(e4: &[Cidr4], a: u32) -> bool {
    e4.iter()
        .any(|c| (c.address & mask_of(c.prefix)) == (a & mask_of(c.prefix)))
}

/// `takenDirect4`.
fn taken_direct4(e4: &[Cidr4], s: u32, d: u32) -> bool {
    !holds4(e4, s) && (s == d || on_network4(e4, d))
}

/// `direct4 (hostOf c e4 [] [] []) (natBytes 4 s) (natBytes 4 d)`:
/// `linkLocal4`, `limited4`, `multicast4`, `connected4` (`local4`,
/// `sameNet4` with `mask4` the first entry holding `s`, `broadcastTo4`).
fn direct4(e4: &[Cidr4], s: u32, d: u32) -> bool {
    let link_local = |a: u32| a >> 16 == 0xa9fe;
    let mask = e4
        .iter()
        .find(|e| e.address == s)
        .map_or(u32::MAX, |e| mask_of(e.prefix));
    let same_net = (d & mask) == (s & mask);
    let broadcast_to =
        d == u32::MAX || d == 0 || e4.iter().any(|e| e.prefix < 31 && d == directed(*e));
    let connected = (holds4(e4, s) && same_net) || broadcast_to;
    link_local(s) || link_local(d) || d == u32::MAX || d >> 28 == 14 || connected
}

/// `gatewayHop4`.
fn gateway_hop4(e4: &[Cidr4], g: u32) -> Option<u32> {
    if bcast_hop4(e4, g) { None } else { Some(g) }
}

/// `IpRouting4.hop` (`IpAdmissionView.nextHop4` with no Redirect,
/// `hop4WithStatic`, `staticOrDefault4`).
fn hop(r: &Reading, now: u64, stored: u64, s: u32, d: u32) -> Option<u32> {
    if takes4(r, stored, s) && taken_direct4(&r.addrs4, s, d) {
        return Some(d);
    }
    if direct4(&r.addrs4, s, d) {
        return Some(d);
    }
    match select_route4(&r.routes4, d, now) {
        None => {
            if r.gateway4 == 0 {
                None
            } else {
                gateway_hop4(&r.addrs4, r.gateway4)
            }
        }
        Some(g) => gateway_hop4(&r.addrs4, g),
    }
}

/// `IpCommit.direct`.
fn commit_direct(after: &Reading, stored: u64, s: u32, d: u32) -> bool {
    (takes4(after, stored, s) && taken_direct4(&after.addrs4, s, d)) || direct4(&after.addrs4, s, d)
}

/// The conjuncts of `IpCommit.stands` (NEW), in the text's order. OLD is
/// NEW without conjunct 4, with one first hop before and after in place of
/// conjuncts 5 and 6. `router` is the first hop the Redirect was taken for.
fn stands_conjuncts(
    before: &Reading,
    after: &Reading,
    now: u64,
    stored: u64,
    (src, dst, _tos, gw): (u32, u32, u8, u32),
    router: u32,
) -> [bool; 7] {
    [
        sends4(after, stored, src),
        on_network4(&after.addrs4, gw),
        !bcast_hop4(&after.addrs4, gw),
        !sends4(after, stored, gw),
        !commit_direct(after, stored, src, dst),
        hop(before, now, stored, src, dst) == Some(router),
        hop(after, now, stored, src, dst) == Some(router),
    ]
}

const CONJUNCTS: [&str; 7] = [
    "sends4 src",
    "onNetwork4 gw",
    "!bcastHop4 gw",
    "!sends4 gw",
    "!direct src dst (new)",
    "before hop = router (new)",
    "after hop = router",
];

fn reading(stack: &HostStack) -> Reading {
    let h = &stack.ip.host;
    Reading {
        any_ip: h.config.any_ip,
        gateway4: h.config.gateway4,
        addrs4: h.v4.as_ref()[..h.v4_len].to_vec(),
        routes4: h.routes4.as_ref()[..h.routes4_len].to_vec(),
    }
}

#[derive(Default, Clone)]
struct Counts {
    total: u64,
    agree: u64,
    disagree: u64,
    native_kept: u64,
    first_false: [u64; 7],
    stands: u64,
    old_agree: u64,
    old_disagree: u64,
}

impl Counts {
    fn add(&mut self, c: &Self) {
        self.total += c.total;
        self.agree += c.agree;
        self.disagree += c.disagree;
        self.native_kept += c.native_kept;
        for i in 0..7 {
            self.first_false[i] += c.first_false[i];
        }
        self.stands += c.stands;
        self.old_agree += c.old_agree;
        self.old_disagree += c.old_disagree;
    }
    fn line(&self) -> String {
        let mut s = format!(
            "total {} agree {} disagree {} native-kept {} | first false:",
            self.total, self.agree, self.disagree, self.native_kept
        );
        for (i, count) in self.first_false.iter().enumerate() {
            write!(s, " [{i}] {count}").expect("a String takes any text");
        }
        write!(
            s,
            " | stands {} | OLD agree {} disagree {}",
            self.stands, self.old_agree, self.old_disagree
        )
        .expect("a String takes any text");
        s
    }
}

struct Case {
    seed: u64,
    any_ip: bool,
    kind: &'static str,
    redirect: (u32, u32, u8, u32),
    before: Reading,
    after: Reading,
    now: u64,
    stored: u64,
    conjuncts: [bool; 7],
    /// The path has one first hop before and after the change.
    same_hop: bool,
    native: bool,
    arms: (bool, bool),
}

fn addr(a: u32) -> String {
    let b = a.to_be_bytes();
    format!("{}.{}.{}.{}", b[0], b[1], b[2], b[3])
}

fn describe_reading(r: &Reading) -> String {
    let addrs: Vec<String> = r
        .addrs4
        .iter()
        .map(|c| format!("{}/{}", addr(c.address), c.prefix))
        .collect();
    let routes: Vec<String> = r
        .routes4
        .iter()
        .map(|x| {
            format!(
                "{}/{} via {} until {}",
                addr(x.prefix),
                x.prefix_len,
                addr(x.gateway),
                x.expires_at
            )
        })
        .collect();
    format!(
        "gw {} addrs {:?} routes {:?}",
        addr(r.gateway4),
        addrs,
        routes
    )
}

impl Case {
    fn describe(&self) -> String {
        let (s, d, t, g) = self.redirect;
        format!(
            "seed {} any_ip {} routes {} | redirect src {} dst {} tos {} gw {} | now {} stored {} | before: {} | after: {} | conjuncts {:?} | native kept {}",
            self.seed,
            self.any_ip,
            self.kind,
            addr(s),
            addr(d),
            t,
            addr(g),
            self.now,
            self.stored,
            describe_reading(&self.before),
            describe_reading(&self.after),
            self.conjuncts,
            self.native
        )
    }
}

enum Outcome {
    NotLearned,
    Refused,
    Ran(Case),
}

/// The path a Redirect is learned for and the configuration it is learned
/// under.
struct Path {
    before_addrs: Vec<Cidr4>,
    src: u32,
    dst: u32,
    tos: u8,
    redirect_gw: u32,
    before_gw: u32,
}

/// Draws the path and the configuration it is learned under, and
/// configures `stack` with that configuration.
fn draw_path(d: &mut Draw, stack: &mut HostStack) -> Path {
    let src_held_second = d.below(4) == 0;
    let before_addrs: Vec<Cidr4> = if src_held_second {
        vec![cidr(ME, 24), cidr(SECOND, 24)]
    } else {
        vec![cidr(ME, 24)]
    };
    let src = match d.below(3) {
        0 => ME,
        1 => TAKEN,
        _ => {
            if src_held_second {
                SECOND
            } else {
                ME
            }
        }
    };
    let dst = d.pick(&[FAR, OTHER, NEAR]);
    let tos = d.pick(&[0u8, 0x10]);
    let redirect_gw = d.pick(&REDIRECT_GATEWAYS);
    let before_gw = d.pick(&[G1, G1, 0, G3]);
    let mut before_routes = Vec::new();
    // A route that ends between the Redirect and the change leaves the
    // path, at the change, with the first hop it has without the route.
    let before_expires = d.pick(&[u64::MAX, u64::MAX, 1500]);
    if d.bit() {
        // A route through the destination itself makes its first hop the
        // destination, the hop a direct path has.
        before_routes.push(route(
            dst & 0xffff_ff00,
            24,
            d.pick(&[G1, G3, dst]),
            before_expires,
        ));
    }
    if d.bit() {
        before_routes.push(route(0x0a09_0000, 16, ME, u64::MAX));
    }
    assert!(configure(stack, &before_addrs, before_gw, &before_routes));
    Path {
        before_addrs,
        src,
        dst,
        tos,
        redirect_gw,
        before_gw,
    }
}

/// The new configuration: the clock, the addresses, the IPv4 gateway and
/// the static routes, with the routes' kind.
struct Change {
    now: u64,
    kind: &'static str,
    addrs: Vec<Cidr4>,
    gateway: u32,
    routes: Vec<Route4>,
}

/// The new IPv4 gateway, with `own` one of the new addresses `addrs`.
fn draw_gateway(d: &mut Draw, path: &Path, addrs: &[Cidr4], own: u32) -> u32 {
    match d.below(11) {
        0 => 0,
        1 => path.before_gw,
        2 => {
            if path.redirect_gw == G3 {
                0x0a00_00f9
            } else {
                G3
            }
        }
        3 => path.redirect_gw,
        4 => own,
        5 => d.pick(&[0x0a00_00ff, directed(addrs[0]), u32::MAX]),
        6 => 0xe000_0005,
        7 => 0x0000_0005,
        8 => 0x7f00_0001,
        9 => 0xac10_0001,
        _ => path.dst,
    }
}

/// Draws the new configuration after `t0`.
fn draw_change(d: &mut Draw, path: &Path, t0: u64) -> Change {
    let (src, dst, redirect_gw) = (path.src, path.dst, path.redirect_gw);
    let now = d.pick(&[t0, 2 * t0]);
    let addrs: Vec<Cidr4> = match d.below(8) {
        0 | 1 => path.before_addrs.clone(),
        2 => vec![cidr(ME, 16)],
        3 => vec![cidr(ME, 24), cidr(0x0a00_0101, 24)],
        4 => vec![cidr(0x0a00_0002, 24)],
        5 => vec![cidr(0x0a00_0501, 24)],
        6 => vec![cidr(ME, 25)],
        _ => vec![cidr(ME, 24), cidr(redirect_gw, 24)],
    };
    let own = addrs[d.below(addrs.len())].address;
    let gateway = draw_gateway(d, path, &addrs, own);
    let expires = d.pick(&[u64::MAX, u64::MAX, u64::MAX, now, 1500]);
    let (kind, routes) = match d.below(3) {
        0 => ("none", Vec::new()),
        1 => {
            let (prefix, len) = d.pick(&[(dst & 0xffff_ff00, 24u8), (dst, 32), (0, 0)]);
            let via = d.pick(&[G1, G3, redirect_gw, 0x0a00_007f, dst]);
            ("neighbour", vec![route(prefix, len, via, expires)])
        }
        _ => {
            let (prefix, len) = d.pick(&[
                (redirect_gw, 32u8),
                (src, 32),
                (src & 0xffff_0000, 16),
                (dst & 0xffff_ff00, 24),
            ]);
            ("local", vec![route(prefix, len, own, expires)])
        }
    };
    Change {
        now,
        kind,
        addrs,
        gateway,
        routes,
    }
}

/// Whether the host of `stack` holds the Redirect `learned`.
fn holds_redirect(stack: &HostStack, learned: (u32, u32, u8, u32)) -> bool {
    let h = &stack.ip.host;
    h.redirect4_set
        && (
            h.redirect4_src,
            h.redirect4_dst,
            h.redirect4_tos,
            h.redirect4_gw,
        ) == learned
}

fn one(seed: u64) -> Outcome {
    let mut d = Draw(seed);
    let mut stack = HostStack::new(
        crate::host_arenas(),
        crate::ip_arenas(1500, 16),
        LinkMedium::Ip,
        [0; 6],
        1500,
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([1; 32]),
            dad: fictionet_core::DadSource::new([2; 32]),
        },
        fictionet_core::Ipv4IdKey::new([3; 32]),
        0,
    )
    .expect("a stack");
    let any_ip = d.bit();
    stack.set_any_ip(any_ip);

    // The path and the configuration it is learned under.
    let path = draw_path(&mut d, &mut stack);
    let (src, dst, tos, redirect_gw) = (path.src, path.dst, path.tos, path.redirect_gw);

    let t0 = 1000;
    stack.last_now = t0;
    let Some(router) = stack.ip.host.next_hop4_for_at(src, dst, tos, t0) else {
        return Outcome::NotLearned;
    };
    let message = redirect(router, ME, src, dst, tos, redirect_gw);
    let _ = stack.ip.arrive(
        t0,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &message,
            link: LinkCast::Unicast,
        }),
    );
    let learned = (src, dst, tos, redirect_gw);
    if !holds_redirect(&stack, learned) {
        return Outcome::NotLearned;
    }

    // The new configuration.
    let change = draw_change(&mut d, &path, t0);
    let now = change.now;
    stack.last_now = now;

    let before = reading(&stack);
    // The change moves IP's clock to its own time first.
    let stored = stack.ip.host.now.max(now);
    if !configure(&mut stack, &change.addrs, change.gateway, &change.routes) {
        return Outcome::Refused;
    }
    let after = reading(&stack);
    let native = holds_redirect(&stack, learned);
    let conjuncts = stands_conjuncts(&before, &after, now, stored, learned, router);
    let same_hop = hop(&before, now, stored, src, dst) == hop(&after, now, stored, src, dst);
    // Which arm of `IpCommit.direct` holds: the `takes4 && takenDirect4` one
    // (native `any_ip_ours4 && !holds4 && ...` in `is_direct4`) or `direct4`.
    let taken_arm = takes4(&after, stored, src) && taken_direct4(&after.addrs4, src, dst);
    let direct_arm = direct4(&after.addrs4, src, dst);
    Outcome::Ran(Case {
        seed,
        any_ip,
        kind: change.kind,
        redirect: learned,
        before,
        after,
        now,
        stored,
        conjuncts,
        same_hop,
        native,
        arms: (taken_arm, direct_arm),
    })
}

/// The counts over the seeds, and the disagreements shown so far.
#[derive(Default)]
struct Tally {
    by: BTreeMap<(bool, &'static str), Counts>,
    not_learned: u64,
    refused: u64,
    shown: u64,
    shown_old: u64,
    new_differs_from_old: u64,
    old_new_by: BTreeMap<&'static str, u64>,
    taken_arm_true: u64,
    taken_arm_decides: u64,
}

impl Tally {
    /// Counts one case that ran.
    fn take(&mut self, case: &Case) {
        let c = &case.conjuncts;
        let new = c.iter().all(|holds| *holds);
        let old = c[0] && c[1] && c[2] && c[3] && case.same_hop;
        let counts = self.by.entry((case.any_ip, case.kind)).or_default();
        counts.total += 1;
        if case.native {
            counts.native_kept += 1;
        }
        if new == case.native {
            counts.agree += 1;
        } else {
            counts.disagree += 1;
            if self.shown < 5 {
                self.shown += 1;
                println!(
                    "DISAGREE (NEW) native {} text {}: {}",
                    case.native,
                    new,
                    case.describe()
                );
            }
        }
        if old == case.native {
            counts.old_agree += 1;
        } else {
            counts.old_disagree += 1;
            if self.shown_old < 5 {
                self.shown_old += 1;
                println!(
                    "DISAGREE (OLD) native {} old text {}: {}",
                    case.native,
                    old,
                    case.describe()
                );
            }
        }
        match c.iter().position(|holds| !*holds) {
            Some(first) => counts.first_false[first] += 1,
            None => counts.stands += 1,
        }
        if new != old {
            self.new_differs_from_old += 1;
            let which = if c[4] {
                "hop not the router"
            } else if case.arms.1 {
                "direct4 arm"
            } else {
                "taken arm only"
            };
            *self.old_new_by.entry(which).or_default() += 1;
        }
        if case.arms.0 {
            self.taken_arm_true += 1;
            if !case.arms.1 && c[..4].iter().all(|holds| *holds) {
                self.taken_arm_decides += 1;
            }
        }
    }

    /// Prints the counts; returns them summed over every group.
    fn report(&self, seeds: u64) -> Counts {
        let (not_learned, refused) = (self.not_learned, self.refused);
        println!("seeds {seeds}, Redirect not learned {not_learned}, configure refused {refused}");
        println!("conjuncts: {CONJUNCTS:?}");
        let mut all = Counts::default();
        let mut on = Counts::default();
        let mut off = Counts::default();
        let mut kinds: BTreeMap<&'static str, Counts> = BTreeMap::new();
        for ((any_ip, kind), counts) in &self.by {
            println!("any_ip {any_ip:5} routes {kind:9}: {}", counts.line());
            all.add(counts);
            if *any_ip {
                on.add(counts);
            } else {
                off.add(counts);
            }
            kinds.entry(kind).or_default().add(counts);
        }
        for (kind, counts) in &kinds {
            println!("routes {kind:9} (any_ip both): {}", counts.line());
        }
        println!("any_ip on : {}", on.line());
        println!("any_ip off: {}", off.line());
        println!("all       : {}", all.line());
        let (new_differs_from_old, old_new_by) = (self.new_differs_from_old, &self.old_new_by);
        println!("NEW and OLD texts differ on {new_differs_from_old} calls: {old_new_by:?}");
        let (taken_arm_true, taken_arm_decides) = (self.taken_arm_true, self.taken_arm_decides);
        println!(
            "IpCommit.direct taken arm true on {taken_arm_true} calls; taken arm alone with conjuncts 0-3 true (decides conjunct 4) on {taken_arm_decides}"
        );
        all
    }
}

/// Over many seeds, whether the native host still holds the Redirect after
/// `Stack::configure` agrees with `IpCommit.stands` (NEW, and OLD without
/// its two new conjuncts). Prints the counts; fails on any disagreement
/// with NEW.
#[test]
fn configure_keeps_a_redirect_as_ip_commit_stands_says() {
    let seeds: u64 = 40_000;
    let mut tally = Tally::default();
    for seed in 0..seeds {
        match one(seed) {
            Outcome::NotLearned => tally.not_learned += 1,
            Outcome::Refused => tally.refused += 1,
            Outcome::Ran(case) => tally.take(&case),
        }
    }
    let all = tally.report(seeds);
    assert_eq!(
        all.disagree, 0,
        "the native host and IpCommit.stands (NEW) disagree"
    );
}

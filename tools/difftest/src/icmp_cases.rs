//! ICMP messages as they leave a host.
//!
//! The harness sends each stack the same Echo Requests, datagrams for a port
//! with no socket, and Packet Too Bigs, and reads the packets that answer
//! them: how long they are, whether the message came in fragments, Don't
//! Fragment, the Identifications, and how much of the refused datagram an
//! error quotes. Each answer is judged by the RFCs, and Fictionet's must
//! also leave as Linux's does.

use fictionet_difftest_guest::{GUEST_MAC, fill};

use crate::dst::frames::{self, Checksum, IcmpMessage, Ip4};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::{SUBJECT_MAC, peer_host, peer_ip, subject_ip};
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire::{pseudo, sum};

/// What the harness sends.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ask {
    /// An Echo Request with this many data octets.
    Echo(usize),
    /// The same over IPv6, in fragments that each came in fragments.
    NestedEcho(usize),
    /// A UDP datagram of this many octets for a port with no socket.
    ClosedPort(usize),
}

struct Case {
    name: &'static str,
    v6: bool,
    ask: Ask,
    /// The path's MTU, and what the Packet Too Big that tells it, after the
    /// first answer, is about.
    path: Option<(u16, About)>,
}

/// The packet of the host that was too big for the path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum About {
    /// A datagram of [`LONG`] octets that a UDP socket sent back.
    Datagram,
    /// The first Echo Reply.
    Reply,
}

const LINK: u16 = 1500;
/// The octets of the datagram it gets.
const LONG: usize = 1400;

impl Case {
    /// The UDP socket that sends its datagrams back: in the guest the one of
    /// the case before is still open.
    fn port(&self) -> u16 {
        24_000 + u16::from(self.v6)
    }

    /// Whether the answers of the subject of `pairing` are judged.
    fn judges(&self, pairing: Pairing) -> bool {
        !matches!(self.ask, Ask::NestedEcho(_)) || pairing == Pairing::OursSmol
    }

    const fn role(&self) -> Role {
        match self.path {
            Some((_, About::Datagram)) => Role::UdpEcho { v6: self.v6 },
            _ => Role::Closed,
        }
    }
}

const fn case(name: &'static str, v6: bool, ask: Ask) -> Case {
    let path = None;
    Case {
        name,
        v6,
        ask,
        path,
    }
}

const CASES: &[Case] = &[
    case("icmp-echo", false, Ask::Echo(56)),
    case("icmp-echo-v6", true, Ask::Echo(56)),
    case("icmp-echo-over-link", false, Ask::Echo(3000)),
    case("icmp-echo-over-link-v6", true, Ask::Echo(3000)),
    // RFC 8200 section 4.1: "IPv6 nodes must accept and attempt to process
    // extension headers in any order and occurring any number of times in the
    // same packet", a Fragment header behind another one too. Linux drops it, as
    // RFC 8504 section 5.3 lets it: "a host may place limits on the number and
    // sizes of extension headers and options it is willing to process". So only
    // Fictionet is held to an answer.
    case("icmp-echo-nested-v6", true, Ask::NestedEcho(3000)),
    Case {
        path: Some((1000, About::Datagram)),
        ..case("icmp-echo-over-path", false, Ask::Echo(1400))
    },
    Case {
        path: Some((1280, About::Datagram)),
        ..case("icmp-echo-over-path-v6", true, Ask::Echo(1400))
    },
    // A router cuts an IPv4 reply, which leaves without Don't Fragment: no
    // report is about one.
    Case {
        path: Some((1280, About::Reply)),
        ..case("icmp-echo-reply-too-big-v6", true, Ask::Echo(1400))
    },
    case("icmp-quote-whole", false, Ask::ClosedPort(100)),
    case("icmp-quote-whole-v6", true, Ask::ClosedPort(100)),
    case("icmp-quote-cut", false, Ask::ClosedPort(1400)),
    case("icmp-quote-cut-v6", true, Ask::ClosedPort(1400)),
];

/// How often each case asks.
const ASKS: u16 = 3;

/// The answers among `frames`: Echo Replies and Destination Unreachables.
fn answers(frames: &[Vec<u8>], v6: bool) -> Vec<IcmpMessage> {
    let kinds: &[u8] = if v6 { &[1, 129] } else { &[0, 3] };
    let sent = frames.iter().map(|f| &f[..]);
    let mut out = frames::icmp_messages(sent, peer_ip(v6), subject_ip(v6));
    out.retain(|m| m.octets.first().is_none_or(|k| kinds.contains(k)));
    out
}

/// What an answer of Linux must have in common with `m`.
fn shape(m: &IcmpMessage) -> String {
    format!(
        "type {} code {}, {} octets in packets of {:?}{}{}",
        m.octets.first().unwrap_or(&0),
        m.octets.get(1).unwrap_or(&0),
        m.octets.len(),
        m.packets,
        if m.dont_fragment {
            ", Don't Fragment"
        } else {
            ""
        },
        if m.whole { "" } else { ", not whole" },
    )
}

/// What the RFCs ask of the answer `m` to `asked`, on a path of `path`.
fn judge(m: &IcmpMessage, case: &Case, asked: &[u8], path: u16) -> Result<(), String> {
    let v6 = case.v6;
    if !m.whole {
        return Err("its last fragment never left".into());
    }
    let base = if v6 {
        pseudo(peer_ip(v6), subject_ip(v6), 58, m.octets.len())
    } else {
        0
    };
    if m.octets.len() < 8 || sum(base, &m.octets) as u16 != 0xffff {
        return Err("its checksum is wrong (RFC 792, RFC 4443 2.3)".into());
    }
    if m.packets.iter().any(|len| *len > usize::from(path)) {
        return Err(format!(
            "a packet longer than the path's {path} octets (RFC 1191 3, RFC 8201 4)"
        ));
    }
    if m.packets.len() > 1 && m.dont_fragment {
        return Err("fragments with Don't Fragment (RFC 791 3.2)".into());
    }
    let header = if v6 { 40 } else { 20 };
    match case.ask {
        Ask::Echo(_) | Ask::NestedEcho(_) => {
            let kind = if v6 { 129 } else { 0 };
            if m.octets[..2] != [kind, 0] || m.octets[4..] != asked[header + 4..] {
                return Err("not the request's Identifier, Sequence Number and data (RFC 1122 3.2.2.6 MUST, RFC 4443 4.2 MUST)".into());
            }
        }
        Ask::ClosedPort(_) => {
            let quote = &m.octets[8..];
            if m.octets[..2] != if v6 { [1, 4] } else { [3, 3] } {
                return Err("not a port unreachable (RFC 1122 4.1.3.1, RFC 4443 3.1)".into());
            }
            if !asked.starts_with(quote) {
                return Err("the quote is not the start of the datagram (RFC 792)".into());
            }
            if v6 && quote.len() != asked.len().min(1280 - 48) {
                return Err(format!(
                    "it quotes {} octets, not as many as fit in 1280 (RFC 4443 2.4(c) MUST)",
                    quote.len()
                ));
            }
            if !v6 && quote.len() < header + 8 {
                return Err("it quotes less than the header and 8 octets (RFC 1122 3.2.2)".into());
            }
            if !v6 && m.octets.len() + header > 576 {
                return Err("the error is over 576 octets (RFC 1812 4.3.2.3)".into());
            }
        }
    }
    Ok(())
}

/// The packet that asks, whole.
fn request(case: &Case, k: u16) -> Vec<u8> {
    let (src, dst) = (subject_ip(case.v6), peer_ip(case.v6));
    let ip = Ip4 {
        id: k,
        df: false,
        ttl: 64,
    };
    match case.ask {
        Ask::Echo(size) | Ask::NestedEcho(size) => {
            let kind = if case.v6 { 128 } else { 8 };
            let mut data = vec![0; size];
            fill(u64::from(k), 0, &mut data);
            let message = frames::icmp(src, dst, (kind, 0), 0x4d2_0000 | u32::from(k), &data);
            let protocol = if case.v6 { 58 } else { 1 };
            frames::ip_packet(src, dst, protocol, &message, ip)
        }
        Ask::ClosedPort(size) => {
            let data = vec![k as u8; size];
            let datagram = frames::udp((src, 5000), (dst, 9), &data, Checksum::Right);
            frames::ip_packet(src, dst, 17, &datagram, ip)
        }
    }
}

/// `packet`, which asks as `case` says, as frames for a link of [`LINK`]
/// octets.
fn on_link(case: &Case, packet: &[u8], k: u16) -> Vec<Vec<u8>> {
    let to_target = |p: &[u8]| frames::ethernet(SUBJECT_MAC, GUEST_MAC, p);
    if packet.len() <= usize::from(LINK) {
        return vec![to_target(packet)];
    }
    let Some(view) = frames::view(packet) else {
        return Vec::new();
    };
    let pieces = frames::cut(&packet[view.header..], 1448);
    let mut packets = frames::fragments(view.src, view.dst, view.protocol, u32::from(k), &pieces);
    if let Ask::NestedEcho(_) = case.ask {
        let nested = (1..).zip(&packets).flat_map(|(n, fragment)| {
            let pieces = frames::cut(&fragment[view.header..], 800);
            let id = n << 16 | u32::from(k);
            // 44: the protocol in a fragment is a Fragment header.
            frames::fragments(view.src, view.dst, 44, id, &pieces)
        });
        packets = nested.collect();
    }
    packets.iter().map(|p| to_target(p)).collect()
}

/// Before the asks that are judged: the datagram the UDP socket sends back.
fn first(case: &Case, target: &mut dyn Target, window_ms: u64) -> Option<Vec<u8>> {
    // A request that is not judged: some stacks drop the first answer while
    // they ask for the harness's Ethernet address.
    for frame in on_link(case, &request(case, 0), 0) {
        target.send(frame);
    }
    let (src, dst) = (subject_ip(case.v6), peer_ip(case.v6));
    if let Role::UdpEcho { .. } = case.role() {
        let long = frames::udp((src, 5000), (dst, case.port()), &[7; LONG], Checksum::Right);
        let ip = Ip4 {
            id: 0,
            df: false,
            ttl: 64,
        };
        target.send(frames::ethernet(
            SUBJECT_MAC,
            GUEST_MAC,
            &frames::ip_packet(src, dst, 17, &long, ip),
        ));
    }
    target.frames(window_ms).iter().find_map(|f| {
        let packet = frames::ip_of(f);
        (frames::view(packet)?.protocol == 17).then(|| packet.to_vec())
    })
}

/// Asks `target` as `case` says: how each answer left, and what is wrong.
/// For the first `settle_ms` it only starts.
fn ask(case: &Case, target: &mut dyn Target, settle_ms: u64) -> (Vec<String>, Vec<String>) {
    // One error a second is all a host owes (RFC 1122 3.2.2.8, RFC 4443
    // 2.4(f)).
    let window_ms = match case.ask {
        Ask::Echo(_) | Ask::NestedEcho(_) => 150,
        Ask::ClosedPort(_) => 1100,
    };
    let (mut shapes, mut problems) = (Vec::new(), Vec::new());
    let mut ids = Vec::new();
    let mut path = LINK;
    let _ = target.frames(settle_ms);
    let echoed = first(case, target, window_ms);
    for k in 1..=ASKS {
        let asked = request(case, k);
        for frame in on_link(case, &asked, k) {
            target.send(frame);
        }
        let got = answers(&target.frames(window_ms), case.v6);
        shapes.extend(got.iter().map(shape));
        let [answer] = &got[..] else {
            problems.push(format!("request {k}: {} answers, one expected", got.len()));
            continue;
        };
        if let Err(e) = judge(answer, case, &asked, path) {
            problems.push(format!("request {k}: {}: {e}", shape(answer)));
        }
        if !answer.dont_fragment {
            ids.extend(answer.id);
        }
        if let Some((mtu, about)) = case.path.filter(|_| k == 1) {
            path = mtu;
            let kind = if case.v6 { (2, 0) } else { (3, 4) };
            let about = match (about, &echoed) {
                (About::Reply, _) => &answer.first,
                (About::Datagram, Some(datagram)) => datagram,
                (About::Datagram, None) => {
                    problems.push("the UDP socket sent nothing back".into());
                    break;
                }
            };
            let (src, dst) = (subject_ip(case.v6), peer_ip(case.v6));
            let packet = frames::icmp_error(src, dst, kind, u32::from(mtu), about);
            target.send(frames::ethernet(SUBJECT_MAC, GUEST_MAC, &packet));
        }
    }
    let all = ids.len();
    ids.sort_unstable();
    ids.dedup();
    if ids.len() < all {
        problems.push(format!(
            "{all} packets that may be fragmented have {} Identifications (RFC 6864 4.3, RFC 8200 4.5 MUST: each its own)",
            ids.len()
        ));
    }
    (shapes, problems)
}

/// Every case on each in-process stack, and on Linux when `vm` is given.
#[must_use]
pub fn run(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let wanted = || {
        CASES.iter().enumerate().filter(|(_, c)| {
            options
                .only
                .as_ref()
                .is_none_or(|o| c.name.contains(o.as_str()))
        })
    };
    let mut cells = Vec::new();
    let mut linux = vec![None; CASES.len()];
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("icmp");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                for (i, case) in wanted() {
                    let fresh = vm.setup.clone().apply(&mut vm, false);
                    vm.flush_frames();
                    probe::start_linux(&mut vm, case.role(), case.port(), 5000);
                    let mut target = LinuxTarget::new(&mut vm);
                    let (shapes, mut problems) = ask(case, &mut target, 0);
                    linux[i] = case.judges(Pairing::Linux).then(|| shapes.clone());
                    let events = target.take_events();
                    let pairing = Pairing::Linux;
                    if !case.judges(pairing) {
                        problems.clear();
                    }
                    problems.extend(fresh.err());
                    cells.push(probe::cell(
                        case.name, pairing, shapes, problems, events, options,
                    ));
                }
            }
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    if !options.sim && vm.is_none() {
        return cells;
    }
    for pairing in Pairing::each_subject() {
        for (i, case) in wanted() {
            let config = peer_host(options.seed + 400 + i as u64);
            let stack = pairing.subject().make(&config, &options.turns);
            let mut target = SimTarget::new(stack, case.role(), case.port(), 5000);
            // Its IPv6 address is under its duplicate test at first.
            let (shapes, mut problems) = ask(case, &mut target, 2000);
            if !case.judges(pairing) {
                problems.clear();
            }
            if pairing == Pairing::OursSmol
                && let Some(linux) = &linux[i]
                && *linux != shapes
            {
                problems.push(format!("Linux answers {linux:?}, not {shapes:?}"));
            }
            let events = target.take_events();
            cells.push(probe::cell(
                case.name, pairing, shapes, problems, events, options,
            ));
        }
    }
    cells
}

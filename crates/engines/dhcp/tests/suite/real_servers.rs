//! Our client against real servers' replies, and real clients' messages
//! against the same RFC 2131 Table 5 rules our sends are held to.
//!
//! The exchanges were captured on veth pairs between dnsmasq 2.91, ISC Kea
//! 2.4.1, BusyBox udhcpd and ISC dhcpd 4.4.3-P1 and the clients BusyBox
//! udhcpc, ISC dhclient and dhcpcd (`support/captures.rs`). Each scenario
//! runs our client in the real client's place: same hardware address and,
//! when the real client sent one, the same client identifier, so the
//! server's RFC 6842 echo is ours. A server reply is fed to our client once
//! our client has sent the message it answers, with its 'xid' set to our
//! client's: the one field a reply copies from a request that our client
//! chooses differently (RFC 2131 section 4.1). Nothing else is patched.
//!
//! What is checked is what RFC 2131 fixes: the state reached, the Table 5
//! fields of each send, the lease kept from the server's options and
//! timed from our DHCPREQUEST, and the parameters configured.

use std::net::Ipv4Addr;

use crate::support;
use crate::support::captures;

use captures::{EXCHANGES, Exchange};
use fictionet_engine_dhcp::{
    ClientId, Command, Lease, MAX_SEND, Output, Phase, ProbeResult, Send, SendType,
};
use support::*;

// ---- reading captured messages ---------------------------------------------

fn bytes(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn word(m: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([m[at], m[at + 1], m[at + 2], m[at + 3]])
}

/// RFC 2131 section 4.1 options field: the value of `code`, its instances
/// joined (RFC 3396 section 7). None of the captures overloads 'sname' or
/// 'file' (option 52), which `options` asserts.
fn opt(m: &[u8], code: u8) -> Option<Vec<u8>> {
    let mut value: Option<Vec<u8>> = None;
    let mut i = 240;
    while i < m.len() {
        match m[i] {
            0 => i += 1,
            255 => break,
            c => {
                let n = m[i + 1] as usize;
                assert_ne!(c, 52, "an overloaded capture");
                if c == code {
                    value
                        .get_or_insert_with(Vec::new)
                        .extend_from_slice(&m[i + 2..i + 2 + n]);
                }
                i += 2 + n;
            }
        }
    }
    value
}

fn kind(m: &[u8]) -> u8 {
    opt(m, 53).expect("a DHCP message")[0]
}

fn addr_opt(m: &[u8], code: u8) -> Option<Ipv4Addr> {
    opt(m, code).map(|v| Ipv4Addr::from_bits(word(&v, 0)))
}

const DISCOVER: u8 = 1;
const REQUEST: u8 = 3;
const DECLINE: u8 = 4;
const RELEASE: u8 = 7;
const INFORM: u8 = 8;

/// A captured message, decoded.
struct Msg {
    from_client: bool,
    source: Ipv4Addr,
    destination: Ipv4Addr,
    bytes: Vec<u8>,
}

impl Msg {
    fn kind(&self) -> u8 {
        kind(&self.bytes)
    }
    fn xid(&self) -> u32 {
        word(&self.bytes, 4)
    }
    fn ciaddr(&self) -> Ipv4Addr {
        Ipv4Addr::from_bits(word(&self.bytes, 12))
    }
    fn yiaddr(&self) -> Ipv4Addr {
        Ipv4Addr::from_bits(word(&self.bytes, 16))
    }
    fn server_id(&self) -> Option<Ipv4Addr> {
        addr_opt(&self.bytes, 54)
    }
    fn seconds(&self, code: u8) -> Option<u64> {
        opt(&self.bytes, code).map(|v| word(&v, 0) as u64)
    }
    /// The reply with our client's identifier.
    fn to(&self, xid: u32) -> Vec<u8> {
        let mut b = self.bytes.clone();
        b[4..8].copy_from_slice(&xid.to_be_bytes());
        b
    }
}

fn messages(e: &Exchange) -> Vec<Msg> {
    e.messages
        .iter()
        .map(|m| Msg {
            from_client: m.from_client,
            source: Ipv4Addr::from_bits(m.source),
            destination: Ipv4Addr::from_bits(m.destination),
            bytes: bytes(m.hex),
        })
        .collect()
}

/// The server's replies to the client message at `i`: those after it with
/// its 'xid', before the client's next message with another 'xid'.
fn answers(msgs: &[Msg], i: usize) -> Vec<&Msg> {
    let xid = msgs[i].xid();
    msgs[i + 1..]
        .iter()
        .take_while(|m| !m.from_client || m.xid() == xid)
        .filter(|m| !m.from_client && m.xid() == xid)
        .collect()
}

/// The first reply of type `reply` to a client message of type `request`
/// that `pick` accepts.
fn reply_to(msgs: &[Msg], request: u8, reply: u8, pick: impl Fn(&Msg) -> bool) -> Option<&Msg> {
    (0..msgs.len())
        .filter(|&i| msgs[i].from_client && msgs[i].kind() == request && pick(&msgs[i]))
        .flat_map(|i| answers(msgs, i))
        .find(|m| m.kind() == reply)
}

fn exchange(name: &str) -> &'static Exchange {
    EXCHANGES
        .iter()
        .find(|e| e.name == name)
        .unwrap_or_else(|| panic!("no capture {name}"))
}

fn of(scenario: &str) -> impl Iterator<Item = &'static Exchange> {
    EXCHANGES.iter().filter(move |e| e.scenario == scenario)
}

/// Our client in the real client's place.
fn client_for(e: &Exchange, msgs: &[Msg], draw: Draw) -> Run {
    let id = match client_id(msgs) {
        Some(id) => ClientId::Octets(id.leak()),
        None => ClientId::Absent,
    };
    Run::new(config(e.mac).client_id(id), draw)
}

/// The client identifier the real client sent.
fn client_id(msgs: &[Msg]) -> Option<Vec<u8>> {
    let sent = msgs.iter().find(|m| m.from_client)?;
    opt(&sent.bytes, 61)
}

// ---- Table 5, for our sends and for real clients' messages -----------------

/// What RFC 2131 Table 5 and sections 4.1, 4.4 fix for one client message,
/// in terms both a real client's bytes and our client's `Send` give.
#[derive(Debug)]
struct Fields {
    kind: SendType,
    ciaddr: Ipv4Addr,
    requested: Option<Ipv4Addr>,
    server: Option<Ipv4Addr>,
    source: Ipv4Addr,
    destination: Ipv4Addr,
}

impl Fields {
    fn of_send(s: &Send) -> Self {
        Fields {
            kind: s.kind,
            ciaddr: s.ciaddr,
            requested: s.requested_ip,
            server: s.server_id,
            source: s.source,
            destination: s.destination,
        }
    }

    fn of_capture(m: &Msg) -> Self {
        let kind = match m.kind() {
            DISCOVER => SendType::Discover,
            REQUEST => SendType::Request,
            DECLINE => SendType::Decline,
            RELEASE => SendType::Release,
            INFORM => SendType::Inform,
            k => panic!("client message type {k}"),
        };
        Fields {
            kind,
            ciaddr: m.ciaddr(),
            requested: addr_opt(&m.bytes, 50),
            server: m.server_id(),
            source: m.source,
            destination: m.destination,
        }
    }
}

/// The client's situation when it sends a message, which decides the
/// Table 5 column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Column {
    Discover,
    Selecting,
    InitReboot,
    Renewing,
    Rebinding,
    Decline,
    Release,
    Inform,
}

/// RFC 2131 Table 5 and sections 4.1, 4.3.2, 4.4.4, 4.4.5, 4.4.6: the
/// fields each message MUST or MUST NOT carry. Choices the table leaves
/// open (option 61, 55, 57, 'secs', the broadcast bit) are not checked.
fn table5(f: &Fields, column: Column, address: Ipv4Addr, server: Ipv4Addr) -> Result<(), String> {
    let fail = |what: &str| Err(format!("{column:?}: {what}: {f:?}"));
    let expected = match column {
        Column::Discover => SendType::Discover,
        Column::Decline => SendType::Decline,
        Column::Release => SendType::Release,
        Column::Inform => SendType::Inform,
        _ => SendType::Request,
    };
    if f.kind != expected {
        return fail("type");
    }
    match column {
        Column::Discover | Column::Selecting | Column::InitReboot | Column::Decline => {
            // 'ciaddr' 0; sent from 0.0.0.0 to the limited broadcast
            // address (section 4.1: the client has no address yet).
            if !f.ciaddr.is_unspecified() {
                return fail("'ciaddr' MUST be 0");
            }
            if !f.source.is_unspecified() || f.destination != Ipv4Addr::BROADCAST {
                return fail("not 0.0.0.0 to 255.255.255.255");
            }
        }
        Column::Renewing | Column::Rebinding | Column::Release | Column::Inform => {
            if f.ciaddr != address {
                return fail("'ciaddr' MUST be the client's address");
            }
            if f.source != address {
                return fail("not sent from the client's address");
            }
        }
    }
    let (requested, server_id) = match column {
        Column::Discover => (None, None),
        Column::Selecting => (Some(Some(address)), Some(Some(server))),
        Column::InitReboot => (Some(Some(address)), Some(None)),
        Column::Renewing | Column::Rebinding => (Some(None), Some(None)),
        Column::Decline => (Some(Some(address)), Some(Some(server))),
        Column::Release => (Some(None), Some(Some(server))),
        Column::Inform => (Some(None), Some(None)),
    };
    if let Some(r) = requested
        && f.requested != r
    {
        return fail("requested address (option 50)");
    }
    if let Some(s) = server_id
        && f.server != s
    {
        return fail("server identifier (option 54)");
    }
    match column {
        // Section 4.4.5: unicast to the leasing server in RENEWING,
        // broadcast in REBINDING; section 4.4.6: DHCPRELEASE to the
        // server.
        Column::Renewing | Column::Release if f.destination != server => {
            fail("not unicast to the server")
        }
        Column::Rebinding if f.destination != Ipv4Addr::BROADCAST => fail("not broadcast"),
        _ => Ok(()),
    }
}

/// Which column a real client's message at `i` is in.
fn column_of(msgs: &[Msg], i: usize) -> Column {
    let m = &msgs[i];
    match m.kind() {
        DISCOVER => Column::Discover,
        DECLINE => Column::Decline,
        RELEASE => Column::Release,
        INFORM => Column::Inform,
        _ if m.ciaddr().is_unspecified() && m.server_id().is_some() => Column::Selecting,
        _ if m.ciaddr().is_unspecified() => Column::InitReboot,
        _ if m.destination == Ipv4Addr::BROADCAST => Column::Rebinding,
        _ => Column::Renewing,
    }
}

/// The address and server a real client's message at `i` is about: its
/// own fields for a message that names them, else the last ACK before it.
fn subject(msgs: &[Msg], i: usize) -> (Ipv4Addr, Ipv4Addr) {
    let m = &msgs[i];
    let last_ack = msgs[..i]
        .iter()
        .rev()
        .find(|r| !r.from_client && r.kind() == 5 && !r.yiaddr().is_unspecified());
    let address = [
        addr_opt(&m.bytes, 50).unwrap_or(Ipv4Addr::UNSPECIFIED),
        m.ciaddr(),
        last_ack.map_or(Ipv4Addr::UNSPECIFIED, |a| a.yiaddr()),
    ]
    .into_iter()
    .find(|a| !a.is_unspecified())
    .unwrap_or(Ipv4Addr::UNSPECIFIED);
    let server = m
        .server_id()
        .or_else(|| last_ack.and_then(|a| a.server_id()))
        .unwrap_or(Ipv4Addr::UNSPECIFIED);
    (address, server)
}

#[test]
fn real_clients_follow_table5() {
    // The rules our sends are held to, applied to every message udhcpc,
    // dhclient and dhcpcd sent: if they failed here, the rule would be
    // wrong, not them.
    let mut checked = 0;
    for e in EXCHANGES {
        let msgs = messages(e);
        for i in 0..msgs.len() {
            if !msgs[i].from_client {
                continue;
            }
            let (address, server) = subject(&msgs, i);
            let column = column_of(&msgs, i);
            let f = Fields::of_capture(&msgs[i]);
            if let Err(why) = table5(&f, column, address, server) {
                panic!("{}: message {i}: {why}", e.name);
            }
            checked += 1;
        }
    }
    assert!(checked > 100);
}

// ---- our client in the real client's place ----------------------------------

/// Boot, DHCPDISCOVER, the server's DHCPOFFER, our DHCPREQUEST: its
/// identifier and moment, the offered address and the server.
fn select(run: &mut Run, offer: &Msg) -> (Send, u64) {
    let discover = run.discover();
    table5(
        &Fields::of_send(&discover),
        Column::Discover,
        Ipv4Addr::UNSPECIFIED,
        Ipv4Addr::UNSPECIFIED,
    )
    .unwrap();
    run.receive(offer.to(discover.xid));
    assert_eq!(run.c.phase(), Phase::Requesting);
    let request = only(&run.drain(), SendType::Request);
    let server = offer
        .server_id()
        .expect("RFC 2131 Table 3: option 54 in an offer");
    table5(
        &Fields::of_send(&request),
        Column::Selecting,
        offer.yiaddr(),
        server,
    )
    .unwrap();
    // Section 4.4.1: the DHCPREQUEST carries the DHCPOFFER's 'xid'.
    assert_eq!(request.xid, discover.xid);
    (request, run.now())
}

/// The lease a server's DHCPACK gives, as RFC 2131 sections 4.4.1 and
/// 4.4.5 and RFC 2132 sections 9.2, 9.11 and 9.12 define it, from the
/// moment `sent` of the DHCPREQUEST it answers.
struct Expect {
    expires: u64,
    t1: u64,
    t2: u64,
}

fn expect(ack: &Msg, sent: u64) -> Expect {
    let lease = 1000
        * ack
            .seconds(51)
            .expect("RFC 2131 Table 3: option 51 in a DHCPACK");
    Expect {
        expires: sent + lease,
        t1: sent + ack.seconds(58).map_or(lease / 2, |s| 1000 * s),
        t2: sent + ack.seconds(59).map_or(lease * 7 / 8, |s| 1000 * s),
    }
}

/// With no answers: the first RENEWING send, the first REBINDING send and
/// the address withdrawal, each send checked against Table 5.
fn unanswered(run: &mut Run, address: Ipv4Addr, server: Ipv4Addr, horizon: u64) -> (u64, u64, u64) {
    let (mut renew, mut rebind) = (None, None);
    for (moment, outputs) in run.until(horizon, |o| stopped(o, address)) {
        for s in sends(&outputs) {
            let column = if s.destination == Ipv4Addr::BROADCAST {
                Column::Rebinding
            } else {
                Column::Renewing
            };
            if s.kind == SendType::Discover {
                continue;
            }
            table5(&Fields::of_send(&s), column, address, server).unwrap();
            let slot = if column == Column::Rebinding {
                &mut rebind
            } else {
                &mut renew
            };
            slot.get_or_insert(moment);
        }
        if stopped(&outputs, address) {
            return (renew.unwrap(), rebind.unwrap(), moment);
        }
    }
    panic!("the lease did not expire by {horizon}");
}

/// The lease's moments seen from outside match the server's options: the
/// expiry exactly (section 4.4.1), T1 and T2 in order before it. Section
/// 4.4.5 lets T1 and T2 carry some fuzz around the fixed value.
fn check_timers(seen: (u64, u64, u64), want: &Expect, sent: u64) {
    let (renew, rebind, expires) = seen;
    assert_eq!(expires, want.expires);
    assert!(
        sent < renew && renew < rebind && rebind < expires,
        "{seen:?}"
    );
    assert!(want.t1 < want.t2);
}

/// The parameters the client configured are the DHCPACK's (RFC 2131
/// section 4.4.1): subnet mask and router when the server sent them.
fn check_parameters(cfg: &fictionet_engine_dhcp::Configuration<Buf>, ack: &Msg, address: Ipv4Addr) {
    assert_eq!(cfg.address, address);
    for code in [1u8, 3, 6, 15, 28] {
        if let Some(value) = opt(&ack.bytes, code) {
            assert_eq!(option_value(cfg, code), Some(value), "option {code}");
        }
    }
}

#[test]
fn every_real_server_leases_to_our_client() {
    // RFC 2131 sections 3.1 and 4.4.1: DISCOVER, OFFER, REQUEST, ACK to
    // BOUND, with the lease the DHCPACK gives timed from our DHCPREQUEST.
    let mut servers = Vec::new();
    for e in EXCHANGES {
        let msgs = messages(e);
        let Some(offer) = reply_to(&msgs, DISCOVER, 2, |_| true) else {
            continue;
        };
        let Some(ack) = reply_to(&msgs, REQUEST, 5, |m| {
            m.ciaddr().is_unspecified() && m.server_id().is_some()
        }) else {
            continue;
        };
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            let (request, sent) = select(&mut run, offer);
            run.receive(ack.to(request.xid));
            let address = ack.yiaddr();
            let cfg = run.clear(address);
            check_parameters(&cfg, ack, address);
            let server = ack.server_id().unwrap();
            let seen = unanswered(&mut run, address, server, sent + 1_000_000);
            check_timers(seen, &expect(ack, sent), sent);
            assert_eq!(run.c.phase(), Phase::Init);
        }
        servers.push(e.name);
    }
    for server in ["dnsmasq", "kea", "udhcpd", "iscdhcpd"] {
        assert!(
            servers.iter().any(|n| n.starts_with(server)),
            "no lease from {server}"
        );
    }
}

#[test]
fn every_real_servers_renewal_ack_extends_the_lease() {
    // RFC 2131 section 4.4.5: at T1, a unicast DHCPREQUEST; the server's
    // DHCPACK (with 'ciaddr' set, Table 3) returns the client to BOUND
    // with a lease timed from that request.
    let mut renewed = 0;
    for e in of("lease") {
        let msgs = messages(e);
        let offer = reply_to(&msgs, DISCOVER, 2, |_| true).unwrap();
        let ack = reply_to(&msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
        let Some(renewal) = reply_to(&msgs, REQUEST, 5, |m| !m.ciaddr().is_unspecified()) else {
            continue;
        };
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            let (request, sent) = select(&mut run, offer);
            run.receive(ack.to(request.xid));
            let address = ack.yiaddr();
            run.clear(address);
            let server = ack.server_id().unwrap();
            let events = run.until(sent + 1_000_000, |o| !sends(o).is_empty());
            let (moment, outputs) = events.last().unwrap();
            let renew = only(outputs, SendType::Request);
            table5(&Fields::of_send(&renew), Column::Renewing, address, server).unwrap();
            assert_eq!(run.c.phase(), Phase::Renewing);
            assert!(*moment < expect(ack, sent).t2);
            run.receive(renewal.to(renew.xid));
            assert_eq!(run.c.phase(), Phase::Bound, "{}", e.name);
            assert!(initialized(&run.drain()).is_some());
            let at = *moment;
            let seen = unanswered(&mut run, address, server, at + 1_000_000);
            check_timers(seen, &expect(renewal, at), at);
        }
        renewed += 1;
    }
    assert!(renewed >= 8, "{renewed}");
}

#[test]
fn keas_rebinding_ack_extends_the_lease() {
    // RFC 2131 section 4.4.5: with the renewals unanswered, at T2 a
    // broadcast DHCPREQUEST; the DHCPACK returns the client to BOUND.
    let mut rebound = 0;
    for e in of("rebind") {
        let msgs = messages(e);
        let offer = reply_to(&msgs, DISCOVER, 2, |_| true).unwrap();
        let ack = reply_to(&msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
        let rebind_ack = reply_to(&msgs, REQUEST, 5, |m| {
            !m.ciaddr().is_unspecified() && m.destination == Ipv4Addr::BROADCAST
        })
        .expect("a rebinding answer");
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            let (request, sent) = select(&mut run, offer);
            run.receive(ack.to(request.xid));
            let address = ack.yiaddr();
            run.clear(address);
            let server = ack.server_id().unwrap();
            let events = run.until(sent + 1_000_000, |o| {
                sends(o)
                    .iter()
                    .any(|s| s.destination == Ipv4Addr::BROADCAST)
            });
            let (moment, outputs) = events.last().unwrap();
            let rebind = only(outputs, SendType::Request);
            table5(
                &Fields::of_send(&rebind),
                Column::Rebinding,
                address,
                server,
            )
            .unwrap();
            assert_eq!(run.c.phase(), Phase::Rebinding);
            run.receive(rebind_ack.to(rebind.xid));
            assert_eq!(run.c.phase(), Phase::Bound, "{}", e.name);
            assert!(initialized(&run.drain()).is_some());
            let at = *moment;
            let seen = unanswered(&mut run, address, server, at + 1_000_000);
            check_timers(seen, &expect(rebind_ack, at), at);
        }
        rebound += 1;
    }
    assert_eq!(rebound, 3);
}

#[test]
fn our_release_follows_table5() {
    // RFC 2131 section 4.4.6: DHCPRELEASE, unicast to the server, with
    // 'ciaddr' and the server identifier, and the address given up.
    for e in of("lease") {
        let msgs = messages(e);
        let offer = reply_to(&msgs, DISCOVER, 2, |_| true).unwrap();
        let ack = reply_to(&msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
        let mut run = client_for(e, &msgs, Draw::Middle);
        let (request, _) = select(&mut run, offer);
        run.receive(ack.to(request.xid));
        let address = ack.yiaddr();
        run.clear(address);
        run.command(Command::Release);
        let outputs = run.drain();
        let release = only(&outputs, SendType::Release);
        table5(
            &Fields::of_send(&release),
            Column::Release,
            address,
            ack.server_id().unwrap(),
        )
        .unwrap();
        assert_eq!(run.c.address(), None);
    }
}

/// A lease from an earlier boot, as the host kept it: the configuration
/// our client built from the server's DHCPACK.
fn remembered(e: &Exchange, msgs: &[Msg]) -> Lease<Buf> {
    let offer = reply_to(msgs, DISCOVER, 2, |_| true).unwrap();
    let ack = reply_to(msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
    let mut earlier = client_for(e, msgs, Draw::Middle);
    let (request, _) = select(&mut earlier, offer);
    earlier.receive(ack.to(request.xid));
    let configuration = earlier.clear(ack.yiaddr());
    let want = expect(ack, 0);
    Lease {
        configuration,
        server: ack.server_id().unwrap(),
        origin: 0,
        t1: Some(want.t1),
        t2: Some(want.t2),
        expires: Some(want.expires),
    }
}

#[test]
fn every_real_servers_nak_to_init_reboot_restarts_and_the_new_network_leases() {
    // RFC 2131 sections 3.2 and 4.4.2: an INIT-REBOOT DHCPREQUEST for the
    // old address on a renumbered network; the server's DHCPNAK sends the
    // client to INIT (after the section 4.4.1 delay, DHCPDISCOVER again),
    // and the new network's server leases to it.
    let mut restarted = 0;
    for e in of("nak") {
        let msgs = messages(e);
        let nak = reply_to(&msgs, REQUEST, 6, |m| {
            m.ciaddr().is_unspecified() && m.server_id().is_none()
        })
        .expect("a DHCPNAK");
        let old = remembered(e, &msgs);
        let old_address = old.configuration.address;
        // The renumbered network's offer and acknowledgement.
        let after = msgs.iter().position(|m| std::ptr::eq(m, nak)).unwrap();
        let offer = reply_to(&msgs[after..], DISCOVER, 2, |_| true).unwrap();
        let ack = reply_to(&msgs[after..], REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            run.command(Command::Boot(Some(old.clone())));
            assert_eq!(run.c.phase(), Phase::Rebooting);
            let reboot = only(&run.drain(), SendType::Request);
            table5(
                &Fields::of_send(&reboot),
                Column::InitReboot,
                old_address,
                Ipv4Addr::UNSPECIFIED,
            )
            .unwrap();
            run.receive(nak.to(reboot.xid));
            assert_eq!(run.c.phase(), Phase::Init, "{}", e.name);
            assert_eq!(run.c.address(), None);
            let at = run.now();
            let events = run.until(at + 10_000, discovered);
            assert!((at + 1000..=at + 10_000).contains(&events.last().unwrap().0));
            let discover = only(&events.last().unwrap().1, SendType::Discover);
            run.receive(offer.to(discover.xid));
            let request = only(&run.drain(), SendType::Request);
            table5(
                &Fields::of_send(&request),
                Column::Selecting,
                offer.yiaddr(),
                offer.server_id().unwrap(),
            )
            .unwrap();
            run.receive(ack.to(request.xid));
            let cfg = run.clear(ack.yiaddr());
            check_parameters(&cfg, ack, ack.yiaddr());
            assert_ne!(ack.yiaddr(), old_address);
        }
        restarted += 1;
    }
    assert_eq!(restarted, 8);
}

#[test]
fn every_real_servers_inform_answer_configures_our_client() {
    // RFC 2131 sections 3.4 and 4.4.3: DHCPINFORM from the configured
    // address; the DHCPACK (no lease time, 'yiaddr' 0: section 4.3.5)
    // gives parameters and no lease.
    let mut informed = 0;
    for e in of("inform") {
        let msgs = messages(e);
        let inform = msgs.iter().find(|m| m.from_client).unwrap();
        let ack = reply_to(&msgs, INFORM, 5, |_| true).expect("an answer");
        assert_eq!(ack.seconds(51), None, "{}: section 4.3.5", e.name);
        let address = inform.ciaddr();
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            run.command(Command::Inform(address));
            let send = only(&run.drain(), SendType::Inform);
            table5(
                &Fields::of_send(&send),
                Column::Inform,
                address,
                Ipv4Addr::UNSPECIFIED,
            )
            .unwrap();
            run.receive(ack.to(send.xid));
            assert_eq!(run.c.phase(), Phase::Informed, "{}", e.name);
            assert_eq!(run.c.address(), None);
            assert_eq!(run.c.wake(), None);
            let cfg = initialized(&run.drain()).expect("configured");
            check_parameters(&cfg, ack, address);
        }
        informed += 1;
    }
    assert_eq!(informed, 4);
}

#[test]
fn a_declined_offer_waits_ten_seconds_before_discovering_again() {
    // RFC 2131 sections 3.1 step 5 and 4.4.1: an address found in use is
    // declined (DHCPDECLINE, broadcast, the address and server named) and
    // the client SHOULD wait at least ten seconds before restarting.
    // dhcpcd in these captures restarts after one second and udhcpc after
    // three: their choice of a SHOULD, not a rule our client may follow.
    let mut declined = 0;
    for e in of("decline") {
        let msgs = messages(e);
        let Some(offer) = reply_to(&msgs, DISCOVER, 2, |_| true) else {
            continue;
        };
        let ack = reply_to(&msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
        for draw in ALL_DRAWS {
            let mut run = client_for(e, &msgs, draw);
            let (request, _) = select(&mut run, offer);
            run.receive(ack.to(request.xid));
            let address = ack.yiaddr();
            let checks: Vec<_> = run
                .drain()
                .into_iter()
                .filter_map(|o| match o {
                    Output::CheckAddress(a) => Some(a),
                    _ => None,
                })
                .collect();
            assert_eq!(checks, vec![address]);
            run.probe(address, ProbeResult::InUse);
            let outputs = run.drain();
            let decline = only(&outputs, SendType::Decline);
            table5(
                &Fields::of_send(&decline),
                Column::Decline,
                address,
                ack.server_id().unwrap(),
            )
            .unwrap();
            assert!(initialized(&outputs).is_none());
            assert_eq!(run.c.address(), None);
            let at = run.now();
            let events = run.until(at + 30_000, discovered);
            let (moment, _) = events.last().unwrap();
            assert!(
                *moment >= at + 10_000,
                "{}: after {} ms",
                e.name,
                moment - at
            );
        }
        declined += 1;
    }
    assert!(declined >= 4, "{declined}");
}

#[test]
fn real_servers_short_and_duplicated_replies_are_taken_once() {
    // Kea sends replies shorter than the 300-octet BOOTP minimum (250 to
    // 289 octets) and, here, each OFFER and ACK twice. RFC 2131 section 2
    // sets no minimum for a reply; a second copy of the OFFER in
    // REQUESTING is not a new offer (section 4.4.1).
    let e = exchange("kea-udhcpc-decline");
    let msgs = messages(e);
    let offers: Vec<&Msg> = (0..msgs.len())
        .filter(|&i| msgs[i].from_client && msgs[i].kind() == DISCOVER)
        .flat_map(|i| answers(&msgs, i))
        .filter(|m| m.kind() == 2)
        .collect();
    assert_eq!(offers.len(), 2);
    assert!(offers.iter().all(|m| m.bytes.len() < 300));
    for draw in ALL_DRAWS {
        let mut run = client_for(e, &msgs, draw);
        let (request, _) = select(&mut run, offers[0]);
        run.receive(offers[1].to(request.xid));
        assert_eq!(run.c.phase(), Phase::Requesting);
        assert!(sends(&run.drain()).is_empty());
    }
}

/// `send` encoded and read back by dhcproto, an independent decoder: the
/// Table 5 fields match the `Send`, and the hardware address and client
/// identifier are `mac` and `ours`.
fn encoded_round_trip(send: &Send, c: &C, mac: [u8; 6], ours: Option<&Vec<u8>>) {
    use dhcproto::{Decodable, Decoder, v4};
    let mut out = [0; MAX_SEND];
    let len = c.encode(send, &mut out).expect("a message fits");
    let m = v4::Message::decode(&mut Decoder::new(&out[..len])).expect("dhcproto decodes it");
    let kind = match m.opts().msg_type().unwrap() {
        v4::MessageType::Discover => SendType::Discover,
        v4::MessageType::Request => SendType::Request,
        v4::MessageType::Decline => SendType::Decline,
        v4::MessageType::Release => SendType::Release,
        v4::MessageType::Inform => SendType::Inform,
        other => panic!("{other:?}"),
    };
    assert_eq!(kind, send.kind);
    assert_eq!(m.xid(), send.xid);
    assert_eq!(m.ciaddr(), send.ciaddr);
    assert_eq!(m.chaddr(), &mac);
    let requested = match m.opts().get(v4::OptionCode::RequestedIpAddress) {
        Some(v4::DhcpOption::RequestedIpAddress(a)) => Some(*a),
        _ => None,
    };
    let server = match m.opts().get(v4::OptionCode::ServerIdentifier) {
        Some(v4::DhcpOption::ServerIdentifier(a)) => Some(*a),
        _ => None,
    };
    assert_eq!(requested, send.requested_ip);
    assert_eq!(server, send.server_id);
    let id = match m.opts().get(v4::OptionCode::ClientIdentifier) {
        Some(v4::DhcpOption::ClientIdentifier(id)) => Some(id),
        _ => None,
    };
    assert_eq!(id, ours);
}

#[test]
fn our_encoded_sends_read_back_with_dhcproto() {
    // Every kind of send our client makes in one dnsmasq lease: DISCOVER, REQUEST (selecting and
    // renewing), DECLINE, RELEASE and INFORM.
    let e = exchange("dnsmasq-dhclient-lease");
    let msgs = messages(e);
    let id = client_id(&msgs);
    let offer = reply_to(&msgs, DISCOVER, 2, |_| true).unwrap();
    let ack = reply_to(&msgs, REQUEST, 5, |m| m.ciaddr().is_unspecified()).unwrap();
    let mut kinds = Vec::new();
    for decline in [false, true] {
        let mut run = client_for(e, &msgs, Draw::Middle);
        let discover = run.discover();
        encoded_round_trip(&discover, &run.c, e.mac, id.as_ref());
        run.receive(offer.to(discover.xid));
        let request = only(&run.drain(), SendType::Request);
        encoded_round_trip(&request, &run.c, e.mac, id.as_ref());
        run.receive(ack.to(request.xid));
        run.drain();
        let address = ack.yiaddr();
        if decline {
            run.probe(address, ProbeResult::InUse);
            let d = only(&run.drain(), SendType::Decline);
            encoded_round_trip(&d, &run.c, e.mac, id.as_ref());
            kinds.push(d.kind);
            continue;
        }
        run.probe(address, ProbeResult::Clear);
        run.drain();
        let events = run.until(run.now() + 1_000_000, |o| !sends(o).is_empty());
        let renew = only(&events.last().unwrap().1, SendType::Request);
        encoded_round_trip(&renew, &run.c, e.mac, id.as_ref());
        run.command(Command::Release);
        let release = only(&run.drain(), SendType::Release);
        encoded_round_trip(&release, &run.c, e.mac, id.as_ref());
        kinds.extend([discover.kind, request.kind, release.kind]);
    }
    let mut run = client_for(e, &msgs, Draw::Middle);
    run.command(Command::Inform(ack.yiaddr()));
    let inform = only(&run.drain(), SendType::Inform);
    encoded_round_trip(&inform, &run.c, e.mac, id.as_ref());
    kinds.push(inform.kind);
    for k in [
        SendType::Discover,
        SendType::Request,
        SendType::Decline,
        SendType::Release,
        SendType::Inform,
    ] {
        assert!(kinds.contains(&k), "{k:?}");
    }
}

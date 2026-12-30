//! The DHCP client engine against the DHCP server engine, over the wire:
//! every message the client sends is encoded to octets and handed to the
//! server's `receive`, and every reply the server writes goes back to the
//! client as octets. One test per RFC 2131 section 4.3 exchange
//! (DHCPDISCOVER, DHCPREQUEST in each form, DHCPDECLINE, DHCPRELEASE,
//! DHCPINFORM), then the RFC's edge cases: relays, the BROADCAST bit,
//! offers held for their client, lease policy, the parameter request
//! order, NAKs, restarts and the configurations the server refuses.

use std::net::Ipv4Addr;
use std::time;

use crate::support;

use fictionet_engine_dhcp::server::{
    Arenas, Authority, Binding, ClassParam, ClientParam, Config, Declined, KeyKind, KeySpan,
    LeaseRequests, LeaseState, Limits, Link, Memory, Offer, Outcome, Param, Place, Pool,
    REPLY_BYTES_MAX, Restored, Server, Span, SubnetParam, Unicast, VendorItems, layout,
};
use fictionet_engine_dhcp::{
    Builder, Codes, Command, Duration, HostContext, Lease, LeaseTime, Output, Phase, ProbeResult,
    Send, SendType,
};
use fictionet_proto_dhcp::dhcp;
use support::*;

const SERVER: Ipv4Addr = ip(192, 0, 2, 1);
const NETWORK: Ipv4Addr = ip(192, 0, 2, 0);
const MASK: u32 = 0xffff_ff00;
const FIRST: Ipv4Addr = ip(192, 0, 2, 10);
const LAST: Ipv4Addr = ip(192, 0, 2, 20);
const RELAY: u32 = ip(198, 51, 100, 1).to_bits();
const REMOTE_SERVER: Ipv4Addr = ip(198, 51, 100, 2);
const HW: [u8; 6] = [2, 0, 0, 0, 0, 7];
const HW2: [u8; 6] = [2, 0, 0, 0, 0, 8];

struct Mem;

impl Memory for Mem {
    type Bindings = Vec<Binding>;
    type Offers = Vec<Offer>;
    type Declined = Vec<Declined>;
    type Places = Vec<Place>;
    type Joined = Vec<u8>;
}

/// The arenas `limits` need on the pools of [`pools`].
fn arenas(limits: Limits) -> Arenas<Mem> {
    let l = layout(&limits, &pools()).expect("the declined rows fit");
    Arenas {
        bindings: vec![Binding::EMPTY; l.bindings],
        offers: vec![Offer::EMPTY; l.offers],
        declined: vec![
            Declined {
                address: Ipv4Addr::UNSPECIFIED,
                at_s: 0
            };
            l.declined
        ],
        places: vec![Place::EMPTY; l.places],
        joined: vec![0; l.joined],
    }
}

const LIMITS: Limits = Limits {
    leases: 8,
    offers: 8,
    declined: 4,
};

/// The values arena of the configurations below: router, DNS servers,
/// domain name, and a vendor class with its option 43.
const VALUES: [u8; 27] = [
    192, 0, 2, 1, // router
    192, 0, 2, 53, 192, 0, 2, 54, // DNS servers
    b'e', b'x', b'.', b'n', b'e', b't', // domain name
    b'v', b'1', // vendor class "v1"
    1, 2, 3, // option 43
    198, 51, 100, 1,
];

const fn span(start: usize, length: usize) -> Span {
    Span { start, length }
}

fn pools() -> [Pool; 2] {
    [
        Pool {
            network: NETWORK.to_bits(),
            mask: MASK,
            server_address: SERVER.to_bits(),
            first: FIRST.to_bits(),
            last: LAST.to_bits(),
            authority: Authority::Extends,
            renewal_time: None,
            rebinding_time: None,
        },
        Pool {
            network: ip(198, 51, 100, 0).to_bits(),
            mask: MASK,
            server_address: REMOTE_SERVER.to_bits(),
            first: ip(198, 51, 100, 10).to_bits(),
            last: ip(198, 51, 100, 20).to_bits(),
            authority: Authority::Extends,
            renewal_time: None,
            rebinding_time: None,
        },
    ]
}

const SUBNET: [SubnetParam; 3] = [
    SubnetParam {
        pool: 0,
        code: 3,
        value: span(0, 4),
    },
    SubnetParam {
        pool: 0,
        code: 6,
        value: span(4, 8),
    },
    SubnetParam {
        pool: 1,
        code: 3,
        value: span(21, 4),
    },
];

const EXPLICIT: [Param; 1] = [Param {
    code: 15,
    value: span(12, 6),
}];

const CLASSES: [ClassParam; 1] = [ClassParam {
    class: span(18, 2),
    code: 43,
    value: span(20, 1),
}];

fn config<'c>(pools: &'c [Pool]) -> Config<'c> {
    Config {
        pools,
        values: &VALUES,
        explicit: &EXPLICIT,
        clients: &[],
        classes: &CLASSES,
        subnets: &SUBNET,
        recognized: Codes::NONE,
        host: HostContext::STANDARD,
        default_lease: Duration::Seconds(3600),
        maximum_lease: Duration::Seconds(7200),
        lease_requests: LeaseRequests::Honored,
        offer_hold_ms: 60_000,
        decline_probation_s: None,
        unicast: Unicast::Impossible,
        boot_server: 0,
        server_name: b"",
        boot_file: b"",
        client_id_bytes_max: 64,
        hardware_clients_max: 4,
        vendor_items: VendorItems::One,
    }
}

/// A server and the buffer its replies go into.
struct Wire<'c> {
    server: Server<'c, Mem>,
    out: Vec<u8>,
}

impl<'c> Wire<'c> {
    fn new(config: &'c Config<'c>) -> Self {
        Wire {
            server: Server::new(
                *config,
                arenas(LIMITS),
                0,
                Restored {
                    bindings: 0,
                    declined: 0,
                },
            )
            .expect("a sound configuration"),
            out: vec![0; REPLY_BYTES_MAX],
        }
    }

    /// The server receives `send` from `run`'s client on interface
    /// `interface`, relayed by `relay` when it is not 0.
    fn deliver(&mut self, run: &Run, send: &Send, interface: Ipv4Addr, relay: u32) -> Outcome {
        let mut bytes = run.encode(send);
        if relay != 0 {
            bytes[24..28].copy_from_slice(&relay.to_be_bytes());
        }
        self.server.receive(&bytes, interface, &mut self.out)
    }

    /// The reply to `send`.
    fn exchange(&mut self, run: &Run, send: &Send, interface: Ipv4Addr, relay: u32) -> Vec<u8> {
        let outcome = self.deliver(run, send, interface, relay);
        self.reply(outcome)
    }

    /// The reply octets of `outcome`.
    fn reply(&self, outcome: Outcome) -> Vec<u8> {
        match outcome {
            Outcome::Reply { length, .. } | Outcome::Commit { length, .. } => {
                self.out[..length].to_vec()
            }
            other => panic!("no reply: {other:?}"),
        }
    }

    /// Both clocks to `moment`.
    fn to(&mut self, run: &mut Run, moment: u64) {
        let elapsed = moment - self.server.now_ms();
        assert!(self.server.tick(elapsed));
        run.to(moment);
    }
}

fn client(hw: [u8; 6]) -> Run {
    let cfg = support::config(hw).request_list(&[1, 3, 6, 15, 51, 58, 59]);
    Run::new(cfg, Draw::Middle)
}

fn config_for(hw: [u8; 6]) -> Builder<'static> {
    support::config(hw)
}

/// The value of option `code` in a reply.
fn reply_option(bytes: &[u8], code: u8) -> Option<Vec<u8>> {
    let m = dhcp::decode(bytes).expect("the reply decodes");
    let mut out = vec![0; 1024];
    match dhcp::option(bytes, m.overload, code, &mut out) {
        dhcp::Value::Held(n) => Some(out[..n].to_vec()),
        _ => None,
    }
}

fn header(bytes: &[u8]) -> dhcp::Header {
    dhcp::decode(bytes).expect("the reply decodes").header
}

/// The address a reply gives.
fn yiaddr(bytes: &[u8]) -> Ipv4Addr {
    Ipv4Addr::from_bits(header(bytes).yiaddr)
}

fn kind(bytes: &[u8]) -> dhcp::MessageType {
    dhcp::decode(bytes).expect("the reply decodes").kind
}

/// DISCOVER, OFFER, REQUEST, ACK, the address check: the client bound.
fn dora(wire: &mut Wire<'_>, run: &mut Run) -> (Ipv4Addr, Vec<u8>) {
    let discover = run.discover();
    let offered = wire.deliver(run, &discover, SERVER, 0);
    let offer = wire.reply(offered);
    assert_eq!(kind(&offer), dhcp::MessageType::Offer);
    let address = yiaddr(&offer);
    run.receive(offer);
    let request = only(&run.drain(), SendType::Request);
    select_shape(&request, SERVER, address);
    let acked = wire.deliver(run, &request, SERVER, 0);
    let Outcome::Commit { row, .. } = acked else {
        panic!("a commit expected: {acked:?}");
    };
    assert_eq!(wire.server.bindings()[row].address, address);
    let ack = wire.reply(acked);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    run.receive(ack.clone());
    run.clear(address);
    (address, ack)
}

#[test]
fn discover_offer_request_ack() {
    // RFC 2131 section 3.1 steps 1 to 5, through both engines.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = client(HW);
    let (address, ack) = dora(&mut wire, &mut run);
    assert_eq!(address, FIRST);
    assert_eq!(run.c.phase(), Phase::Bound);
    // Section 4.3.1: the requested parameters, from the subnet and the
    // explicit defaults; the lease and its timers (section 4.4.5).
    assert_eq!(reply_option(&ack, 3), Some(vec![192, 0, 2, 1]));
    assert_eq!(reply_option(&ack, 6), Some(VALUES[4..12].to_vec()));
    assert_eq!(reply_option(&ack, 15), Some(b"ex.net".to_vec()));
    assert_eq!(reply_option(&ack, 51), Some(3600u32.to_be_bytes().to_vec()));
    // The client requested T1 and T2, and no rule selects a value for
    // them: section 4.3.1, "The server MUST NOT return a value".
    assert_eq!(reply_option(&ack, 58), None);
    assert_eq!(reply_option(&ack, 59), None);
    assert_eq!(reply_option(&ack, 54), Some(SERVER.octets().to_vec()));
    let b = wire.server.bindings()[0];
    assert_eq!(b.state, LeaseState::Live);
    assert_eq!(b.expires_s, Some(3600));
    // Section 4.3.2 SELECTING ACK: 'ciaddr' 0, the address in 'yiaddr'.
    assert_eq!(header(&ack).ciaddr, 0);
    assert_eq!(yiaddr(&ack), address);
}

#[test]
fn timers_go_out_when_not_requested() {
    // RFC 2131 section 4.4.5: T1 about half the lease, T2 about seven
    // eighths, T1 before T2 before the lease ends.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (_, ack) = dora(&mut wire, &mut run);
    let t1 = u32::from_be_bytes(reply_option(&ack, 58).unwrap().try_into().unwrap());
    let t2 = u32::from_be_bytes(reply_option(&ack, 59).unwrap().try_into().unwrap());
    assert!((1800..1800 + 3600 / 16).contains(&t1), "{t1}");
    assert!((3150..3150 + 3600 / 16).contains(&t2), "{t2}");
    assert!(t1 < t2 && t2 < 3600);
}

#[test]
fn renewing_and_rebinding_extend_the_lease() {
    // RFC 2131 section 4.3.2: RENEWING (unicast) and REBINDING (broadcast)
    // DHCPREQUESTs with 'ciaddr' and no server identifier get a DHCPACK
    // with 'ciaddr' copied; the binding's expiry moves.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (address, ack) = dora(&mut wire, &mut run);
    let t1 = u64::from(u32::from_be_bytes(
        reply_option(&ack, 58).unwrap().try_into().unwrap(),
    ));
    // The client's T1: renew.
    let horizon = run.now() + t1 * 1000 + 1000;
    let events = run.until(horizon, |o| !sends(o).is_empty());
    let (moment, outputs) = events.last().unwrap();
    let renew = only(outputs, SendType::Request);
    renew_shape(&renew, address, SERVER);
    assert!(wire.server.tick(*moment - wire.server.now_ms()));
    let renewed = wire.deliver(&run, &renew, SERVER, 0);
    let reply = wire.reply(renewed);
    assert_eq!(kind(&reply), dhcp::MessageType::Ack);
    assert_eq!(header(&reply).ciaddr, address.to_bits());
    let now_s = wire.server.now_ms() / 1000;
    assert_eq!(wire.server.bindings()[0].expires_s, Some(now_s + 3600));
    run.receive(reply);
    assert_eq!(run.c.phase(), Phase::Bound);
    // Rebinding: the same request broadcast, answered the same way.
    let mut rebind = renew;
    rebind.destination = Ipv4Addr::BROADCAST;
    rebind.link_broadcast = true;
    let rebound = wire.deliver(&run, &rebind, SERVER, 0);
    assert!(matches!(rebound, Outcome::Commit { .. }));
}

#[test]
fn a_renewal_without_authority_keeps_the_expiry() {
    // RFC 2131 section 4.3.2: "A DHCP server MAY extend a client's lease
    // only if it has local administrative authority to do so."
    let mut pools = pools();
    pools[0].authority = Authority::Defers;
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (address, _) = dora(&mut wire, &mut run);
    let expires = wire.server.bindings()[0].expires_s;
    wire.to(&mut run, 100_000);
    run.command(Command::RenewEarly);
    let renew = only(&run.drain(), SendType::Request);
    renew_shape(&renew, address, SERVER);
    let reply = wire.exchange(&run, &renew, SERVER, 0);
    assert_eq!(kind(&reply), dhcp::MessageType::Ack);
    assert_eq!(wire.server.bindings()[0].expires_s, expires);
    assert_eq!(
        reply_option(&reply, 51),
        Some((3600u32 - 100).to_be_bytes().to_vec())
    );
}

#[test]
fn init_reboot_ack_nak_and_silence() {
    // RFC 2131 section 4.3.2 INIT-REBOOT: the remembered address on the
    // right subnet is acknowledged; a wrong address the server knows is
    // NAKed; a client the server has no record of gets no reply ("it MUST
    // remain silent").
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut first = Run::new(config_for(HW), Draw::Middle);
    let (address, ack) = dora(&mut wire, &mut first);
    // A rebooting client asks for its address.
    let mut reboot = Run::new(config_for(HW), Draw::Middle);
    let saved = saved_lease(&ack, address);
    reboot.command(Command::Boot(Some(saved)));
    let request = first_send(&mut reboot);
    assert_eq!(request.kind, SendType::Request);
    assert_eq!(request.requested_ip, Some(address));
    assert_eq!(request.server_id, None);
    let reply = wire.exchange(&reboot, &request, SERVER, 0);
    assert_eq!(kind(&reply), dhcp::MessageType::Ack);
    // The same client asking for another address of the subnet: NAK.
    let mut wrong = request;
    wrong.requested_ip = Some(Ipv4Addr::from_bits(address.to_bits() + 1));
    let nak = wire.exchange(&reboot, &wrong, SERVER, 0);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    // Table 3: a DHCPNAK has no address, no lease and no boot fields.
    assert_eq!(yiaddr(&nak), Ipv4Addr::UNSPECIFIED);
    assert_eq!(reply_option(&nak, 51), None);
    assert_eq!(reply_option(&nak, 56), Some(b"NAK".to_vec()));
    // Section 4.1: a local DHCPNAK is broadcast.
    let Outcome::Reply { dest, .. } = wire.deliver(&reboot, &wrong, SERVER, 0) else {
        panic!("a NAK expected");
    };
    assert_eq!(
        (dest.destination, dest.port, dest.link),
        (Ipv4Addr::BROADCAST, 68, Link::Broadcast)
    );
    // An address off the subnet: NAK, even for a client unknown here.
    let mut stranger = Run::new(config_for(HW2), Draw::Middle);
    let mut off = request;
    off.requested_ip = Some(ip(10, 0, 0, 5));
    let nak = wire.exchange(&stranger, &off, SERVER, 0);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    // A client unknown here on the right subnet: silence.
    stranger.command(Command::Boot(Some(saved_lease(&ack, address))));
    let unknown = first_send(&mut stranger);
    assert_eq!(
        wire.deliver(&stranger, &unknown, SERVER, 0),
        Outcome::Silent
    );
}

/// The lease a client keeps from `ack` of `address` at time 0.
fn saved_lease(ack: &[u8], address: Ipv4Addr) -> Lease<Buf> {
    let received = fictionet_engine_dhcp::Received::new(Buf::from(ack.to_vec())).unwrap();
    Lease {
        configuration: fictionet_engine_dhcp::Configuration {
            address,
            source: Some(received),
            vendor: false,
            covered: Codes::NONE,
            broadcast: None,
        },
        server: SERVER,
        origin: 0,
        t1: Some(1_800_000),
        t2: Some(3_150_000),
        expires: Some(3_600_000),
    }
}

/// The first message a client sends, waiting out any start delay.
fn first_send(run: &mut Run) -> Send {
    let outputs = run.drain();
    if let Some(s) = sends(&outputs).first() {
        return *s;
    }
    let events = run.until(run.now() + 20_000, |o| !sends(o).is_empty());
    sends(&events.last().unwrap().1)[0]
}

#[test]
fn decline_marks_the_address_and_the_next_offer_moves_on() {
    // RFC 2131 section 4.3.3: the server "MUST mark the network address as
    // not available"; the client, after its check finds the address in
    // use (section 4.4.1), declines and starts again.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    let address = yiaddr(&offer);
    run.receive(offer);
    let request = only(&run.drain(), SendType::Request);
    let ack = wire.exchange(&run, &request, SERVER, 0);
    run.receive(ack);
    let _ = run.drain();
    run.probe(address, ProbeResult::InUse);
    let decline = only(&run.drain(), SendType::Decline);
    assert_eq!(decline.requested_ip, Some(address));
    assert_eq!(decline.server_id, Some(SERVER));
    let outcome = wire.deliver(&run, &decline, SERVER, 0);
    assert_eq!(outcome, Outcome::Declined { address });
    assert_eq!(wire.server.declined()[0].address, address);
    assert_eq!(wire.server.bindings()[0].state, LeaseState::Released);
    // The client's next DHCPDISCOVER gets another address.
    let events = run.until(run.now() + 30_000, discovered);
    let again = only(&events.last().unwrap().1, SendType::Discover);
    let now = run.now();
    wire.to(&mut run, now);
    let next = wire.exchange(&run, &again, SERVER, 0);
    assert_ne!(yiaddr(&next), address);
}

#[test]
fn release_frees_the_address_and_keeps_the_record() {
    // RFC 2131 section 4.3.4: the address is no longer allocated; the
    // record is kept, so the same client gets its previous address back
    // (section 4.3.1) while another client may have it.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (address, _) = dora(&mut wire, &mut run);
    run.command(Command::Release);
    let release = only(&run.drain(), SendType::Release);
    assert_eq!(release.ciaddr, address);
    let outcome = wire.deliver(&run, &release, SERVER, 0);
    assert_eq!(outcome, Outcome::Released { address });
    assert_eq!(wire.server.bindings()[0].state, LeaseState::Released);
    // The same client: its previous address.
    let mut back = Run::new(config_for(HW), Draw::Middle);
    let discover = back.discover();
    let offer = wire.exchange(&back, &discover, SERVER, 0);
    assert_eq!(yiaddr(&offer), address);
}

#[test]
fn inform_gets_parameters_and_no_lease() {
    // RFC 2131 sections 3.4 and 4.3.5: a DHCPACK sent directly to
    // 'ciaddr', with the client's parameters, no lease time, and no
    // 'yiaddr'.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = client(HW);
    let address = ip(192, 0, 2, 99);
    run.command(Command::Inform(address));
    let inform = first_send(&mut run);
    assert_eq!(inform.kind, SendType::Inform);
    let outcome = wire.deliver(&run, &inform, SERVER, 0);
    let Outcome::Reply { dest, .. } = outcome else {
        panic!("a reply expected: {outcome:?}");
    };
    assert_eq!((dest.destination, dest.port), (address, 68));
    let ack = wire.reply(outcome);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(yiaddr(&ack), Ipv4Addr::UNSPECIFIED);
    assert_eq!(reply_option(&ack, 51), None);
    assert_eq!(reply_option(&ack, 58), None);
    assert_eq!(reply_option(&ack, 3), Some(vec![192, 0, 2, 1]));
    assert!(wire.server.bindings().is_empty());
    run.receive(ack);
    assert!(run.drain().iter().any(|o| matches!(o, Output::Notice(_))));
}

#[test]
fn a_relayed_exchange_goes_through_the_relay() {
    // RFC 2131 sections 4.1 and 4.3.1: 'giaddr' picks the pool, and every
    // reply goes to the relay's server port; a relayed DHCPNAK sets the
    // BROADCAST bit (section 4.3.2).
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let discover = run.discover();
    let outcome = wire.deliver(&run, &discover, SERVER, RELAY);
    let Outcome::Reply { dest, .. } = outcome else {
        panic!("an offer expected");
    };
    assert_eq!(
        (dest.destination, dest.port),
        (Ipv4Addr::from_bits(RELAY), 67)
    );
    assert_eq!(dest.source, REMOTE_SERVER);
    let offer = wire.reply(outcome);
    assert_eq!(header(&offer).giaddr, RELAY);
    assert_eq!(yiaddr(&offer), ip(198, 51, 100, 10));
    assert_eq!(
        reply_option(&offer, 54),
        Some(REMOTE_SERVER.octets().to_vec())
    );
    let mut bad = discover;
    bad.kind = SendType::Request;
    bad.server_id = Some(REMOTE_SERVER);
    bad.requested_ip = Some(ip(198, 51, 100, 250));
    let nak = wire.exchange(&run, &bad, SERVER, RELAY);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    assert!(header(&nak).broadcast());
}

#[test]
fn replies_follow_the_broadcast_bit_and_unicast_capability() {
    // RFC 2131 section 4.1.
    let pools = pools();
    let mut cfg = config(&pools);
    cfg.unicast = Unicast::Possible;
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let mut discover = run.discover();
    discover.broadcast = false;
    let Outcome::Reply { dest, .. } = wire.deliver(&run, &discover, SERVER, 0) else {
        panic!("an offer expected");
    };
    let mut hw = [0; 16];
    hw[..6].copy_from_slice(&HW);
    assert_eq!(dest.destination, FIRST);
    assert_eq!(
        dest.link,
        Link::Hardware {
            length: 6,
            address: hw
        }
    );
    discover.broadcast = true;
    let Outcome::Reply { dest, .. } = wire.deliver(&run, &discover, SERVER, 0) else {
        panic!("an offer expected");
    };
    assert_eq!(
        (dest.destination, dest.link),
        (Ipv4Addr::BROADCAST, Link::Broadcast)
    );
}

#[test]
fn an_offered_address_is_held_for_its_client() {
    // RFC 2131 sections 4.3.1 and 4.3.2: "servers SHOULD NOT reuse offered
    // addresses"; the hold ends with its timeout.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut a = Run::new(config_for(HW), Draw::Middle);
    let mut b = Run::new(config_for(HW2), Draw::Middle);
    let da = a.discover();
    let db = b.discover();
    let oa = wire.exchange(&a, &da, SERVER, 0);
    let ob = wire.exchange(&b, &db, SERVER, 0);
    assert_ne!(yiaddr(&oa), yiaddr(&ob));
    assert_eq!(wire.server.offers().len(), 2);
    assert!(wire.server.tick(60_000));
    assert!(wire.server.offers().is_empty());
}

#[test]
fn an_address_taken_by_another_client_is_naked() {
    // RFC 2131 section 3.1 step 4 and section 1.6: one address, one client.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut a = Run::new(config_for(HW), Draw::Middle);
    let (address, _) = dora(&mut wire, &mut a);
    let mut b = Run::new(config_for(HW2), Draw::Middle);
    let mut request = b.discover();
    request.kind = SendType::Request;
    request.server_id = Some(SERVER);
    request.requested_ip = Some(address);
    let nak = wire.exchange(&b, &request, SERVER, 0);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    // A DHCPREQUEST naming another server: silence (section 3.1 step 4).
    request.server_id = Some(ip(192, 0, 2, 250));
    assert_eq!(wire.deliver(&b, &request, SERVER, 0), Outcome::Silent);
}

#[test]
fn lease_policy() {
    // RFC 2131 section 4.3.1: the asked lease within the maximum, the
    // default when none or zero is asked for.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    for (asked, given) in [
        (Some(60), 60),
        (Some(100_000), 7200),
        (Some(0), 3600),
        (None, 3600),
    ] {
        let cc = match asked {
            Some(seconds) => {
                config_for(HW).requested_lease(LeaseTime::Ends(time::Duration::from_secs(seconds)))
            }
            None => config_for(HW),
        };
        let mut run = Run::new(cc, Draw::Middle);
        let discover = run.discover();
        let offer = wire.exchange(&run, &discover, SERVER, 0);
        let lease = u32::from_be_bytes(reply_option(&offer, 51).unwrap().try_into().unwrap());
        assert_eq!(lease, given, "{asked:?}");
    }
}

#[test]
fn requested_options_come_in_the_clients_order() {
    // RFC 2132 section 9.8: "MUST try to insert the requested options in
    // the order requested by the client"; section 3.3: the subnet mask
    // before the router.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let cc = config_for(HW).request_list(&[15, 6, 3]);
    let mut run = Run::new(cc, Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    let codes = option_codes(&offer);
    let pos = |c: u8| codes.iter().position(|x| *x == c).unwrap();
    assert!(pos(15) < pos(6) && pos(6) < pos(3), "{codes:?}");
}

/// The option codes of a message, in order.
fn option_codes(bytes: &[u8]) -> Vec<u8> {
    let mut codes = Vec::new();
    let mut at = 240;
    while at < bytes.len() {
        let c = bytes[at];
        if c == 255 {
            break;
        }
        if c == 0 {
            at += 1;
            continue;
        }
        codes.push(c);
        at += 2 + bytes[at + 1] as usize;
    }
    codes
}

#[test]
fn class_and_client_parameters() {
    // RFC 2131 section 4.3.1: the client's class parameters by an exact
    // match of its vendor class; a client's own parameters first.
    let pools = pools();
    let mut cfg = config(&pools);
    let clients = [ClientParam {
        pool: 0,
        key: KeySpan {
            kind: KeyKind::Hardware,
            htype: 1,
            octets: span(0, 0),
        },
        code: 3,
        value: span(4, 4),
    }];
    let mut values = VALUES.to_vec();
    let key_at = values.len();
    values.extend_from_slice(&HW);
    let clients = [ClientParam {
        key: KeySpan {
            octets: span(key_at, 6),
            ..clients[0].key
        },
        ..clients[0]
    }];
    cfg.values = &values;
    cfg.clients = &clients;
    let mut wire = Wire::new(&cfg);
    let cc = config_for(HW).vendor_class(b"v1");
    let mut run = Run::new(cc, Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    assert_eq!(reply_option(&offer, 3), Some(vec![192, 0, 2, 53]));
    // Option 43 is not requested: it comes from the class (section 4.3.1,
    // "Any parameters specific to this client's class").
    assert_eq!(reply_option(&offer, 43), Some(vec![1]));
    let mut other = Run::new(config_for(HW2), Draw::Middle);
    let d2 = other.discover();
    let o2 = wire.exchange(&other, &d2, SERVER, 0);
    assert_eq!(reply_option(&o2, 3), Some(vec![192, 0, 2, 1]));
    assert_eq!(reply_option(&o2, 43), None);
}

#[test]
fn vendor_information_rules() {
    // RFC 2132 section 9.13: "Servers that respond SHOULD only use option
    // 43 to return the vendor-specific information to the client", so a
    // class row in a code RFC 2132 gives no meaning is refused. Section
    // 8.4: with several items in option 43, every option 43 value is
    // encapsulated vendor-specific options, with no magic cookie.
    let pools = pools();
    let fresh = Restored {
        bindings: 0,
        declined: 0,
    };
    let accepts = |cfg: Config<'_>| Server::<Mem>::new(cfg, arenas(LIMITS), 0, fresh).is_some();
    let mut values = VALUES.to_vec();
    let items_at = values.len();
    // Option 1 of one octet, then 'end': encapsulated.
    values.extend_from_slice(&[1, 1, 7, 255]);
    let cookie_at = values.len();
    values.extend_from_slice(&[99, 130, 83, 99, 1, 1, 7]);
    let row = |code: u8, value: Span| ClassParam {
        class: span(18, 2),
        code,
        value,
    };
    let with_classes = |classes: &[ClassParam], items: VendorItems| -> bool {
        let mut cfg = config(&pools);
        cfg.values = &values;
        cfg.classes = classes;
        cfg.vendor_items = items;
        accepts(cfg)
    };
    // The test configuration's option 43 value [1]: option 1 with no length
    // octet runs past the value.
    assert!(with_classes(&CLASSES, VendorItems::One));
    assert!(!with_classes(&CLASSES, VendorItems::Several));
    let items = [row(43, span(items_at, 4))];
    assert!(with_classes(&items, VendorItems::Several));
    assert!(!with_classes(
        &[row(43, span(cookie_at, 7))],
        VendorItems::Several
    ));
    assert!(with_classes(
        &[row(43, span(cookie_at, 7))],
        VendorItems::One
    ));
    // Codes RFC 2132 does not define (62, 100) are refused in class rows; a
    // site-specific code (section 2: 128 to 254) is defined.
    assert!(!with_classes(&[row(100, span(20, 1))], VendorItems::One));
    assert!(!with_classes(&[row(62, span(20, 1))], VendorItems::One));
    assert!(with_classes(&[row(200, span(20, 1))], VendorItems::One));
    // An explicit option 43 value is held to section 8.4 too.
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &[];
    let explicit = [Param {
        code: 43,
        value: span(20, 1),
    }];
    cfg.explicit = &explicit;
    assert!(accepts(cfg));
    cfg.vendor_items = VendorItems::Several;
    assert!(!accepts(cfg));
    // A client of the class gets the encapsulated value.
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &items;
    cfg.vendor_items = VendorItems::Several;
    let mut wire = Wire::new(&cfg);
    let cc = config_for(HW).vendor_class(b"v1");
    let mut run = Run::new(cc, Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    assert_eq!(reply_option(&offer, 43), Some(vec![1, 1, 7, 255]));
    // A stored binding whose option 43 value is not encapsulated is not
    // restored under several items.
    let one = config(&pools);
    let mut wire = Wire::new(&one);
    let cc = config_for(HW).vendor_class(b"v1");
    let mut run = Run::new(cc, Draw::Middle);
    dora(&mut wire, &mut run);
    let stored = wire.server.bindings().to_vec();
    let restart = |cfg: Config<'_>| {
        let mut a = arenas(LIMITS);
        a.bindings[..stored.len()].copy_from_slice(&stored);
        Server::<Mem>::new(
            cfg,
            a,
            0,
            Restored {
                bindings: stored.len(),
                declined: 0,
            },
        )
        .is_some()
    };
    assert!(restart(one));
    assert!(!restart(cfg));
}

#[test]
fn restart_keeps_the_leases() {
    // RFC 2131 section 3.1: the binding is committed to persistent
    // storage; a server restarted from it acknowledges the client's renewal.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (address, _) = dora(&mut wire, &mut run);
    let stored = wire.server.bindings().to_vec();
    let mut a = arenas(LIMITS);
    a.bindings[..stored.len()].copy_from_slice(&stored);
    let restarted = Server::new(
        cfg,
        a,
        10_000,
        Restored {
            bindings: stored.len(),
            declined: 0,
        },
    );
    let mut wire = Wire {
        server: restarted.expect("the stored rows are sound"),
        out: vec![0; REPLY_BYTES_MAX],
    };
    run.to(10_000);
    run.command(Command::RenewEarly);
    let renew = only(&run.drain(), SendType::Request);
    let reply = wire.exchange(&run, &renew, SERVER, 0);
    assert_eq!(yiaddr(&reply), address);
    // A duplicate client in the stored rows is refused.
    let mut a = arenas(LIMITS);
    a.bindings[0] = stored[0];
    a.bindings[1] = stored[0];
    assert!(
        Server::new(
            cfg,
            a,
            0,
            Restored {
                bindings: 2,
                declined: 0
            }
        )
        .is_none()
    );
}

#[test]
fn unsound_configurations_are_refused() {
    let good = pools();
    let make = |pools: &[Pool]| -> bool {
        let cfg = config(pools);
        Server::<Mem>::new(
            cfg,
            arenas(LIMITS),
            0,
            Restored {
                bindings: 0,
                declined: 0,
            },
        )
        .is_some()
    };
    assert!(make(&good));
    // Overlapping subnets.
    let mut overlap = good;
    overlap[1].network = NETWORK.to_bits();
    overlap[1].server_address = SERVER.to_bits();
    overlap[1].first = FIRST.to_bits();
    overlap[1].last = LAST.to_bits();
    assert!(!make(&overlap));
    // The subnet's broadcast address in the pool (RFC 1122 section
    // 3.2.1.3).
    let mut broadcast = good;
    broadcast[0].last = ip(192, 0, 2, 255).to_bits();
    assert!(!make(&broadcast));
    // A server address no host may have (RFC 1122 section 3.2.1.3), and
    // one a pool leases (RFC 2131 section 1.6). A server address off the
    // pool's subnet is the server's address for a relayed subnet (RFC 2131
    // section 4.1), and is taken.
    let mut loopback = good;
    loopback[0].server_address = ip(127, 0, 0, 1).to_bits();
    assert!(!make(&loopback));
    let mut leased = good;
    leased[1].server_address = FIRST.to_bits();
    assert!(!make(&leased));
    let mut off = good;
    off[1].server_address = SERVER.to_bits();
    assert!(make(&off));
    // A zero default lease, and options that do not fit 576 octets.
    let mut cfg = config(&good);
    cfg.default_lease = Duration::Seconds(0);
    assert!(
        Server::<Mem>::new(
            cfg,
            arenas(LIMITS),
            0,
            Restored {
                bindings: 0,
                declined: 0
            }
        )
        .is_none()
    );
    let explicit = [
        Param {
            code: 66,
            value: span(0, 255),
        },
        Param {
            code: 67,
            value: span(0, 255),
        },
    ];
    let text = [b'a'; 255];
    let mut cfg = config(&good);
    cfg.values = &text;
    cfg.explicit = &explicit;
    assert!(
        Server::<Mem>::new(
            cfg,
            arenas(LIMITS),
            0,
            Restored {
                bindings: 0,
                declined: 0
            }
        )
        .is_none()
    );
}

#[test]
fn probation_lets_a_declined_address_go() {
    // RFC 2131 section 4.3.3, `declineProbation`.
    let pools = pools();
    let mut cfg = config(&pools);
    cfg.decline_probation_s = Some(600);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    // The client declines the address it was offered (section 3.1 step 4:
    // the client and the address identify the lease).
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    assert_eq!(yiaddr(&offer), FIRST);
    let mut decline = discover;
    decline.kind = SendType::Decline;
    decline.server_id = Some(SERVER);
    decline.requested_ip = Some(FIRST);
    assert_eq!(
        wire.deliver(&run, &decline, SERVER, 0),
        Outcome::Declined { address: FIRST }
    );
    assert!(wire.server.tick(599_000));
    assert_eq!(wire.server.declined().len(), 1);
    assert!(wire.server.tick(1_000));
    assert!(wire.server.declined().is_empty());
}

#[test]
fn malformed_requests_are_refused_or_ignored() {
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    // Not a DHCP message.
    assert_eq!(
        wire.server.receive(&[0; 100], SERVER, &mut wire.out),
        Outcome::Refused
    );
    // A reply buffer too short.
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let discover = run.discover();
    let bytes = run.encode(&discover);
    let mut short = [0; 100];
    assert_eq!(
        wire.server.receive(&bytes, SERVER, &mut short),
        Outcome::Refused
    );
    // A DHCPDISCOVER from a subnet the server has no pool on: silence.
    assert_eq!(
        wire.server.receive(&bytes, ip(10, 9, 9, 9), &mut wire.out),
        Outcome::Silent
    );
    // A DHCPREQUEST with no form (no server identifier, no requested
    // address, no 'ciaddr'): silence.
    let mut none = discover;
    none.kind = SendType::Request;
    assert_eq!(wire.deliver(&run, &none, SERVER, 0), Outcome::Silent);
}

#[test]
fn timers_sent_always_come_in_order() {
    // RFC 2131 section 4.4.5: "T1 MUST be earlier than T2". With T1 = 90 s
    // and T2 = 95 s configured on a 100 s lease and a client that requests
    // T2 only (so no value may go out for it, section 4.3.1), T1 = 90 s
    // alone would come after the client's default T2 of 87.5 s. The server
    // "SHOULD return T1": half the lease goes out instead.
    let mut pools = pools();
    pools[0].renewal_time = Some(Duration::Seconds(90));
    pools[0].rebinding_time = Some(Duration::Seconds(95));
    let mut cfg = config(&pools);
    cfg.default_lease = Duration::Seconds(100);
    let mut wire = Wire::new(&cfg);
    let cc = config_for(HW).request_list(&[1, 3, 59]);
    let mut run = Run::new(cc, Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    assert_eq!(reply_option(&offer, 58), Some(50u32.to_be_bytes().to_vec()));
    assert_eq!(reply_option(&offer, 59), None);
    // Not requested: both go out, in order.
    let mut run = Run::new(config_for(HW2), Draw::Middle);
    let discover = run.discover();
    let offer = wire.exchange(&run, &discover, SERVER, 0);
    assert_eq!(reply_option(&offer, 58), Some(90u32.to_be_bytes().to_vec()));
    assert_eq!(reply_option(&offer, 59), Some(95u32.to_be_bytes().to_vec()));
}

#[test]
fn short_and_infinite_leases_carry_the_timers_they_can() {
    // RFC 2131 section 4.4.5: "The server SHOULD return T1 and T2", and "T1
    // MUST be earlier than T2, which, in turn, MUST be earlier than the
    // time at which the client's lease will expire". A 1 s lease has room
    // for T1 alone (before the client's default T2 of 0.875 s), a 2 s lease
    // for both; an infinite lease takes infinite timers.
    let pools = pools();
    let mut cfg = config(&pools);
    cfg.maximum_lease = Duration::Infinity;
    let mut wire = Wire::new(&cfg);
    let word = |v: u32| Some(v.to_be_bytes().to_vec());
    let ends = |seconds| LeaseTime::Ends(time::Duration::from_secs(seconds));
    for (asked, t1, t2) in [
        (ends(1), word(0), None),
        (ends(2), word(0), word(1)),
        (ends(3), word(1), word(2)),
        (LeaseTime::NoEnd, word(u32::MAX), word(u32::MAX)),
    ] {
        let cc = config_for(HW).requested_lease(asked);
        let mut run = Run::new(cc, Draw::Middle);
        let discover = run.discover();
        let offer = wire.exchange(&run, &discover, SERVER, 0);
        assert_eq!(reply_option(&offer, 58), t1, "{asked:?}");
        assert_eq!(reply_option(&offer, 59), t2, "{asked:?}");
    }
}

/// A client's DHCPOFFER, and the DHCPREQUEST it answers it with.
fn offered(wire: &mut Wire<'_>, run: &mut Run) -> (Vec<u8>, Send) {
    let discover = run.discover();
    let offer = wire.exchange(run, &discover, SERVER, 0);
    run.receive(offer.clone());
    let request = only(&run.drain(), SendType::Request);
    (offer, request)
}

/// Drop the request or the reply, then let the client's retry timer fire.
fn retry_selection(lost_ack: bool, hold_ms: u64, new_xid: bool) {
    let pools = pools();
    let mut cfg = config(&pools);
    cfg.offer_hold_ms = hold_ms;
    let mut wire = Wire::new(&cfg);
    let settings = config_for(HW)
        .sequential_identifiers(true)
        .new_identifier_on_retry(new_xid);
    let mut run = Run::new(settings, Draw::Middle);
    let (offer, first) = offered(&mut wire, &mut run);
    let address = yiaddr(&offer);
    if lost_ack {
        let lost = wire.exchange(&run, &first, SERVER, 0);
        assert_eq!(kind(&lost), dhcp::MessageType::Ack);
        assert_eq!(wire.server.bindings()[0].expires_s, Some(3600));
    }
    let retry = only(&run.at(run.now() + 4000), SendType::Request);
    assert_eq!(retry.xid != first.xid, new_xid);
    assert!(wire.server.tick(4000));
    let ack = wire.exchange(&run, &retry, SERVER, 0);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(header(&ack).xid, retry.xid);
    assert_eq!(yiaddr(&ack), address);
    assert_eq!(wire.server.bindings().len(), 1);
    let end: u32 = if lost_ack { 3600 } else { 3604 };
    assert_eq!(wire.server.bindings()[0].expires_s, Some(u64::from(end)));
    assert_eq!(
        reply_option(&ack, 51),
        Some((end - 4).to_be_bytes().to_vec())
    );
    run.receive(ack);
    run.clear(address);
}

#[test]
fn selecting_retry_after_losing_the_ack() {
    retry_selection(true, 60_000, true);
}

#[test]
fn selecting_retry_after_losing_the_request() {
    retry_selection(false, 60_000, true);
}

#[test]
fn selecting_retry_after_the_hold_ends() {
    retry_selection(true, 2000, false);
    retry_selection(true, 2000, true);
}

#[test]
fn selecting_requires_the_clients_offer_or_live_lease() {
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut run = Run::new(config_for(HW), Draw::Middle);
    let (offer, request) = offered(&mut wire, &mut run);
    let address = yiaddr(&offer);
    let other = Run::new(config_for(HW2), Draw::Middle);
    assert_eq!(
        kind(&wire.exchange(&other, &request, SERVER, 0)),
        dhcp::MessageType::Nak
    );
    let mut elsewhere = request;
    elsewhere.requested_ip = Some(Ipv4Addr::from_bits(address.to_bits() + 1));
    assert_eq!(
        kind(&wire.exchange(&run, &elsewhere, SERVER, 0)),
        dhcp::MessageType::Nak
    );
    let ack = wire.exchange(&run, &request, SERVER, 0);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(yiaddr(&ack), address);
    assert_eq!(reply_option(&ack, 51), reply_option(&offer, 51));
    assert_eq!(reply_option(&ack, 58), reply_option(&offer, 58));
    assert_eq!(reply_option(&ack, 59), reply_option(&offer, 59));
    // A retransmitted request is acknowledged again while the offer is
    // held.
    let again = wire.exchange(&run, &request, SERVER, 0);
    assert_eq!(kind(&again), dhcp::MessageType::Ack);
    assert!(wire.server.tick(60_000));
    assert!(wire.server.offers().is_empty());
    assert_eq!(
        kind(&wire.exchange(&run, &request, SERVER, 0)),
        dhcp::MessageType::Ack
    );
    assert_eq!(
        kind(&wire.exchange(&other, &request, SERVER, 0)),
        dhcp::MessageType::Nak
    );
    assert_eq!(
        kind(&wire.exchange(&run, &elsewhere, SERVER, 0)),
        dhcp::MessageType::Nak
    );
    assert!(wire.server.tick(3_540_000));
    assert_eq!(
        kind(&wire.exchange(&run, &request, SERVER, 0)),
        dhcp::MessageType::Nak
    );
}

fn vendor_classes() -> (Vec<u8>, [ClassParam; 2]) {
    let mut values = VALUES.to_vec();
    let v2 = values.len();
    values.extend_from_slice(b"v2");
    values.push(2);
    let classes = [
        CLASSES[0],
        ClassParam {
            class: span(v2, 2),
            code: 43,
            value: span(v2 + 2, 1),
        },
    ];
    (values, classes)
}

#[test]
fn selecting_retry_answers_the_latest_offer_even_when_an_older_xid_matches() {
    let pools = pools();
    let (values, classes) = vendor_classes();
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &classes;
    let mut wire = Wire::new(&cfg);
    // An older offer can have the identifier that a later retry uses.
    let mut old = Run::new(config_for(HW).vendor_class(b"v1"), Draw::Middle);
    let mut discover = old.discover();
    discover.xid = discover.xid.wrapping_add(1);
    let earlier = wire.exchange(&old, &discover, SERVER, 0);
    assert_eq!(reply_option(&earlier, 43), Some(vec![1]));
    let mut current = Run::new(
        config_for(HW)
            .vendor_class(b"v2")
            .sequential_identifiers(true)
            .new_identifier_on_retry(true),
        Draw::Middle,
    );
    let (latest, first) = offered(&mut wire, &mut current);
    assert_eq!(reply_option(&latest, 43), Some(vec![2]));
    assert_ne!(first.xid, discover.xid);
    let retry = only(&current.at(current.now() + 4000), SendType::Request);
    assert!(wire.server.tick(4000));
    assert_eq!(retry.xid, discover.xid);
    let ack = wire.exchange(&current, &retry, SERVER, 0);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(reply_option(&ack, 43), Some(vec![2]));
}

#[test]
fn a_delayed_discovery_can_use_the_identifier_of_a_live_leases_retry() {
    let pools = pools();
    let (values, classes) = vendor_classes();
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &classes;
    cfg.offer_hold_ms = 2000;
    for change in [false, true] {
        let mut wire = Wire::new(&cfg);
        let settings = config_for(HW).request_list(&[1, 3, 6, 43]);
        // A discovery from an earlier boot is still in flight.
        let mut old = Run::new(settings.clone().vendor_class(b"v2"), Draw::Middle);
        let mut delayed = old.discover();
        if change {
            delayed.xid = delayed.xid.wrapping_add(1);
        }
        let mut run = Run::new(
            settings
                .vendor_class(b"v1")
                .sequential_identifiers(true)
                .new_identifier_on_retry(change),
            Draw::Middle,
        );
        let (chosen, first) = offered(&mut wire, &mut run);
        let address = yiaddr(&chosen);
        assert_eq!(reply_option(&chosen, 43), Some(vec![1]));
        let lost = wire.exchange(&run, &first, SERVER, 0);
        assert_eq!(kind(&lost), dhcp::MessageType::Ack);
        assert_eq!(reply_option(&lost, 43), Some(vec![1]));
        let latest = wire.exchange(&old, &delayed, SERVER, 0);
        assert_eq!(kind(&latest), dhcp::MessageType::Offer);
        assert_eq!(yiaddr(&latest), address);
        assert_eq!(reply_option(&latest, 43), Some(vec![2]));
        assert!(wire.server.tick(4000));
        assert!(wire.server.offers().is_empty());
        let retry = only(&run.at(run.now() + 4000), SendType::Request);
        assert_eq!(retry.xid, header(&latest).xid);
        assert_eq!(retry.requested_ip, Some(address));
        let ack = wire.exchange(&run, &retry, SERVER, 0);
        assert_eq!(kind(&ack), dhcp::MessageType::Ack);
        assert_eq!(yiaddr(&ack), address);
        assert_eq!(reply_option(&ack, 43), Some(vec![1]));
        run.receive(ack);
        run.clear(address);
    }
}

#[test]
fn an_expired_offer_cannot_restore_the_previous_vendor_parameters() {
    let pools = pools();
    let (values, classes) = vendor_classes();
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &classes;
    cfg.offer_hold_ms = 2000;
    let mut wire = Wire::new(&cfg);
    let settings = config_for(HW).request_list(&[1, 3, 6, 43]);
    let mut old = Run::new(settings.clone().vendor_class(b"v1"), Draw::Middle);
    let (address, original) = dora(&mut wire, &mut old);
    assert_eq!(reply_option(&original, 43), Some(vec![1]));

    let mut current = Run::new(settings.clone().vendor_class(b"v2"), Draw::Middle);
    let (latest, select) = offered(&mut wire, &mut current);
    assert_eq!(yiaddr(&latest), address);
    assert_eq!(reply_option(&latest, 43), Some(vec![2]));
    assert_eq!(select.xid, header(&latest).xid);
    assert_eq!(select.requested_ip, Some(address));
    assert!(wire.server.tick(4000));
    assert!(wire.server.offers().is_empty());

    // The same client selects the offer it received. Option 60 is
    // optional in DHCPREQUEST. The parameter request list stays the same.
    let encoder = Run::new(settings, Draw::Middle);
    let reply = wire.exchange(&encoder, &select, SERVER, 0);
    if kind(&reply) == dhcp::MessageType::Ack {
        assert_eq!(reply_option(&reply, 43), reply_option(&latest, 43));
    } else {
        assert_eq!(kind(&reply), dhcp::MessageType::Nak);
    }
}

#[test]
fn an_ack_that_would_conflict_with_the_offer_is_a_nak() {
    let pools = pools();
    let (values, classes) = vendor_classes();
    let mut cfg = config(&pools);
    cfg.values = &values;
    cfg.classes = &classes;
    let mut wire = Wire::new(&cfg);
    let cc = config_for(HW).vendor_class(b"v1");
    let mut run = Run::new(cc, Draw::Middle);
    let (offer, request) = offered(&mut wire, &mut run);
    assert_eq!(reply_option(&offer, 43), Some(vec![1]));
    let cc2 = config_for(HW).vendor_class(b"v2");
    let other = Run::new(cc2, Draw::Middle);
    let nak = wire.exchange(&other, &request, SERVER, 0);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    assert!(wire.server.bindings().is_empty());
    let ack = wire.exchange(&run, &request, SERVER, 0);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(reply_option(&ack, 43), Some(vec![1]));
    // After the offer has gone, explicitly asking for the other class's
    // value still conflicts with the configuration of the live lease.
    assert!(wire.server.tick(60_000));
    let changed = Run::new(
        config_for(HW)
            .vendor_class(b"v2")
            .request_list(&[1, 3, 6, 43]),
        Draw::Middle,
    );
    let nak = wire.exchange(&changed, &request, SERVER, 0);
    assert_eq!(kind(&nak), dhcp::MessageType::Nak);
    let ack = wire.exchange(&run, &request, SERVER, 0);
    assert_eq!(kind(&ack), dhcp::MessageType::Ack);
    assert_eq!(reply_option(&ack, 43), Some(vec![1]));
}

#[test]
fn an_offer_the_server_cannot_hold_is_not_sent() {
    // RFC 2131 section 3.1 step 4: the DHCPACK needs the offer it answers,
    // so an offer the server has no room to hold does not go out.
    let pools = pools();
    let cfg = config(&pools);
    let limits = Limits {
        offers: 1,
        ..LIMITS
    };
    let mut wire = Wire {
        server: Server::new(
            cfg,
            arenas(limits),
            0,
            Restored {
                bindings: 0,
                declined: 0,
            },
        )
        .expect("a sound configuration"),
        out: vec![0; REPLY_BYTES_MAX],
    };
    let mut a = Run::new(config_for(HW), Draw::Middle);
    let mut b = Run::new(config_for(HW2), Draw::Middle);
    let da = a.discover();
    let db = b.discover();
    let oa = wire.exchange(&a, &da, SERVER, 0);
    assert_eq!(kind(&oa), dhcp::MessageType::Offer);
    assert_eq!(wire.deliver(&b, &db, SERVER, 0), Outcome::Silent);
    assert_eq!(wire.server.offers().len(), 1);
    // The first client's own offer is replaced: it gets one again.
    let oa = wire.exchange(&a, &da, SERVER, 0);
    assert_eq!(kind(&oa), dhcp::MessageType::Offer);
}

/// A client message of type `kind` (RFC 2132 section 9.6) from hardware
/// address `HW` with 'ciaddr' `ciaddr`, carrying `options` (each a code and
/// its value; values over 255 octets are split, RFC 3396), encoded into a
/// buffer of `room` octets.
fn raw(kind: u8, ciaddr: u32, options: &[(u8, &[u8])], room: usize) -> Vec<u8> {
    let mut chaddr = [0; 16];
    chaddr[..6].copy_from_slice(&HW);
    let fixed = dhcp::Fixed {
        header: dhcp::Header {
            op: 1,
            htype: 1,
            hlen: 6,
            hops: 0,
            xid: 0x1234_5678,
            secs: 0,
            flags: 0,
            ciaddr,
            yiaddr: 0,
            siaddr: 0,
            giaddr: 0,
        },
        chaddr,
        overload: dhcp::Overload::None,
    };
    let mut values = vec![kind];
    let mut entries = vec![dhcp::OptionEntry {
        code: 53,
        start: 0,
        len: 1,
    }];
    for (code, value) in options {
        entries.push(dhcp::OptionEntry {
            code: *code,
            start: values.len(),
            len: value.len(),
        });
        values.extend_from_slice(value);
    }
    let mut out = vec![0; room];
    let n = dhcp::encode_message(&fixed, &[], &[], &entries, &values, &mut out)
        .expect("the message encodes");
    out.truncate(n);
    out
}

#[test]
fn long_messages_and_long_options_are_read() {
    // RFC 3396 section 7: every joined value is read whole, and every
    // message the codec decodes. A DHCPDISCOVER of 2,000 octets whose
    // parameter request list is 300 octets long (codes 1, 3 and 6 after
    // 297 octets of 200) gets an offer that carries the router.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let mut prl = vec![200; 297];
    prl.extend_from_slice(&[1, 3, 6]);
    let pad = vec![0x5a; 1400];
    let bytes = raw(1, 0, &[(55, &prl), (224, &pad)], 4000);
    assert!(bytes.len() > 1472);
    let outcome = wire.server.receive(&bytes, SERVER, &mut wire.out);
    let offer = wire.reply(outcome);
    assert_eq!(
        dhcp::decode(&offer).expect("decodes").kind,
        dhcp::MessageType::Offer
    );
    assert_eq!(reply_option(&offer, 3), Some(vec![192, 0, 2, 1]));
}

#[test]
fn a_client_identifier_longer_than_kept() {
    // `client_id_bytes_max` is 64. RFC 2131 section 4.3.1: the server "may
    // refuse to allocate an address to a particular client": a DHCPDISCOVER
    // with a 65-octet identifier gets no reply and changes nothing.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    let id = vec![7; 65];
    let discover = raw(1, 0, &[(61, &id)], 1000);
    assert_eq!(
        wire.server.receive(&discover, SERVER, &mut wire.out),
        Outcome::Silent
    );
    assert!(wire.server.offers().is_empty());
    // Section 4.2: "DHCP servers are not required to respond to every
    // DHCPDISCOVER and DHCPREQUEST message they receive": a DHCPREQUEST
    // from it gets no reply and commits nothing.
    let sid = SERVER.octets();
    let first = FIRST.octets();
    let request = raw(3, 0, &[(61, &id), (54, &sid), (50, &first)], 1000);
    assert_eq!(
        wire.server.receive(&request, SERVER, &mut wire.out),
        Outcome::Silent
    );
    assert!(wire.server.bindings().is_empty());
    // A DHCPRELEASE from it is read in full: no binding is its, so none
    // is released (section 4.3.4).
    let release = raw(7, FIRST.to_bits(), &[(61, &id), (54, &sid)], 1000);
    assert_eq!(
        wire.server.receive(&release, SERVER, &mut wire.out),
        Outcome::Silent
    );
    // A DHCPDECLINE from it is read in full, also with a 300-octet
    // identifier: no lease or offer is its (section 3.1 step 4: the client
    // and the address identify the lease), so nothing is marked.
    let long = vec![7; 300];
    let decline = raw(4, 0, &[(61, &long), (54, &sid), (50, &first)], 1000);
    assert_eq!(
        wire.server.receive(&decline, SERVER, &mut wire.out),
        Outcome::Silent
    );
    assert!(wire.server.declined().is_empty());
    // A DHCPINFORM is refused: its reply would carry the identifier.
    let inform = raw(8, FIRST.to_bits() + 1, &[(61, &id)], 1000);
    assert_eq!(
        wire.server.receive(&inform, SERVER, &mut wire.out),
        Outcome::Refused
    );
}

#[test]
fn every_pool_address_can_be_declined() {
    // RFC 2131 section 4.3.3: "The server MUST mark the network address as
    // not available". Each address is declined by the client it is offered
    // to (section 3.1 step 4: the client and the address identify the
    // lease), and every address of both pools is marked.
    let pools = pools();
    let cfg = config(&pools);
    let mut wire = Wire::new(&cfg);
    for pool in &pools {
        let own = Ipv4Addr::from_bits(pool.server_address);
        let sid = own.octets();
        for a in pool.first..=pool.last {
            let id = [9, (a >> 8) as u8, a as u8];
            let a = Ipv4Addr::from_bits(a);
            let asked = a.octets();
            let discover = raw(1, 0, &[(61, &id), (50, &asked)], 1000);
            let offered = wire.server.receive(&discover, own, &mut wire.out);
            assert_eq!(yiaddr(&wire.reply(offered)), a);
            let decline = raw(4, 0, &[(61, &id), (54, &sid), (50, &asked)], 1000);
            assert_eq!(
                wire.server.receive(&decline, own, &mut wire.out),
                Outcome::Declined { address: a }
            );
            assert!(wire.server.tick(60_000));
        }
    }
    let leased: u32 = pools.iter().map(|p| p.last - p.first + 1).sum();
    assert_eq!(wire.server.declined().len(), leased as usize);
    // An address outside every range (here live leases restored on the
    // subnet past the range) takes one of the `LIMITS.declined` rows, and
    // is refused once those are in use. An address already marked keeps
    // its row: declined again, it is marked again (its time rewritten),
    // with every row in use.
    let again = ip(192, 0, 2, 200);
    let client = |n: u8| [9, 9, n];
    let mut ar = arenas(LIMITS);
    for n in 0..5u8 {
        let address = if n == 4 {
            again
        } else {
            ip(192, 0, 2, 100 + n)
        };
        let mut b = Binding::EMPTY;
        b.key.kind = KeyKind::ClientId;
        b.key.length = 3;
        b.key.octets[..3].copy_from_slice(&client(n));
        b.address = address;
        b.expires_s = Some(3600);
        b.state = LeaseState::Live;
        ar.bindings[usize::from(n)] = b;
    }
    ar.declined[0] = Declined {
        address: again,
        at_s: 0,
    };
    let restored = Restored {
        bindings: 5,
        declined: 1,
    };
    let mut server = Server::<Mem>::new(cfg, ar, 5_000, restored).expect("sound");
    let mut out = vec![0; REPLY_BYTES_MAX];
    let sid = SERVER.octets();
    let decline = |n: u8, a: Ipv4Addr| {
        raw(
            4,
            0,
            &[(61, &client(n)), (54, &sid), (50, &a.octets())],
            1000,
        )
    };
    for n in 0..3u8 {
        let a = ip(192, 0, 2, 100 + n);
        assert_eq!(
            server.receive(&decline(n, a), SERVER, &mut out),
            Outcome::Declined { address: a }
        );
    }
    assert_eq!(
        server.receive(&decline(3, ip(192, 0, 2, 103)), SERVER, &mut out),
        Outcome::Refused
    );
    assert_eq!(
        server.receive(&decline(4, again), SERVER, &mut out),
        Outcome::Declined { address: again }
    );
    assert_eq!(server.declined()[0].at_s, 5);
}

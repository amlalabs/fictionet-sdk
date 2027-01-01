//! The DHCP server's choices of address, lease and answer, each against the
//! RFC 2131 text that decides it: raw BOOTREQUEST octets into
//! `Server::receive`, and the reply read back with the codec.

use std::cell::Cell;
use std::net::Ipv4Addr;
use std::rc::Rc;
use std::time::Duration;

use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_dhcp::LeaseTime;
use fictionet_engine_dhcp::server::{
    Arenas, Authority, Binding, BindingError, BuildError, Builder, ClassParamRow, ClientParamRow,
    Declined, KeyKind, LeaseState, Limits, Link, Memory, Offer, Outcome, Owned, ParamRow, Place,
    Pool, PoolError, PoolRow, REPLY_BYTES_MAX, Server, SubnetParamRow,
};
use fictionet_proto_dhcp::dhcp;

const fn ip(a: u8, b: u8, c: u8, d: u8) -> u32 {
    u32::from_be_bytes([a, b, c, d])
}

const SERVER: u32 = ip(192, 0, 2, 1);
const NETWORK: u32 = ip(192, 0, 2, 0);
const MASK: u32 = 0xffff_ff00;
const FIRST: u32 = ip(192, 0, 2, 10);
const LAST: u32 = ip(192, 0, 2, 20);
const RELAY: u32 = ip(198, 51, 100, 1);

const fn limits(leases: usize) -> Limits {
    Limits {
        leases,
        offers: 8,
        declined: 4,
    }
}

const fn seconds(n: u64) -> LeaseTime {
    LeaseTime::Ends(Duration::from_secs(n))
}

fn subnet(address: u32, length: u8) -> Cidr {
    Cidr::new(Address::v4(address), length).expect("a prefix")
}

fn pool(first: u32, last: u32, authority: Authority) -> Pool {
    Pool {
        network: subnet(NETWORK, 24),
        server_address: SERVER.into(),
        first: first.into(),
        last: last.into(),
        authority,
        renewal_time: None,
        rebinding_time: None,
    }
}

/// A server on `pools`: leases of one hour, two at most.
fn config(pools: &[Pool]) -> Builder<'_> {
    config_of(8, pools)
}

/// [`config`] with room for so many leases.
fn config_of(leases: usize, pools: &[Pool]) -> Builder<'_> {
    Server::builder(limits(leases), pools)
        .default_lease(seconds(3600))
        .maximum_lease(seconds(7200))
        .offer_hold(Duration::from_secs(60))
        .decline_probation(None)
        .clients_per_hardware(HARDWARE_CLIENTS)
}

fn server(settings: Builder<'_>) -> Server<Owned> {
    settings.build(Time::ZERO).expect("sound settings")
}

/// One client's message: its identity, its fields and its options.
#[derive(Clone)]
struct Msg {
    kind: u8,
    xid: u32,
    htype: u8,
    hw: [u8; 6],
    hlen: u8,
    broadcast: bool,
    ciaddr: u32,
    giaddr: u32,
    client_id: Option<Vec<u8>>,
    requested: Option<u32>,
    server_id: Option<u32>,
    lease: Option<u32>,
    prl: Option<Vec<u8>>,
}

/// A message of DHCP message type `kind` (1 DISCOVER, 3 REQUEST, 4 DECLINE,
/// 7 RELEASE) from client `n`, broadcast, with nothing else set.
fn msg(kind: u8, n: u8, xid: u32) -> Msg {
    Msg {
        kind,
        xid,
        htype: 1,
        hw: [2, 0, 0, 0, 0, n],
        hlen: 6,
        broadcast: true,
        ciaddr: 0,
        giaddr: 0,
        client_id: None,
        requested: None,
        server_id: None,
        lease: None,
        prl: None,
    }
}

impl Msg {
    fn bytes(&self) -> Vec<u8> {
        let mut b = vec![0u8; 236];
        b[0] = 1;
        b[1] = self.htype;
        b[2] = self.hlen;
        b[4..8].copy_from_slice(&self.xid.to_be_bytes());
        if self.broadcast {
            b[10] = 0x80;
        }
        b[12..16].copy_from_slice(&self.ciaddr.to_be_bytes());
        b[24..28].copy_from_slice(&self.giaddr.to_be_bytes());
        b[28..34].copy_from_slice(&self.hw);
        b.extend_from_slice(&[99, 130, 83, 99]);
        b.extend_from_slice(&[53, 1, self.kind]);
        if let Some(c) = &self.client_id {
            b.push(61);
            b.push(c.len() as u8);
            b.extend_from_slice(c);
        }
        for (code, value) in [
            (50u8, self.requested),
            (54, self.server_id),
            (51, self.lease),
        ] {
            if let Some(v) = value {
                b.extend_from_slice(&[code, 4]);
                b.extend_from_slice(&v.to_be_bytes());
            }
        }
        if let Some(p) = &self.prl {
            b.push(55);
            b.push(p.len() as u8);
            b.extend_from_slice(p);
        }
        b.push(255);
        while b.len() < 300 {
            b.push(0);
        }
        b
    }
}

/// What the server answered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Got {
    Offer(u32),
    Ack(u32),
    Nak,
    Silent,
    Refused,
    Declined(u32),
    Released(u32),
}

/// A reply read back: its type, 'yiaddr', destination and options.
struct Reply {
    got: Got,
    dest: Option<fictionet_engine_dhcp::server::Dest>,
    bytes: Vec<u8>,
}

impl Reply {
    fn word(&self, code: u8) -> Option<u32> {
        let m = dhcp::decode(&self.bytes).ok()?;
        let mut v = [0u8; 255];
        match dhcp::option(&self.bytes, m.overload, code, &mut v) {
            dhcp::Value::Held(4) => Some(u32::from_be_bytes([v[0], v[1], v[2], v[3]])),
            _ => None,
        }
    }
}

fn send_on(s: &mut Server<impl Memory>, m: &Msg, interface: u32) -> Reply {
    let mut out = vec![0u8; REPLY_BYTES_MAX];
    let o = s.receive(&m.bytes(), Ipv4Addr::from_bits(interface), &mut out);
    let (length, dest) = match o {
        Outcome::Reply { length, dest } | Outcome::Commit { length, dest, .. } => (length, dest),
        other => {
            let got = match other {
                Outcome::Silent => Got::Silent,
                Outcome::Refused => Got::Refused,
                Outcome::Declined { address } => Got::Declined(address.to_bits()),
                Outcome::Released { address } => Got::Released(address.to_bits()),
                _ => unreachable!(),
            };
            return Reply {
                got,
                dest: None,
                bytes: Vec::new(),
            };
        }
    };
    let bytes = out[..length].to_vec();
    let decoded = dhcp::decode(&bytes).expect("the reply decodes");
    let y = decoded.header.yiaddr;
    let got = match decoded.kind {
        dhcp::MessageType::Offer => Got::Offer(y),
        dhcp::MessageType::Ack => Got::Ack(y),
        dhcp::MessageType::Nak => Got::Nak,
        k => panic!("not a server reply: {k:?}"),
    };
    Reply {
        got,
        dest: Some(dest),
        bytes,
    }
}

fn send(s: &mut Server<Owned>, m: &Msg) -> Got {
    send_on(s, m, SERVER).got
}

fn discover(s: &mut Server<Owned>, n: u8, xid: u32) -> Got {
    send(s, &msg(1, n, xid))
}

fn select(s: &mut Server<Owned>, n: u8, xid: u32, a: u32) -> Got {
    let mut m = msg(3, n, xid);
    m.requested = Some(a);
    m.server_id = Some(SERVER);
    send(s, &m)
}

fn renew(s: &mut Server<Owned>, n: u8, xid: u32, ciaddr: u32) -> Got {
    let mut m = msg(3, n, xid);
    m.ciaddr = ciaddr;
    send(s, &m)
}

fn reboot(s: &mut Server<Owned>, n: u8, xid: u32, a: u32) -> Got {
    let mut m = msg(3, n, xid);
    m.requested = Some(a);
    send(s, &m)
}

fn decline(s: &mut Server<Owned>, n: u8, xid: u32, a: u32) -> Got {
    let mut m = msg(4, n, xid);
    m.requested = Some(a);
    m.server_id = Some(SERVER);
    send(s, &m)
}

fn release(s: &mut Server<Owned>, n: u8, xid: u32, ciaddr: u32) -> Got {
    let mut m = msg(7, n, xid);
    m.server_id = Some(SERVER);
    m.ciaddr = ciaddr;
    send(s, &m)
}

/// DISCOVER, OFFER, REQUEST, ACK: the address client `n` is bound to.
fn dora(s: &mut Server<Owned>, n: u8, xid: u32) -> u32 {
    let Got::Offer(a) = discover(s, n, xid) else {
        panic!("no offer")
    };
    assert_eq!(select(s, n, xid, a), Got::Ack(a));
    a
}

/// A live binding of client `n` to `address`, as a store hands it back.
fn restored(n: u8, address: u32) -> Binding {
    let mut b = Binding::EMPTY;
    b.pool = 0;
    b.key.kind = KeyKind::Hardware;
    b.key.htype = 1;
    b.key.length = 6;
    b.key.octets[..6].copy_from_slice(&[2, 0, 0, 0, 0, n]);
    b.address = Ipv4Addr::from_bits(address);
    b.expires_s = Some(3600);
    b.state = LeaseState::Live;
    b
}

#[test]
fn a_decline_names_only_the_clients_own_address() {
    // RFC 2131 section 3.1 step 4: the client identity and the assigned
    // address "constitute a unique identifier for the client's lease and
    // are used by both the client and server to identify a lease referred
    // to in any DHCP messages". A DHCPDECLINE of another client's lease
    // declines nothing of the sender's.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert_eq!(decline(&mut s, 2, 0x200, a), Got::Silent);
    assert!(s.declined().is_empty());
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 100_000
    )));
    assert_eq!(renew(&mut s, 1, 0x101, a), Got::Ack(a));
    // The owner's own DHCPDECLINE marks it (section 4.3.3).
    assert_eq!(decline(&mut s, 1, 0x102, a), Got::Declined(a));
    assert_eq!(s.declined().len(), 1);
    // A client the address is offered to may decline it too.
    let Got::Offer(b) = discover(&mut s, 3, 0x300) else {
        panic!("no offer")
    };
    assert_eq!(decline(&mut s, 3, 0x300, b), Got::Declined(b));
}

#[test]
fn never_used_addresses_go_before_expired_ones() {
    // RFC 2131 section 2.2: the server "attempts to return the same network
    // address each time the client requests an address", and reuses
    // "addresses whose lease has expired" when addresses run out.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 3_700_000
    )));
    let Got::Offer(b) = discover(&mut s, 2, 0x200) else {
        panic!("no offer")
    };
    assert_ne!(b, a);
    assert_eq!(select(&mut s, 2, 0x200, b), Got::Ack(b));
    assert_eq!(discover(&mut s, 1, 0x101), Got::Offer(a));
}

#[test]
fn a_released_address_is_kept_for_its_client() {
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert_eq!(release(&mut s, 1, 0x101, a), Got::Released(a));
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 61_000
    )));
    let Got::Offer(b) = discover(&mut s, 2, 0x200) else {
        panic!("no offer")
    };
    assert_ne!(b, a);
}

#[test]
fn a_released_address_is_offered_at_once_to_another_client() {
    // RFC 2131 section 4.3.4: "Upon receipt of a DHCPRELEASE message, the
    // server marks the network address as not allocated." The offer the
    // client's DHCPREQUEST answered, held for a retransmitted request,
    // goes with the lease: in a one-address pool another client is
    // offered the address at once.
    let pools = [pool(FIRST, FIRST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert_eq!(release(&mut s, 1, 0x101, a), Got::Released(a));
    assert_eq!(discover(&mut s, 2, 0x200), Got::Offer(a));
}

#[test]
fn a_duplicate_request_after_a_release_does_not_take_the_address_back() {
    // As above: a delayed duplicate of the client's SELECTING DHCPREQUEST
    // arriving after its DHCPRELEASE answers no held offer, so it gets no
    // DHCPACK and the address stays not allocated.
    let pools = [pool(FIRST, FIRST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert_eq!(release(&mut s, 1, 0x101, a), Got::Released(a));
    assert_ne!(select(&mut s, 1, 0x100, a), Got::Ack(a));
    assert_eq!(discover(&mut s, 2, 0x200), Got::Offer(a));
}

#[test]
fn a_release_keeps_the_offers_held_for_other_clients() {
    // Only the releasing client's offer goes: another client's outstanding
    // offer is still answered.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    let Got::Offer(b) = discover(&mut s, 2, 0x200) else {
        panic!("no offer")
    };
    assert_eq!(release(&mut s, 1, 0x101, a), Got::Released(a));
    assert_eq!(select(&mut s, 2, 0x200, b), Got::Ack(b));
}

#[test]
fn an_expired_address_is_reused_when_no_other_is_free() {
    // Section 2.2: "In such environments, the allocation mechanism will
    // reuse addresses whose lease has expired."
    let pools = [pool(FIRST, FIRST + 1, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    let b = dora(&mut s, 2, 0x200);
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 3_700_000
    )));
    assert_eq!(dora(&mut s, 3, 0x300), a.min(b));
}

#[test]
fn with_every_binding_row_live_there_is_no_offer_and_a_request_gets_a_nak() {
    // RFC 2131 section 3.1 step 4: "If the selected server is unable to
    // satisfy the DHCPREQUEST message (e.g., the requested network address
    // has been allocated), the server SHOULD respond with a DHCPNAK".
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config_of(1, &pools));
    dora(&mut s, 1, 0x100);
    assert_eq!(discover(&mut s, 2, 0x200), Got::Silent);
    assert_eq!(select(&mut s, 2, 0x200, FIRST + 1), Got::Nak);
}

#[test]
fn a_pool_may_not_lease_the_servers_own_address() {
    // RFC 2131 section 1.6: "Guarantee that any specific network address
    // will not be in use by more than one DHCP client at a time"; the
    // server's own address is always in use.
    let pools = [pool(SERVER, LAST, Authority::Extends)];
    let error = PoolError::LeasesServerAddress { pool: 0 };
    assert_eq!(
        config(&pools).build(Time::ZERO).err(),
        Some(BuildError::Pool { pool: 0, error })
    );
}

#[test]
fn every_address_of_a_pool_wider_than_its_class_is_offered() {
    // RFC 1122 section 3.2.1.3: 192.168.0.255 is a broadcast address under
    // the class mask 255.255.255.0 and a host's under the pool's
    // 255.255.254.0. RFC 2131 section 4.3.1: the server "MUST return" the
    // "parameters with non-default values on the client's subnet", and the
    // subnet's mask is one.
    let pools = [Pool {
        network: subnet(ip(192, 168, 0, 0), 23),
        server_address: Ipv4Addr::new(192, 168, 0, 1),
        first: Ipv4Addr::new(192, 168, 0, 254),
        last: Ipv4Addr::new(192, 168, 1, 1),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let mut s = server(config(&pools));
    let offers: Vec<Reply> = (0..4u8)
        .map(|n| send_on(&mut s, &msg(1, n, 1), ip(192, 168, 0, 1)))
        .collect();
    let got: Vec<Got> = offers.iter().map(|o| o.got).collect();
    let expected: Vec<Got> = (0..4)
        .map(|n| Got::Offer(ip(192, 168, 0, 254) + n))
        .collect();
    assert_eq!(got, expected);
    for offer in &offers {
        assert_eq!(offer.word(1), Some(0xffff_fe00));
    }
}

#[test]
fn a_requested_subnet_mask_is_the_pools() {
    // RFC 2132 section 3.3, "The subnet mask option specifies the client's
    // subnet mask"; RFC 2131 section 4.3.1.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let mut m = msg(1, 1, 1);
    m.prl = Some(vec![1, 3]);
    let reply = send_on(&mut s, &m, SERVER);
    assert_eq!(reply.got, Got::Offer(FIRST));
    assert_eq!(reply.word(1), Some(MASK));
}

#[test]
fn a_broadcast_address_is_judged_under_the_masks_of_its_own_pool() {
    // RFC 2132 section 5.3: 192.0.2.127 is the broadcast address of
    // 192.0.2.0/25 and no broadcast address of a /24.
    let mut half = pool(FIRST, LAST, Authority::Extends);
    half.network = subnet(NETWORK, 25);
    let mut whole = pool(
        ip(198, 51, 100, 10),
        ip(198, 51, 100, 20),
        Authority::Extends,
    );
    whole.network = subnet(ip(198, 51, 100, 0), 24);
    let pools = [half, whole];
    let mut s = server(config(&pools).recognized(&[28]));
    let mut m = msg(1, 1, 1);
    m.prl = Some(vec![1, 28]);
    let near = send_on(&mut s, &m, SERVER);
    assert_eq!(near.word(1), Some(0xffff_ff80));
    assert_eq!(near.word(28), Some(ip(192, 0, 2, 127)));
    m.giaddr = RELAY;
    let far = send_on(&mut s, &m, SERVER);
    assert_eq!(far.word(1), Some(MASK));
    assert_eq!(far.word(28), Some(ip(198, 51, 100, 255)));
}

#[test]
fn a_subnet_of_two_addresses_has_the_limited_broadcast_address() {
    // RFC 3021 section 2.2: "The limited broadcast MUST be used for all
    // broadcast traffic on a point-to-point link with a 31-bit subnet mask
    // assigned to it." The other address of the subnet is a host.
    let other = SERVER ^ 1;
    let mut link = pool(other, other, Authority::Extends);
    link.network = subnet(SERVER, 31);
    let pools = [link];
    let mut s = server(config_of(1, &pools).recognized(&[28]));
    let mut m = msg(1, 1, 1);
    m.prl = Some(vec![1, 28]);
    let offer = send_on(&mut s, &m, SERVER);
    assert_eq!(offer.got, Got::Offer(other));
    assert_eq!(offer.word(28), Some(0xffff_ffff));
}

#[test]
fn a_relayed_subnet_names_the_servers_own_address() {
    // RFC 2131 section 4.1: "If the server has received a message through
    // a DHCP relay agent, the server SHOULD choose an address from the
    // interface on which the message was recieved as the 'server
    // identifier'"; RFC 1122 section 3.2.1.3: the IP source of a datagram
    // is one of the host's own addresses. The server's only address here
    // is 192.0.2.1; the relayed subnet 198.51.100.0/24 has none of its.
    let pools = [
        pool(FIRST, LAST, Authority::Extends),
        Pool {
            network: subnet(ip(198, 51, 100, 0), 24),
            first: Ipv4Addr::new(198, 51, 100, 10),
            last: Ipv4Addr::new(198, 51, 100, 20),
            ..pool(FIRST, LAST, Authority::Extends)
        },
    ];
    let mut s = server(config(&pools));
    let mut d = msg(1, 1, 0x100);
    d.giaddr = RELAY;
    let offer = send_on(&mut s, &d, SERVER);
    assert_eq!(offer.got, Got::Offer(ip(198, 51, 100, 10)));
    assert_eq!(offer.word(54), Some(SERVER));
    let dest = offer.dest.expect("a destination");
    assert_eq!(dest.source.to_bits(), SERVER);
    assert_eq!(dest.destination.to_bits(), RELAY);
    assert_eq!(dest.port, 67);
    // The client's SELECTING request names that address, and is
    // acknowledged.
    let mut r = msg(3, 1, 0x100);
    r.giaddr = RELAY;
    r.requested = Some(ip(198, 51, 100, 10));
    r.server_id = Some(SERVER);
    assert_eq!(
        send_on(&mut s, &r, SERVER).got,
        Got::Ack(ip(198, 51, 100, 10))
    );
}

#[test]
fn a_second_discover_keeps_the_lease_expiry() {
    // RFC 2131 section 4.3.1: "IF the client has not requested a specific
    // lease in the DHCPDISCOVER message and the client already has an
    // assigned network address, the server returns the lease expiration
    // time previously assigned to that address (note that the client must
    // explicitly request a specific lease to extend the expiration time on
    // a previously assigned address)".
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    dora(&mut s, 1, 0x100);
    let before = s.bindings()[0].expires_s;
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 1_000_000
    )));
    let Got::Offer(a) = discover(&mut s, 1, 0x101) else {
        panic!("no offer")
    };
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 50_000
    )));
    assert_eq!(select(&mut s, 1, 0x101, a), Got::Ack(a));
    assert_eq!(s.bindings()[0].expires_s, before);
}

#[test]
fn a_client_that_starts_over_gets_the_address_it_is_offered() {
    // RFC 2131 section 3.1 step 4: the selected server "commits the binding
    // for the client to persistent storage and responds with a DHCPACK".
    // The client asks for a shorter lease than its first one, then starts
    // over within it. T1 and T2 are counted from the moment of each reply
    // (section 4.4.5), so they differ between the offer and the DHCPACK a
    // second later; that is no conflict between the two.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    dora(&mut s, 1, 0x100);
    assert_eq!(release(&mut s, 1, 0x101, FIRST), Got::Released(FIRST));
    let mut shorter = msg(1, 1, 0x102);
    shorter.lease = Some(83);
    assert_eq!(send(&mut s, &shorter), Got::Offer(FIRST));
    assert_eq!(select(&mut s, 1, 0x102, FIRST), Got::Ack(FIRST));
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 22_000
    )));
    assert_eq!(discover(&mut s, 1, 0x103), Got::Offer(FIRST));
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 1_000
    )));
    assert_eq!(select(&mut s, 1, 0x103, FIRST), Got::Ack(FIRST));
}

#[test]
fn a_longer_lease_gets_its_own_timers() {
    // RFC 2131 section 4.4.5: "T1 defaults to (0.5 * duration_of_lease). T2
    // defaults to (0.875 * duration_of_lease)", of the lease being given:
    // a client that renews a minute's lease for an hour gets the timers of
    // the hour.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let mut minute = msg(1, 1, 0x100);
    minute.lease = Some(60);
    assert_eq!(send(&mut s, &minute), Got::Offer(FIRST));
    assert_eq!(select(&mut s, 1, 0x100, FIRST), Got::Ack(FIRST));
    let mut hour = msg(3, 1, 0x101);
    hour.ciaddr = FIRST;
    hour.lease = Some(3600);
    let ack = send_on(&mut s, &hour, SERVER);
    assert_eq!(ack.got, Got::Ack(FIRST));
    assert_eq!(ack.word(51), Some(3600));
    assert!(ack.word(58) >= Some(1700), "{:?}", ack.word(58));
    assert!(ack.word(59) >= Some(3000), "{:?}", ack.word(59));
}

#[test]
fn a_store_with_one_address_leased_twice_is_refused() {
    // RFC 2131 section 1.6, as above: no restored store may lease one
    // address to two clients.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let twice = [restored(1, FIRST), restored(2, FIRST)];
    let error = BindingError::SameAddress { row: 0 };
    assert_eq!(
        config(&pools).bindings(&twice).build(Time::ZERO).err(),
        Some(BuildError::Binding { row: 1, error })
    );
    let apart = [restored(1, FIRST), restored(2, FIRST + 1)];
    assert!(config(&pools).bindings(&apart).build(Time::ZERO).is_ok());
}

#[test]
fn init_reboot_for_another_clients_lease_gets_a_nak() {
    // RFC 2131 section 4.3.2: "If the network is correct, then the DHCP
    // server should check if the client's notion of its IP address is
    // correct. If not, then the server SHOULD send a DHCPNAK message to the
    // client."
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 3_700_000
    )));
    let mut d = msg(1, 2, 0x200);
    d.requested = Some(a);
    assert_eq!(send(&mut s, &d), Got::Offer(a));
    assert_eq!(select(&mut s, 2, 0x200, a), Got::Ack(a));
    assert_eq!(reboot(&mut s, 1, 0x101, a), Got::Nak);
}

#[test]
fn init_reboot_on_a_deferring_pool() {
    // RFC 2131 section 3.2: "a server that identifies a request for an
    // expired binding that is owned by another server SHOULD NOT respond
    // with a DHCPNAK"; a released binding is the server's own record, and
    // a wrong address gets a DHCPNAK (section 4.3.2).
    let pools = [pool(FIRST, LAST, Authority::Defers)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert_eq!(release(&mut s, 1, 0x101, a), Got::Released(a));
    assert_eq!(reboot(&mut s, 1, 0x102, a + 1), Got::Nak);
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 3_700_000
    )));
    assert_eq!(reboot(&mut s, 1, 0x101, a + 3), Got::Silent);
    assert_eq!(reboot(&mut s, 1, 0x102, a), Got::Silent);
}

#[test]
fn init_reboot_does_not_extend_a_lease_without_authority() {
    // RFC 2131 section 4.3.2: "A DHCP server MAY extend a client's lease
    // only if it has local administrative authority to do so."
    let pools = [pool(FIRST, LAST, Authority::Defers)];
    let mut s = server(config(&pools));
    let a = dora(&mut s, 1, 0x100);
    let expiry = s.bindings()[0].expires_s;
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 3_000_000
    )));
    assert_eq!(reboot(&mut s, 1, 0x101, a), Got::Ack(a));
    assert_eq!(s.bindings()[0].expires_s, expiry);
}

#[test]
fn a_live_binding_outside_the_pool_is_acknowledged() {
    // RFC 2131 section 4.3.1 offers "The client's current address as
    // recorded in the client's current binding"; section 3.1 step 4 NAKs
    // only a request the server "is unable to satisfy". A store restored
    // after the pool was narrowed holds 192.0.2.50, outside 10 to 20.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let outside = ip(192, 0, 2, 50);
    let mut s = server(config(&pools).bindings(&[restored(1, outside)]));
    assert_eq!(discover(&mut s, 1, 0x100), Got::Offer(outside));
    assert_eq!(select(&mut s, 1, 0x100, outside), Got::Ack(outside));
    // Once its lease is over, the address is not the client's: an
    // INIT-REBOOT for it gets a DHCPNAK.
    assert!(s.step(fictionet_core::Time::from_millis(
        s.now().as_millis() + 10_000_000
    )));
    assert_eq!(reboot(&mut s, 1, 0x101, outside), Got::Nak);
}

#[test]
fn clients_with_no_identity_are_not_answered() {
    // RFC 2131 section 4.2: "If the client does not provide a 'client
    // identifier' option, the server MUST use the contents of the 'chaddr'
    // field to identify the client". With 'hlen' 0 that is no octets,
    // which every such client would share.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let mut d = msg(1, 1, 0x100);
    d.hlen = 0;
    assert_eq!(send(&mut s, &d), Got::Silent);
    let mut r = msg(3, 1, 0x100);
    r.hlen = 0;
    r.requested = Some(FIRST);
    r.server_id = Some(SERVER);
    assert_eq!(send(&mut s, &r), Got::Silent);
    assert!(s.bindings().is_empty());
}

#[test]
fn an_empty_hardware_address_gets_a_broadcast() {
    // RFC 2131 section 4.1: unicast "to the client's hardware address";
    // "If unicasting is not possible, the message MAY be sent as an IP
    // broadcast". With 'hlen' 0 there is no hardware address.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools).unicasts_unconfigured(true));
    let mut d = msg(1, 1, 0x100);
    d.hlen = 0;
    d.broadcast = false;
    d.client_id = Some(vec![0, 1, 2, 3]);
    let offer = send_on(&mut s, &d, SERVER);
    assert_eq!(offer.got, Got::Offer(FIRST));
    let dest = offer.dest.expect("a destination");
    assert_eq!(dest.link, Link::Broadcast);
    assert_eq!(dest.destination, Ipv4Addr::BROADCAST);
    // Nor is there an Ethernet address in 16 octets of 'chaddr'.
    let mut d = msg(1, 3, 0x300);
    d.hlen = 16;
    d.broadcast = false;
    let dest = send_on(&mut s, &d, SERVER).dest.expect("a destination");
    assert_eq!(dest.link, Link::Broadcast);
    // A client with a hardware address is still sent to it.
    let mut d = msg(1, 2, 0x200);
    d.broadcast = false;
    let offer = send_on(&mut s, &d, SERVER);
    let dest = offer.dest.expect("a destination");
    assert!(matches!(dest.link, Link::Hardware { length: 6, .. }));
}

/// The most clients one hardware address ('htype' and 'chaddr') holds
/// offers or live leases for in the configurations above.
const HARDWARE_CLIENTS: usize = 4;

#[test]
fn one_hardware_address_holds_at_most_its_quota_of_offers() {
    // Many client identifiers behind one 'chaddr' take no more than the
    // quota of the pool: the rest get no offer (RFC 2131 section 4.3.1:
    // the server "may refuse to allocate an address to a particular client
    // even though free addresses are available").
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config(&pools));
    let mut offers = 0;
    for n in 0..8u8 {
        let mut d = msg(1, 1, 0x100 + u32::from(n));
        d.client_id = Some(vec![0, 9, 9, n]);
        if let Got::Offer(_) = send(&mut s, &d) {
            offers += 1;
        }
    }
    assert_eq!(offers, HARDWARE_CLIENTS);
    // Another hardware address is not held back.
    assert!(matches!(discover(&mut s, 2, 0x200), Got::Offer(_)));
    // A client that has an offer gets it again.
    let mut d = msg(1, 1, 0x100);
    d.client_id = Some(vec![0, 9, 9, 0]);
    assert!(matches!(send(&mut s, &d), Got::Offer(_)));
}

#[test]
fn one_hardware_address_holds_at_most_its_quota_of_leases() {
    // A DHCPREQUEST in the RENEWING form for an address the server may
    // lease on its own authority commits a lease with no offer (RFC 2131
    // section 4.3.2); one 'chaddr' still gets no more than its quota.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config_of(11, &pools));
    let mut leases = 0;
    for n in 0..8u8 {
        let mut r = msg(3, 1, 0x100 + u32::from(n));
        r.client_id = Some(vec![0, 9, 9, n]);
        r.ciaddr = FIRST + u32::from(n);
        if let Got::Ack(_) = send(&mut s, &r) {
            leases += 1;
        }
    }
    assert_eq!(leases, HARDWARE_CLIENTS);
    // A client that has a lease renews it.
    let mut r = msg(3, 1, 0x200);
    r.client_id = Some(vec![0, 9, 9, 0]);
    r.ciaddr = FIRST;
    assert_eq!(send(&mut s, &r), Got::Ack(FIRST));
}

#[test]
fn empty_hardware_address_shares_one_quota_bucket() {
    // Requests with 'hlen' 0 share the all-zero normalized hardware bucket
    // rather than bypassing the per-hardware quota.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config_of(11, &pools));
    let mut offers = 0;
    for n in 0..8u8 {
        let mut d = msg(1, 1, 0x100 + u32::from(n));
        d.hlen = 0;
        d.client_id = Some(vec![0, 8, 8, n]);
        if let Got::Offer(_) = send(&mut s, &d) {
            offers += 1;
        }
    }
    assert_eq!(offers, HARDWARE_CLIENTS);

    let mut s = server(config_of(11, &pools));
    let mut leases = 0;
    for n in 0..8u8 {
        let mut r = msg(3, 1, 0x200 + u32::from(n));
        r.hlen = 0;
        r.client_id = Some(vec![0, 8, 8, n]);
        r.ciaddr = FIRST + u32::from(n);
        if let Got::Ack(_) = send(&mut s, &r) {
            leases += 1;
        }
    }
    assert_eq!(leases, HARDWARE_CLIENTS);
}

#[test]
fn varying_hlen_and_htype_on_same_chaddr_share_one_quota_bucket() {
    // Changing 'hlen' across 6..13 or changing 'htype' while keeping the same
    // 'chaddr' octets must not escape the per-hardware quota.
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut s = server(config_of(11, &pools));
    let mut offers = 0;
    for n in 0..8u8 {
        let mut d = msg(1, 1, 0x100 + u32::from(n));
        d.hlen = 6 + n;
        d.htype = 1 + (n % 3);
        d.client_id = Some(vec![0, 7, 7, n]);
        if let Got::Offer(_) = send(&mut s, &d) {
            offers += 1;
        }
    }
    assert_eq!(offers, HARDWARE_CLIENTS);

    let mut s = server(config_of(11, &pools));
    let mut leases = 0;
    for n in 0..8u8 {
        let mut r = msg(3, 1, 0x200 + u32::from(n));
        r.hlen = 6 + n;
        r.htype = 1 + (n % 3);
        r.client_id = Some(vec![0, 7, 7, n]);
        r.ciaddr = FIRST + u32::from(n);
        if let Got::Ack(_) = send(&mut s, &r) {
            leases += 1;
        }
    }
    assert_eq!(leases, HARDWARE_CLIENTS);
}

/// Count shared and mutable borrows of the table slice. A check of a candidate address
/// against all bindings reads the bindings table once.
struct Counted<T> {
    rows: Vec<T>,
    borrows: Rc<Cell<(usize, usize)>>,
}

impl<T> AsRef<[T]> for Counted<T> {
    fn as_ref(&self) -> &[T] {
        let (shared, mutable) = self.borrows.get();
        self.borrows.set((shared + 1, mutable));
        &self.rows
    }
}

impl<T> AsMut<[T]> for Counted<T> {
    fn as_mut(&mut self) -> &mut [T] {
        let (shared, mutable) = self.borrows.get();
        self.borrows.set((shared, mutable + 1));
        &mut self.rows
    }
}

struct CountedTables;

impl Memory for CountedTables {
    type Bindings = Counted<Binding>;
    type Offers = Vec<Offer>;
    type Declined = Vec<Declined>;
    type Places = Counted<Place>;
    type Joined = Vec<u8>;
    type Pools = Vec<PoolRow>;
    type Values = Vec<u8>;
    type Parameters = Vec<ParamRow>;
    type ClientParameters = Vec<ClientParamRow>;
    type ClassParameters = Vec<ClassParamRow>;
    type SubnetParameters = Vec<SubnetParamRow>;
}

/// A DHCPDISCOVER from client `n` of up to 2^16, with no client
/// identifier.
fn wide_discover(n: u16, xid: u32) -> Msg {
    let mut d = msg(1, 0, xid);
    d.hw[4..6].copy_from_slice(&n.to_be_bytes());
    d
}

#[test]
fn a_discover_does_not_walk_the_pool() {
    // A long run of live leases at the front of the pool must not
    // make the server check each address against the binding table.
    const LEASED: u16 = 20_000;
    const NEW: u16 = 20;
    let first = ip(10, 0, 0, 10);
    let pools = [Pool {
        network: subnet(ip(10, 0, 0, 0), 16),
        server_address: Ipv4Addr::new(10, 0, 0, 1),
        first: first.into(),
        last: Ipv4Addr::new(10, 0, 255, 250),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let bindings: Vec<Binding> = (0..LEASED)
        .map(|n| {
            let mut b = restored(0, first + u32::from(n));
            b.key.octets[4..6].copy_from_slice(&n.to_be_bytes());
            b
        })
        .collect();
    let limits = Limits {
        leases: usize::from(LEASED + NEW),
        offers: usize::from(NEW),
        declined: 4,
    };
    let settings = Server::builder(limits, &pools).bindings(&bindings);
    let l = settings.layout().expect("the rows fit");
    let binding_borrows = Rc::new(Cell::new((0, 0)));
    let place_borrows = Rc::new(Cell::new((0, 0)));
    let arenas = Arenas::<CountedTables> {
        bindings: Counted {
            rows: vec![Binding::EMPTY; l.bindings],
            borrows: Rc::clone(&binding_borrows),
        },
        offers: vec![Offer::EMPTY; l.offers],
        declined: vec![Declined::EMPTY; l.declined],
        places: Counted {
            rows: vec![Place::EMPTY; l.places],
            borrows: Rc::clone(&place_borrows),
        },
        joined: vec![0; l.joined],
        pools: vec![PoolRow::EMPTY; l.pools],
        values: vec![0; l.values],
        parameters: vec![ParamRow::EMPTY; l.parameters],
        client_parameters: vec![ClientParamRow::EMPTY; l.client_parameters],
        class_parameters: vec![ClassParamRow::EMPTY; l.class_parameters],
        subnet_parameters: vec![SubnetParamRow::EMPTY; l.subnet_parameters],
    };
    let mut s = settings
        .build_in(Time::ZERO, arenas)
        .expect("sound settings");
    for n in 0..NEW {
        binding_borrows.set((0, 0));
        place_borrows.set((0, 0));
        let got = send_on(
            &mut s,
            &wide_discover(LEASED + n, u32::from(n)),
            ip(10, 0, 0, 1),
        )
        .got;
        assert!(matches!(got, Got::Offer(a) if a >= first + u32::from(LEASED)));

        // Read the free list once, then mark the offered address once.
        assert_eq!(place_borrows.get(), (1, 1), "places for discover {n}");
        // Check the client, the spare slot and the address. Only a
        // subsequent request can commit a binding.
        let (reads, writes) = binding_borrows.get();
        assert!(reads <= 3, "{reads} binding table reads for discover {n}");
        assert_eq!(writes, 0, "mutable binding borrows for discover {n}");
    }
}

#[test]
fn a_fork_keeps_an_outstanding_offer() {
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut original = server(config(&pools));
    let xid = 42;
    let Got::Offer(address) = discover(&mut original, 1, xid) else {
        panic!("expected an offer");
    };
    let mut fork = original.clone();
    let mut request = msg(3, 1, xid);
    request.requested = Some(address);
    request.server_id = Some(SERVER);

    let original_ack = send_on(&mut original, &request, SERVER);
    let fork_ack = send_on(&mut fork, &request, SERVER);
    assert_eq!(original_ack.got, Got::Ack(address));
    assert_eq!(original_ack.got, fork_ack.got);
    assert_eq!(original_ack.dest, fork_ack.dest);
    assert_eq!(original_ack.bytes, fork_ack.bytes);
}

#[test]
fn the_clock_is_the_time_the_program_gives() {
    let pools = [pool(FIRST, LAST, Authority::Extends)];
    let mut now = Time::from_millis(5_000);
    let mut s = config(&pools).build(now).expect("sound settings");
    for (client, passed) in (1..).zip([0, 1, 999, 1_000, 61_000, 3_700_000, 1 << 40]) {
        now = now + Duration::from_millis(passed);
        assert!(s.step(now));
        assert_eq!(s.now(), now);
        dora(&mut s, client % 3, u32::from(client));
        assert_eq!(
            s.receive(&[], Ipv4Addr::from_bits(SERVER), &mut []),
            Outcome::Refused
        );
        assert_eq!(s.now(), now);
    }
    // A copy has the time of the original, and each goes on by itself.
    let held = s.clone();
    let mut copy = s.clone();
    let later = now + Duration::from_millis(7);
    assert!(copy.step(later));
    assert_eq!(copy.now(), later);
    assert_eq!(s.now(), now);
    // An earlier time changes nothing. The same one and the last are taken.
    for before in [Time::ZERO, Time::from_micros(now.as_micros() - 1)] {
        assert!(!s.step(before));
        assert_eq!(s.now(), now);
        assert_eq!(
            format!("{:?}", s.bindings()),
            format!("{:?}", held.bindings())
        );
    }
    assert!(s.step(now));
    assert!(s.step(Time::LAST));
    assert_eq!(s.now().as_millis(), Time::LAST.as_millis());
    assert!(!s.step(now));
}

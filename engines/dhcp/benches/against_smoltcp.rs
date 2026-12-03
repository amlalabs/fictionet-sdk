//! Our DHCP client against smoltcp 0.14.0's DHCPv4 client on the same
//! work: Ethernet frames in, Ethernet frames out, as a host's network
//! interface sees them. `cargo bench -p fictionet-engine-dhcp --bench
//! against_smoltcp`.
//!
//! smoltcp's socket runs inside its `Interface` over an in-memory device
//! (medium Ethernet, which smoltcp's DHCP client requires), checksums on.
//! Ours parses and builds the Ethernet, IPv4 and UDP headers with the same
//! smoltcp `wire` code and checksum settings, so the framing work is equal;
//! the DHCP payload it sends is encoded by `tests/support/encode.rs` (our
//! engine leaves encoding to its caller). Each frame reaches our client as
//! a range of one reference-counted receive buffer, with no copy.
//!
//! Cases, each from a fresh client built outside timing:
//! - `offer`: in SELECTING, the server's DHCPOFFER arrives; out goes the
//!   DHCPREQUEST frame.
//! - `ack`: in REQUESTING, the DHCPACK arrives; the client is configured.
//!   Ours also checks the address (RFC 2131 sections 2.2 and 4.4.1 SHOULD;
//!   smoltcp does not), answered clear at once, as a host with no other
//!   user of the address sees it.
//! - `renew`: bound, the clock reaches T1; out goes the renewing
//!   DHCPREQUEST, in comes the DHCPACK, the lease is extended.
//! - `exchange`: from boot to configured: DHCPDISCOVER out, DHCPOFFER in,
//!   DHCPREQUEST out, DHCPACK in.
//!
//! The replies are built before timing, with the identifier each client
//! sent. Every case is checked once outside timing on both sides: the
//! frames sent, their DHCP type and fields, and the address configured.

#[allow(dead_code)]
#[path = "../tests/support/encode.rs"]
mod encode;
#[path = "../tests/support/settings.rs"]
mod settings;

use settings::{Heap, Settings};
use std::collections::VecDeque;
use std::rc::Rc;

use divan::Bencher;
use fictionet_bench_support::{Bench, Counter};
use fictionet_engine_dhcp::{
    Action, Client, Command, Duration, Entropy, HostContext, Notice, Observation, Output, Phase,
    ProbeResult, Received, XidPolicy,
};
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::dhcpv4;
use smoltcp::time::Instant;
use smoltcp::wire::{
    ArpOperation, ArpPacket, ArpRepr, DhcpMessageType, DhcpPacket, DhcpRepr, EthernetAddress,
    EthernetFrame, EthernetProtocol, EthernetRepr, HardwareAddress, IpAddress, IpCidr, IpProtocol,
    Ipv4Address, Ipv4Packet, Ipv4Repr, UdpPacket, UdpRepr,
};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
    if std::env::args().any(|a| a == "--bench") {
        parts();
    }
}

/// Where our side's instructions go, per received frame of the `offer`
/// and `ack` cases and the tick of `renew`: each part counted alone over
/// fresh clients, so the parts add up to about the whole call.
fn parts() {
    const N: u64 = 2000;
    let Some(counter) = Counter::open() else {
        println!("Parts: no counter here.");
        return;
    };
    let count = |counter: &Counter, f: &mut dyn FnMut()| {
        counter.reset();
        counter.enable();
        f();
        counter.disable();
        counter.read().instructions
    };
    println!();
    println!("Our side by part, instructions per call ({N} fresh clients):");
    for case in [Case::Offer, Case::Ack] {
        let mut total = [0u64; 4];
        for _ in 0..N {
            let (mut o, frame) = our_setup(case);
            let frame: Rc<[u8]> = Rc::from(frame.unwrap());
            let mut range = None;
            total[0] += count(&counter, &mut || {
                range = black_box(unframe(black_box(&frame), 67, 68));
            });
            let (start, end, _, _) = range.unwrap();
            let mut message = None;
            total[1] += count(&counter, &mut || {
                message = black_box(Received::new(Payload {
                    frame: frame.clone(),
                    start,
                    end,
                }));
            });
            let message = message.unwrap();
            let mut taken = Some(message);
            total[2] += count(&counter, &mut || {
                let m = taken.take().unwrap();
                black_box(o.c.step(&Fixed, Action::Receive(m)));
            });
            total[3] += count(&counter, &mut || o.drain());
            black_box(o);
        }
        println!(
            "  {case:<6} unframe {:>6}  Received::new {:>6}  step(Receive) {:>6}  drain (probe, encode, frame) {:>6}",
            total[0] / N,
            total[1] / N,
            total[2] / N,
            total[3] / N
        );
    }
    let mut tick = 0;
    let mut drain = 0;
    let mut encode_only = 0;
    for _ in 0..N {
        let (mut o, _) = our_setup(Case::Renew);
        let at = o.c.wake().unwrap();
        let elapsed = at - o.c.now();
        tick += count(&counter, &mut || {
            black_box(o.c.step(&Fixed, Action::Tick(elapsed)));
        });
        let mut send = None;
        drain += count(&counter, &mut || {
            if let Observation::Output(Some(Output::Send(s))) = o.c.step(&Fixed, Action::Drain) {
                send = Some(s);
            }
        });
        let s = send.unwrap();
        let mut out = Vec::with_capacity(576);
        encode_only += count(&counter, &mut || {
            encode::encode(black_box(&s), o.c.config(), o.c.values(), &mut out);
        });
        black_box(out);
    }
    println!(
        "  Renew  step(Tick) to T1 {:>6}  step(Drain) of the send {:>6}  encode {:>6}",
        tick / N,
        drain / N,
        encode_only / N
    );
    // The timed call gives back the client, which is dropped inside the
    // count on both sides: what that teardown costs.
    let (mut ours, mut theirs) = (0, 0);
    for _ in 0..N {
        let o = our_run(our_setup(Case::Offer), Case::Offer);
        let mut o = Some(o);
        ours += count(&counter, &mut || drop(black_box(o.take())));
        let s = smol_run(smol_setup(Case::Offer), Case::Offer);
        let mut s = Some(s);
        theirs += count(&counter, &mut || drop(black_box(s.take())));
    }
    println!(
        "  teardown after offer: ours {:>6}  smoltcp {:>6}",
        ours / N,
        theirs / N
    );
}

const MAC: [u8; 6] = [2, 2, 2, 2, 2, 2];
const SERVER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const SERVER: u32 = 0xc0a8_0101;
const ADDRESS: u32 = 0xc0a8_012a;
const LEASE: u32 = 1000;
const CASES: [Case; 4] = [Case::Offer, Case::Ack, Case::Renew, Case::Exchange];

#[derive(Clone, Copy, Debug)]
enum Case {
    Offer,
    Ack,
    Renew,
    Exchange,
}

impl std::fmt::Display for Case {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self, f)
    }
}

// ---- framing, the same smoltcp wire code on both sides ----------------------

fn v4(a: u32) -> Ipv4Address {
    Ipv4Address::from(a)
}

/// An Ethernet/IPv4/UDP frame around `payload`, checksums filled.
fn frame(src: ([u8; 6], u32, u16), dst: ([u8; 6], u32, u16), payload: &[u8]) -> Vec<u8> {
    let caps = ChecksumCapabilities::default();
    let udp = UdpRepr {
        src_port: src.2,
        dst_port: dst.2,
    };
    let ip = Ipv4Repr {
        src_addr: v4(src.1),
        dst_addr: v4(dst.1),
        next_header: IpProtocol::Udp,
        payload_len: udp.header_len() + payload.len(),
        hop_limit: 64,
    };
    let eth = EthernetRepr {
        src_addr: EthernetAddress(src.0),
        dst_addr: EthernetAddress(dst.0),
        ethertype: EthernetProtocol::Ipv4,
    };
    let mut bytes = vec![0; eth.buffer_len() + ip.buffer_len() + ip.payload_len];
    let mut f = EthernetFrame::new_unchecked(&mut bytes[..]);
    eth.emit(&mut f);
    let mut p = Ipv4Packet::new_unchecked(f.payload_mut());
    ip.emit(&mut p, &caps);
    let mut u = UdpPacket::new_unchecked(p.payload_mut());
    udp.emit(
        &mut u,
        &IpAddress::Ipv4(v4(src.1)),
        &IpAddress::Ipv4(v4(dst.1)),
        payload.len(),
        |b| b.copy_from_slice(payload),
        &caps,
    );
    bytes
}

/// The UDP payload of a checked frame from port `from` to `to`, as its
/// range in the frame, with the IPv4 source and destination.
fn unframe(bytes: &[u8], from: u16, to: u16) -> Option<(usize, usize, u32, u32)> {
    let caps = ChecksumCapabilities::default();
    let f = EthernetFrame::new_checked(bytes).ok()?;
    if f.ethertype() != EthernetProtocol::Ipv4 {
        return None;
    }
    let p = Ipv4Packet::new_checked(f.payload()).ok()?;
    let ip = Ipv4Repr::parse(&p, &caps).ok()?;
    if ip.next_header != IpProtocol::Udp {
        return None;
    }
    let u = UdpPacket::new_checked(p.payload()).ok()?;
    let udp = UdpRepr::parse(
        &u,
        &IpAddress::Ipv4(ip.src_addr),
        &IpAddress::Ipv4(ip.dst_addr),
        &caps,
    )
    .ok()?;
    if udp.src_port != from || udp.dst_port != to {
        return None;
    }
    let start = EthernetFrame::<&[u8]>::header_len() + p.header_len() as usize + 8;
    let end = start + u.payload().len();
    Some((start, end, ip.src_addr.to_bits(), ip.dst_addr.to_bits()))
}

/// The server's reply of type `kind` to a request with `xid`, as smoltcp's
/// own tests build it (router, mask, three DNS servers, the lease).
fn reply(kind: u8, xid: u32, ciaddr: u32) -> Vec<u8> {
    let mut b = vec![0; 240];
    b[0..3].copy_from_slice(&[2, 1, 6]);
    b[4..8].copy_from_slice(&xid.to_be_bytes());
    b[12..16].copy_from_slice(&ciaddr.to_be_bytes());
    b[16..20].copy_from_slice(&ADDRESS.to_be_bytes());
    b[20..24].copy_from_slice(&SERVER.to_be_bytes());
    b[28..34].copy_from_slice(&MAC);
    b[236..240].copy_from_slice(&[99, 130, 83, 99]);
    let mut opt = |code: u8, v: &[u8]| {
        b.push(code);
        b.push(v.len() as u8);
        b.extend_from_slice(v);
    };
    opt(53, &[kind]);
    opt(54, &SERVER.to_be_bytes());
    opt(51, &LEASE.to_be_bytes());
    opt(1, &[255, 255, 255, 0]);
    opt(3, &SERVER.to_be_bytes());
    opt(6, &[1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 3]);
    b.push(255);
    b.resize(300, 0);
    let to = if ciaddr == 0 {
        ([0xff; 6], u32::MAX)
    } else {
        (MAC, ciaddr)
    };
    frame((SERVER_MAC, SERVER, 67), (to.0, to.1, 68), &b)
}

/// What a frame a client sent says, read with smoltcp's DHCP parser.
#[derive(Debug, PartialEq, Eq)]
struct Sent {
    kind: DhcpMessageType,
    xid: u32,
    ciaddr: u32,
    requested: Option<u32>,
    server: Option<u32>,
    destination: u32,
}

fn sent(bytes: &[u8]) -> Sent {
    let (start, end, _, destination) = unframe(bytes, 68, 67)
        .unwrap_or_else(|| panic!("not a client frame: {:02x?}", &bytes[..bytes.len().min(48)]));
    let packet = DhcpPacket::new_checked(&bytes[start..end]).unwrap();
    let repr = DhcpRepr::parse(&packet).unwrap();
    Sent {
        kind: repr.message_type,
        xid: repr.transaction_id,
        ciaddr: repr.client_ip.to_bits(),
        requested: repr.requested_ip.map(|a| a.to_bits()),
        server: repr.server_identifier.map(|a| a.to_bits()),
        destination,
    }
}

// ---- smoltcp ------------------------------------------------------------------

#[derive(Default)]
struct Link {
    ready: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
}

struct Receive(Vec<u8>);
impl RxToken for Receive {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}
struct Transmit<'a>(&'a mut Link);
impl TxToken for Transmit<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut bytes = vec![0; len];
        let out = f(&mut bytes);
        self.0.sent.push(bytes);
        out
    }
}
impl Device for Link {
    type RxToken<'a> = Receive;
    type TxToken<'a> = Transmit<'a>;
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
    fn receive(&mut self, _: Instant) -> Option<(Receive, Transmit<'_>)> {
        let packet = self.ready.pop_front()?;
        Some((Receive(packet), Transmit(self)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Transmit<'_>> {
        Some(Transmit(self))
    }
}

struct Smol {
    iface: Interface,
    sockets: SocketSet<'static>,
    dhcp: SocketHandle,
    link: Link,
    now: Instant,
    configured: Option<u32>,
}

impl Smol {
    fn new() -> Self {
        let mut link = Link::default();
        let mut config = InterfaceConfig::new(HardwareAddress::Ethernet(EthernetAddress(MAC)));
        config.random_seed = 7;
        let now = Instant::from_secs(0);
        let iface = Interface::new(config, &mut link, now);
        let mut sockets = SocketSet::new(Vec::new());
        let mut socket = dhcpv4::Socket::new();
        assert!(matches!(socket.poll(), Some(dhcpv4::Event::Deconfigured)));
        let dhcp = sockets.add(socket);
        Smol {
            iface,
            sockets,
            dhcp,
            link,
            now,
            configured: None,
        }
    }

    /// Poll at the current moment and take the socket's event.
    fn poll(&mut self) {
        self.iface.poll(self.now, &mut self.link, &mut self.sockets);
        if let Some(dhcpv4::Event::Configured(c)) =
            self.sockets.get_mut::<dhcpv4::Socket>(self.dhcp).poll()
        {
            self.configured = Some(c.address.address().to_bits());
        }
    }

    fn input(&mut self, frame: Vec<u8>) {
        self.link.ready.push_back(frame);
        self.poll();
    }

    /// Run to the next deadline smoltcp asks for.
    fn wait(&mut self) {
        if let Some(at) = self.iface.poll_at(self.now, &self.sockets) {
            self.now = at;
        }
        self.poll();
    }

    fn last(&mut self) -> Sent {
        sent(self.link.sent.last().expect("a frame sent"))
    }
}

/// smoltcp in `case`'s starting state, and the frame that case receives.
fn smol_setup(case: Case) -> (Smol, Option<Vec<u8>>) {
    let mut s = Smol::new();
    if let Case::Exchange = case {
        return (s, None);
    }
    s.poll();
    let discover = s.last();
    if let Case::Offer = case {
        return (s, Some(reply(2, discover.xid, 0)));
    }
    s.input(reply(2, discover.xid, 0));
    let request = s.last();
    if let Case::Ack = case {
        return (s, Some(reply(5, request.xid, 0)));
    }
    s.input(reply(5, request.xid, 0));
    assert_eq!(s.configured, Some(ADDRESS));
    // What a host does with smoltcp's configuration event: give the
    // interface the address. Then the server's ARP request for it, which
    // fills smoltcp's neighbor cache (its reply is sent here), so the
    // renewal can be unicast; our client leaves link resolution to the
    // host, as the frames it is given name the server's hardware address.
    s.iface.update_ip_addrs(|addrs| {
        addrs
            .push(IpCidr::new(IpAddress::Ipv4(v4(ADDRESS)), 24))
            .unwrap();
    });
    // smoltcp keeps a neighbor for 60 s, so the request comes a second
    // before T1, as a server's would for its own traffic.
    let t1 = s.iface.poll_at(s.now, &s.sockets).expect("T1");
    s.now = t1 - smoltcp::time::Duration::from_secs(1);
    s.input(arp_request());
    assert_eq!(s.link.sent.len(), 3, "DISCOVER, REQUEST and the ARP reply");
    s.link.sent.clear();
    s.configured = None;
    (s, None)
}

/// The server's ARP request for the leased address (RFC 826).
fn arp_request() -> Vec<u8> {
    let arp = ArpRepr::EthernetIpv4 {
        operation: ArpOperation::Request,
        source_hardware_addr: EthernetAddress(SERVER_MAC),
        source_protocol_addr: v4(SERVER),
        target_hardware_addr: EthernetAddress([0; 6]),
        target_protocol_addr: v4(ADDRESS),
    };
    let eth = EthernetRepr {
        src_addr: EthernetAddress(SERVER_MAC),
        dst_addr: EthernetAddress([0xff; 6]),
        ethertype: EthernetProtocol::Arp,
    };
    let mut bytes = vec![0; eth.buffer_len() + arp.buffer_len()];
    let mut f = EthernetFrame::new_unchecked(&mut bytes[..]);
    eth.emit(&mut f);
    arp.emit(&mut ArpPacket::new_unchecked(f.payload_mut()));
    bytes
}

/// One case's timed work on smoltcp: what it sent and configured.
fn smol_run((mut s, frame): (Smol, Option<Vec<u8>>), case: Case) -> Smol {
    match case {
        Case::Offer | Case::Ack => s.input(frame.unwrap()),
        Case::Renew => {
            s.wait();
            let xid = s.last().xid;
            s.input(reply(5, xid, ADDRESS));
        }
        Case::Exchange => {
            s.poll();
            let xid = s.last().xid;
            s.input(reply(2, xid, 0));
            let xid = s.last().xid;
            s.input(reply(5, xid, 0));
        }
    }
    s
}

// ---- ours ---------------------------------------------------------------------

/// A received payload: its range of the frame's receive buffer.
#[derive(Clone, Debug)]
struct Payload {
    frame: Rc<[u8]>,
    start: usize,
    end: usize,
}

impl AsRef<[u8]> for Payload {
    fn as_ref(&self) -> &[u8] {
        &self.frame[self.start..self.end]
    }
}

struct Fixed;

impl Entropy for Fixed {
    fn word(&self, index: u64) -> u32 {
        0x5bd1_e995 ^ (index as u32)
    }
    fn bounded(&self, _index: u64, upper: u64) -> u64 {
        upper / 2
    }
}

fn our_config() -> Settings {
    let mut id = vec![1];
    id.extend_from_slice(&MAC);
    Settings {
        htype: 1,
        hw_addr: MAC.to_vec(),
        client_id: Some(id),
        prl: Some(vec![1, 3, 6]),
        vendor_class: None,
        requested_ip: None,
        requested_lease: None,
        known_server: None,
        maximum_size: 1432,
        can_receive_unconfigured_unicast: false,
        defaults: Vec::new(),
        values: Vec::new(),
        host: HostContext::STANDARD,
        recognized_vendors: Vec::new(),
        acceptable_servers: None,
        required_offer_parameters: Vec::new(),
        minimum_offer_lease: Duration::Seconds(0),
        collect_milliseconds: 0,
        request_attempts: 4,
        reboot_fallback: true,
        transaction_identifiers: XidPolicy::Random,
        retransmission_identifiers: XidPolicy::Reuse,
        lease_seconds_min: fictionet_engine_dhcp::LEASE_SECONDS_MIN,
        nak_backoff_milliseconds_max: fictionet_engine_dhcp::NAK_BACKOFF_MILLISECONDS_MAX,
    }
}

struct Ours {
    c: Box<Client<Payload, Heap, 4, 16>>,
    sent: Vec<Vec<u8>>,
    configured: Option<u32>,
    scratch: Vec<u8>,
}

impl Ours {
    fn new() -> Self {
        let mut c = Box::new(our_config().client().unwrap());
        assert!(matches!(
            c.step(&Fixed, Action::Command(Command::Boot(None))),
            Observation::Consumed
        ));
        Ours {
            c,
            sent: Vec::new(),
            configured: None,
            scratch: Vec::with_capacity(576),
        }
    }

    /// Take every output: frame each send, answer each address check
    /// clear, note a configuration.
    fn drain(&mut self) {
        loop {
            match self.c.step(&Fixed, Action::Drain) {
                Observation::Output(Some(Output::Send(s))) => {
                    self.scratch.clear();
                    encode::encode(&s, self.c.config(), self.c.values(), &mut self.scratch);
                    let to = if s.link_broadcast {
                        [0xff; 6]
                    } else {
                        SERVER_MAC
                    };
                    self.sent.push(frame(
                        (MAC, s.source, 68),
                        (to, s.destination, 67),
                        &self.scratch,
                    ));
                }
                Observation::Output(Some(Output::CheckAddress(a))) => {
                    let o = self.c.step(&Fixed, Action::Probe(a, ProbeResult::Clear));
                    assert!(matches!(o, Observation::Consumed));
                }
                Observation::Output(Some(Output::Notice(Notice::Initialized(cfg)))) => {
                    self.configured = Some(cfg.address);
                }
                Observation::Output(Some(_)) => {}
                Observation::Output(None) => return,
                other => panic!("{other:?}"),
            }
        }
    }

    fn input(&mut self, frame: Vec<u8>) {
        let frame: Rc<[u8]> = Rc::from(frame);
        let Some((start, end, _, _)) = unframe(&frame, 67, 68) else {
            return;
        };
        let Some(message) = Received::new(Payload { frame, start, end }) else {
            return;
        };
        let o = self.c.step(&Fixed, Action::Receive(message));
        assert!(matches!(o, Observation::Consumed));
        self.drain();
    }

    /// Run to the client's next deadline.
    fn wait(&mut self) {
        let at = self.c.wake().expect("a deadline");
        let o = self.c.step(&Fixed, Action::Tick(at - self.c.now()));
        assert!(matches!(o, Observation::Consumed));
        self.drain();
    }

    fn last(&self) -> Sent {
        sent(self.sent.last().expect("a frame sent"))
    }
}

fn our_setup(case: Case) -> (Ours, Option<Vec<u8>>) {
    let mut o = Ours::new();
    if let Case::Exchange = case {
        return (o, None);
    }
    o.wait();
    let discover = o.last();
    if let Case::Offer = case {
        return (o, Some(reply(2, discover.xid, 0)));
    }
    o.input(reply(2, discover.xid, 0));
    let request = o.last();
    if let Case::Ack = case {
        return (o, Some(reply(5, request.xid, 0)));
    }
    o.input(reply(5, request.xid, 0));
    assert_eq!(o.c.phase(), Phase::Bound);
    o.sent.clear();
    o.configured = None;
    (o, None)
}

fn our_run((mut o, frame): (Ours, Option<Vec<u8>>), case: Case) -> Ours {
    match case {
        Case::Offer | Case::Ack => o.input(frame.unwrap()),
        Case::Renew => {
            o.wait();
            let xid = o.last().xid;
            o.input(reply(5, xid, ADDRESS));
        }
        Case::Exchange => {
            o.wait();
            let xid = o.last().xid;
            o.input(reply(2, xid, 0));
            let xid = o.last().xid;
            o.input(reply(5, xid, 0));
        }
    }
    o
}

// ---- the checks, outside timing --------------------------------------------

/// What one case must have done, on either side: the DHCP types of the
/// frames sent, in order, and the address configured at the end.
fn check(case: Case, sent: Vec<Sent>, configured: Option<u32>) {
    let request = |s: &Sent, ciaddr: u32| {
        assert_eq!(s.kind, DhcpMessageType::Request);
        assert_eq!(s.ciaddr, ciaddr);
    };
    match case {
        Case::Offer => {
            assert_eq!(sent.len(), 1, "{sent:?}");
            request(&sent[0], 0);
            assert_eq!(sent[0].requested, Some(ADDRESS));
            assert_eq!(sent[0].server, Some(SERVER));
            assert_eq!(configured, None);
        }
        Case::Ack => {
            assert!(sent.is_empty(), "{sent:?}");
            assert_eq!(configured, Some(ADDRESS));
        }
        Case::Renew => {
            assert_eq!(sent.len(), 1, "{sent:?}");
            request(&sent[0], ADDRESS);
            assert_eq!(sent[0].destination, SERVER);
        }
        Case::Exchange => {
            assert_eq!(sent.len(), 2, "{sent:?}");
            assert_eq!(sent[0].kind, DhcpMessageType::Discover);
            request(&sent[1], 0);
            assert_eq!(configured, Some(ADDRESS));
        }
    }
}

fn check_both(case: Case) {
    let input = smol_setup(case);
    let before = input.0.link.sent.len();
    let mut s = smol_run(input, case);
    let s_sent: Vec<Sent> = s.link.sent[before..].iter().map(|f| sent(f)).collect();
    let input = our_setup(case);
    let before = input.0.sent.len();
    let o = our_run(input, case);
    let o_sent: Vec<Sent> = o.sent[before..].iter().map(|f| sent(f)).collect();
    match case {
        Case::Renew => {
            // smoltcp reports a renewal that changes nothing with no event;
            // the extended lease shows as the next deadline, past T1.
            check(case, s_sent, None);
            check(case, o_sent, None);
            assert!(matches!(s.iface.poll_at(s.now, &s.sockets), Some(t) if t > s.now));
            assert_eq!(o.c.phase(), Phase::Bound);
            assert_eq!(o.configured, Some(ADDRESS));
            assert!(matches!(o.c.wake(), Some(t) if t > o.c.now()));
        }
        _ => {
            check(case, s_sent, s.configured);
            check(case, o_sent, o.configured);
        }
    }
}

#[divan::bench(args = CASES)]
fn smoltcp(bencher: Bencher, case: Case) {
    check_both(case);
    Bench::new(bencher)
        .case(case)
        .run_with(|| smol_setup(case), |input| smol_run(input, case));
}

#[divan::bench(args = CASES)]
fn fictionet(bencher: Bencher, case: Case) {
    check_both(case);
    Bench::new(bencher)
        .case(case)
        .run_with(|| our_setup(case), |input| our_run(input, case));
}

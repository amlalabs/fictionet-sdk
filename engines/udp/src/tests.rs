use super::*;
use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{FromIter, Holds, Room, SM, Source, Time, Up, Wake};
use fictionet_interface_datagrams::{AddressFacts, LinkCast, SendRefusal as IpSendRefusal};
use fictionet_proto_udp::udp;
use std::vec::Vec;

/// The host, holding HERE while `here`.
struct Host {
    here: bool,
}

const HERE: Address = Address::V4(0xc000_0201);
const THERE: Address = Address::V4(0xc633_6402);

impl Ip for Host {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        self.here && address.same(&HERE)
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() { Some(HERE) } else { None }
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65535, 1500)
    }
}

/// A packet: octets and the range of them it shows.
#[derive(Debug, PartialEq, Eq)]
struct Buf {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
}

impl Buf {
    fn of(bytes: &[u8]) -> Self {
        Self {
            bytes: bytes.to_vec(),
            start: 0,
            end: bytes.len(),
        }
    }
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[self.start..self.end]
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes[self.start..self.end]
    }
}

impl Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if start > end || self.start + end > self.end {
            return None;
        }
        Some(Self {
            start: self.start + start,
            end: self.start + end,
            bytes: self.bytes,
        })
    }
}

/// A packet pool with `left` packets to give.
struct Pkts {
    left: usize,
}

impl Packets for Pkts {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        Some(Buf::of(&std::vec![0; len]))
    }
}

/// The tests' memory: vectors sized when each engine is made.
struct Mem;

impl Memory for Mem {
    type Ip = Host;
    type Link = ();
    type Packet = Buf;
    type Rows = FreeList<Row<Buf>, Vec<Slot<Row<Buf>>>>;
    type Entries = FreeList<Entry<Buf>, Vec<Slot<Entry<Buf>>>>;
    type Reports = FreeList<Report<Buf>, Vec<Slot<Report<Buf>>>>;
    type Sends = Vec<Waiting>;
    type Index = Vec<Option<Id>>;
    type Packets = Pkts;
}

/// `count` empty slots.
fn slots<T>(count: usize) -> Vec<Slot<T>> {
    (0..count).map(|_| Slot::empty()).collect()
}
type Engine = Udp<Mem>;

const fn config() -> Config {
    Config {
        receive_buffer: 64,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: true,
        require_checksum: false,
    }
}

fn engine_with(rows: usize, entries: usize, packets: usize) -> Engine {
    let memory = Pools {
        rows: FreeList::new(slots(rows)),
        entries: FreeList::new(slots(entries)),
        reports: FreeList::new(slots(entries)),
        sends: std::vec![Waiting::EMPTY; entries],
        index: std::vec![None; 7],
        packets: Pkts { left: packets },
    };
    Udp::new(
        config(),
        Host { here: true },
        memory,
        &mut Stream::new([1; 32]),
    )
    .expect("valid settings")
}

fn engine() -> Engine {
    engine_with(4, 8, 8)
}

fn command(udp: &mut Engine, c: Command<Mem>) -> HostUp<Mem> {
    let mut one = FromIter(std::iter::once(Down(c)));
    assert!(SM::<Down<Command<Mem>>>::step(udp, Time(0), &mut one).is_some());
    match Source::<Up<HostUp<Mem>>>::next(udp) {
        Some(Up(a)) => a,
        None => panic!("a request is answered first"),
    }
}

fn up(udp: &mut Engine) -> Option<HostUp<Mem>> {
    Source::<Up<HostUp<Mem>>>::next(udp).map(|Up(u)| u)
}

/// A receive request on the receive port with handle `at`: the data of the
/// datagram held for it, if one is.
fn receive(udp: &mut Engine, at: Id) -> Option<Vec<u8>> {
    match command(udp, Command::<Mem>::Receive(at)) {
        FromUdp::Received { handle, held } => {
            assert_eq!(handle, at);
            held.map(|h| h.datagram.data.as_ref().to_vec())
        }
        _ => panic!("a receive request is answered with what is held"),
    }
}

fn to_ip(udp: &mut Engine) -> Option<IpRequest<Mem>> {
    Source::<Down<IpRequest<Mem>>>::next(udp).map(|Down(o)| o)
}

fn bind(udp: &mut Engine, port: u16, remote: Option<(Address, u16)>) -> (ReceivePort, Id) {
    match command(
        udp,
        Command::<Mem>::Bind(BindRequest {
            address: None,
            port,
            remote,
        }),
    ) {
        FromUdp::Bound {
            outcome: BindOutcome::Bound(p),
            handle: Some(h),
        } => (p, h),
        _ => panic!("the bind is granted"),
    }
}

fn request(from_port: u16, to: Address, port: u16, data: &[u8]) -> SendRequest<Mem> {
    SendRequest::<Mem> {
        src_port: from_port,
        source: None,
        destination: to,
        dst_port: port,
        data: Buf::of(data),
        options: Buf::of(&[]),
        ttl: None,
        tos: None,
        checksum_off: false,
    }
}

/// Sends `data` and gives the SEND that went to IP.
fn sent(udp: &mut Engine, from_port: u16, port: u16, data: &[u8]) -> IpSend<Mem> {
    match command(
        udp,
        Command::<Mem>::Send(request(from_port, THERE, port, data)),
    ) {
        FromUdp::Sent(SendOutcome::Sent { .. }) => {}
        _ => panic!("the send is taken"),
    }
    match to_ip(udp) {
        Some(IpRequest::<Mem>::Send(o)) => o,
        _ => panic!("a SEND goes to IP"),
    }
}

/// The datagram record IP passes up for UDP octets `bytes`.
fn received(source: Address, destination: Address, bytes: &[u8]) -> Datagram<Mem> {
    Received {
        datagram: fictionet_interface_datagrams::Datagram {
            source,
            destination,
            specific_destination: Some(destination),
            bytes: Buf::of(bytes),
            options: Buf::of(&[]),
            tos: 0,
            reply_allowed: true,
            directed_broadcast: false,
        },
        facts: AddressFacts {
            interface_addresses: (),
            link: LinkCast::Unicast,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        },
    }
}

fn from_ip(udp: &mut Engine, input: IpUp<Mem>) {
    let mut one = FromIter(std::iter::once(Up(input)));
    assert!(SM::<Up<IpUp<Mem>>>::step(udp, Time(0), &mut one).is_some());
}

fn arrive(udp: &mut Engine, d: Datagram<Mem>) {
    from_ip(
        udp,
        IpUp::<Mem>::Upward(Upward::Transport { protocol: 17, d }),
    );
}

/// The octets of a datagram a peer at THERE sends to HERE.
fn wire_to_here(from: u16, to: u16, data: &[u8]) -> Vec<u8> {
    let length = (data.len() + 8) as u16;
    let sum = checksum(&THERE, &HERE, (from, to), length, 0, data);
    let field = if sum == 0 { 0xffff } else { sum };
    let mut bytes = udp::Header::new(from, to, length, field)
        .pz_write()
        .to_vec();
    bytes.extend_from_slice(data);
    bytes
}

#[test]
fn a_send_carries_a_checksummed_datagram_and_its_result_comes_back_in_order() {
    let mut udp = engine();
    let port = bind(&mut udp, 7, None);
    assert_eq!(port.0.port, 7);
    let o = sent(&mut udp, 7, 9, b"abc");
    assert_eq!(o.protocol, 17);
    assert!(o.source.same(&HERE));
    let bytes = o.payload.as_ref();
    assert_eq!(&bytes[8..], b"abc");
    assert_eq!(word(bytes[4], bytes[5]), 11);
    let field = word(bytes[6], bytes[7]);
    assert_eq!(checksum(&HERE, &THERE, (7, 9), 11, field, b"abc"), 0);
    // A second SEND, then both results, in order.
    let _ = sent(&mut udp, 7, 9, b"d");
    assert!(up(&mut udp).is_none());
    from_ip(
        &mut udp,
        IpUp::<Mem>::Done {
            protocol: 17,
            result: SendResult::Sent,
        },
    );
    from_ip(
        &mut udp,
        IpUp::<Mem>::Done {
            protocol: 17,
            result: SendResult::Refused(IpSendRefusal::NoRoute),
        },
    );
    assert!(matches!(
        up(&mut udp),
        Some(HostUp::<Mem>::IpResult {
            result: SendResult::Sent,
            ..
        })
    ));
    assert!(matches!(
        up(&mut udp),
        Some(HostUp::<Mem>::IpResult {
            result: SendResult::Refused(IpSendRefusal::NoRoute),
            ..
        })
    ));
    assert!(up(&mut udp).is_none());
}

/// RFC 2131 4.4.5: a SEND still waiting for IP from an address the host no
/// longer holds is discarded, and its place for a result with it, so the
/// next SEND's result goes up as that SEND's.
#[test]
fn a_withdrawn_source_discards_the_waiting_send_and_its_place() {
    let mut udp = engine();
    let _ = bind(&mut udp, 7, None);
    let (_, eight) = bind(&mut udp, 8, None);
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(request(7, THERE, 9, b"x"))),
        FromUdp::Sent(SendOutcome::Sent { .. })
    ));
    udp.set_ip(Host { here: false });
    assert_eq!(udp.drops(DropReason::SourceWithdrawn), 1);
    assert!(to_ip(&mut udp).is_none());
    udp.set_ip(Host { here: true });
    let _ = sent(&mut udp, 8, 9, b"y");
    from_ip(
        &mut udp,
        IpUp::<Mem>::Done {
            protocol: 17,
            result: SendResult::Refused(IpSendRefusal::NoRoute),
        },
    );
    match up(&mut udp) {
        Some(HostUp::<Mem>::IpResult {
            handle: Some(h),
            result: SendResult::Refused(IpSendRefusal::NoRoute),
        }) => assert_eq!(h, eight),
        _ => panic!("the result goes up as port 8's SEND's"),
    }
    assert!(up(&mut udp).is_none());
}

#[test]
fn a_datagram_is_held_for_its_port_and_its_data_is_the_part_after_the_header() {
    let mut udp = engine();
    let (_, at) = bind(&mut udp, 9, None);
    arrive(
        &mut udp,
        received(THERE, HERE, &wire_to_here(5, 9, b"hello")),
    );
    // Held for the port: nothing goes up until a receive request asks.
    assert!(!Holds::<Up<HostUp<Mem>>>::holds(&udp));
    match command(&mut udp, Command::<Mem>::Receive(at)) {
        FromUdp::Received {
            handle,
            held: Some(h),
        } => {
            assert_eq!(handle, at);
            assert_eq!(h.port.port, 9);
            assert_eq!(h.datagram.data.as_ref(), b"hello");
            assert_eq!(h.datagram.src_port, Some(5));
            assert_eq!(h.datagram.dst_port, 9);
            assert!(h.datagram.checksummed);
        }
        _ => panic!("the receive request gets the datagram"),
    }
    assert!(!Holds::<Up<HostUp<Mem>>>::holds(&udp));
    assert_eq!(receive(&mut udp, at), None);
}

#[test]
fn a_bad_checksum_is_dropped_silently() {
    let mut udp = engine();
    let _ = bind(&mut udp, 9, None);
    let mut bytes = wire_to_here(5, 9, b"hello");
    bytes[8] ^= 1;
    arrive(&mut udp, received(THERE, HERE, &bytes));
    assert!(up(&mut udp).is_none());
    assert!(to_ip(&mut udp).is_none());
    assert_eq!(udp.drops(DropReason::BadChecksum), 1);
}

#[test]
fn a_datagram_for_no_port_is_handed_back_for_port_unreachable() {
    let mut udp = engine();
    let bytes = wire_to_here(5, 9, b"x");
    arrive(&mut udp, received(THERE, HERE, &bytes));
    match to_ip(&mut udp) {
        Some(IpRequest::<Mem>::PortUnreachable(p)) => {
            assert_eq!(p.datagram.datagram.bytes.as_ref(), &bytes[..]);
        }
        _ => panic!("the datagram is handed back"),
    }
    // Not for a datagram IP says may not be answered.
    let mut no_reply = received(THERE, HERE, &bytes);
    no_reply.datagram.reply_allowed = false;
    arrive(&mut udp, no_reply);
    assert!(to_ip(&mut udp).is_none());
    assert_eq!(udp.drops(DropReason::NoPort), 1);
}

#[test]
fn a_port_naming_a_remote_takes_only_what_comes_from_it() {
    let mut udp = engine();
    let (_, at) = bind(&mut udp, 9, Some((THERE, 6)));
    arrive(&mut udp, received(THERE, HERE, &wire_to_here(5, 9, b"x")));
    assert!(up(&mut udp).is_none());
    assert_eq!(receive(&mut udp, at), None);
    assert!(matches!(
        to_ip(&mut udp),
        Some(IpRequest::<Mem>::PortUnreachable(_))
    ));
    arrive(&mut udp, received(THERE, HERE, &wire_to_here(6, 9, b"y")));
    assert_eq!(receive(&mut udp, at), Some(b"y".to_vec()));
}

#[test]
fn an_icmp_error_goes_to_the_port_that_sent_and_source_quench_is_dropped() {
    let mut udp = engine();
    let port = bind(&mut udp, 7, None);
    let mut original = std::vec![0u8; 20];
    original[0] = 0x45;
    original[12..16].copy_from_slice(&[192, 0, 2, 1]);
    original[16..20].copy_from_slice(&[198, 51, 100, 2]);
    let error = |kind: u8| IcmpError::<Mem> {
        control: fictionet_interface_datagrams::Control {
            source: THERE,
            destination: HERE,
            hop_limit: 64,
            fragment_header: false,
            header: Buf::of(&[]),
            spec_dest: Some(HERE),
            bytes: Buf::of(&[]),
        },
        protocol: 17,
        original_header: Buf::of(&original),
        quoted: Buf::of(&[0, 7, 0, 9, 0, 8, 0, 0]),
        message: IcmpMessage {
            kind,
            code: 3,
            rest: [0; 4],
        },
    };
    from_ip(
        &mut udp,
        IpUp::<Mem>::Upward(Upward::Error {
            protocol: 17,
            e: error(4),
        }),
    );
    assert_eq!(udp.drops(DropReason::SourceQuench), 1);
    from_ip(
        &mut udp,
        IpUp::<Mem>::Upward(Upward::Error {
            protocol: 17,
            e: error(3),
        }),
    );
    match up(&mut udp) {
        Some(HostUp::<Mem>::Icmp { handle, port: p, e }) => {
            assert_eq!(handle, port.1);
            assert_eq!(p.port, port.0.port);
            assert_eq!(e.message.kind, 3);
        }
        _ => panic!("the error goes up"),
    }
}

#[test]
fn binding_refusals_and_ephemeral_ports() {
    let mut udp = engine();
    let _ = bind(&mut udp, 9, None);
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Bind(BindRequest {
                address: Some(HERE),
                port: 9,
                remote: None
            })
        ),
        FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::InUse),
            handle: None
        }
    ));
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Bind(BindRequest {
                address: Some(THERE),
                port: 10,
                remote: None
            })
        ),
        FromUdp::Bound {
            outcome: BindOutcome::Refused(BindRefusal::NotLocal),
            handle: None
        }
    ));
    let e = bind(&mut udp, 0, None);
    assert!(e.0.port >= 49152);
}

#[test]
fn sends_are_refused_for_a_port_not_the_senders_and_for_size() {
    let mut udp = engine();
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(request(7, THERE, 9, b"x"))),
        FromUdp::Sent(SendOutcome::Refused(SendRefusal::PortNotSenders))
    ));
    let _ = bind(&mut udp, 7, None);
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Send(request(7, THERE, 9, &[0; 1500]))
        ),
        FromUdp::Sent(SendOutcome::Refused(SendRefusal::DoesNotFit))
    ));
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Send(request(7, Address::V6(1), 9, b"x"))
        ),
        FromUdp::Sent(SendOutcome::Refused(SendRefusal::NoSourceAddress))
    ));
}

/// A SEND takes its packet when it is recorded: with the packet pool empty
/// it is refused there, and nothing is shown to IP that IP cannot be given.
/// A recorded SEND is always given when IP pulls it.
#[test]
fn a_send_holds_its_packet_from_the_step_so_what_ip_is_shown_it_is_given() {
    let mut udp = engine_with(4, 8, 1);
    let _ = bind(&mut udp, 7, None);
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(request(7, THERE, 9, b"x"))),
        FromUdp::Sent(SendOutcome::Sent { .. })
    ));
    assert!(Holds::<Down<IpRequest<Mem>>>::holds(&udp));
    assert!(matches!(to_ip(&mut udp), Some(IpRequest::<Mem>::Send(_))));
    // The pool is empty now: the next SEND is refused and nothing waits.
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(request(7, THERE, 9, b"y"))),
        FromUdp::Sent(SendOutcome::Refused(SendRefusal::DoesNotFit))
    ));
    assert!(!Holds::<Down<IpRequest<Mem>>>::holds(&udp));
    assert!(to_ip(&mut udp).is_none());
}

/// More than the 40 octets of options an IPv4 header holds (RFC 791 3.1) do
/// not fit.
#[test]
fn options_past_forty_octets_do_not_fit() {
    let mut udp = engine();
    let _ = bind(&mut udp, 7, None);
    let mut long = request(7, THERE, 9, b"x");
    long.options = Buf::of(&[1; 41]);
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(long)),
        FromUdp::Sent(SendOutcome::Refused(SendRefusal::DoesNotFit))
    ));
    let mut most = request(7, THERE, 9, b"x");
    most.options = Buf::of(&[1; 40]);
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Send(most)),
        FromUdp::Sent(SendOutcome::Sent { .. })
    ));
    match to_ip(&mut udp) {
        Some(IpRequest::<Mem>::Send(o)) => assert_eq!(o.options.bytes(), &[1; 40][..]),
        _ => panic!("a SEND goes to IP"),
    }
}

#[test]
fn queries_give_ips_answers_and_advice_goes_to_ip() {
    let mut udp = engine();
    assert!(matches!(
        command(
            &mut udp,
            Command::<Mem>::Query(Query::MaxSizes {
                local_address: HERE,
                remote: THERE,
                tos: 0
            })
        ),
        FromUdp::Reply(Reply::MaxSizes {
            receive: 65535,
            send: 1500
        })
    ));
    let _ = command(
        &mut udp,
        Command::<Mem>::Query(Query::Advise {
            positive: false,
            local_address: HERE,
            remote: THERE,
            tos: 0,
        }),
    );
    assert!(matches!(
        to_ip(&mut udp),
        Some(IpRequest::<Mem>::Query(Query::Advise {
            positive: false,
            ..
        }))
    ));
}

#[test]
fn each_port_holds_its_own_and_close_discards_what_a_port_holds() {
    let mut udp = engine();
    let a = bind(&mut udp, 9, None);
    let b = bind(&mut udp, 10, None);
    for (to, data) in [(9, b"a1"), (9, b"a2"), (10, b"b1")] {
        arrive(&mut udp, received(THERE, HERE, &wire_to_here(5, to, data)));
    }
    assert!(up(&mut udp).is_none());
    assert_eq!(receive(&mut udp, b.1), Some(b"b1".to_vec()));
    assert_eq!(receive(&mut udp, a.1), Some(b"a1".to_vec()));
    assert_eq!(receive(&mut udp, b.1), None);
    assert_eq!(receive(&mut udp, a.1), Some(b"a2".to_vec()));
    assert_eq!(receive(&mut udp, a.1), None);
    arrive(&mut udp, received(THERE, HERE, &wire_to_here(5, 9, b"c")));
    assert!(matches!(
        command(&mut udp, Command::<Mem>::Close(a.1)),
        FromUdp::Closed(_)
    ));
    assert!(up(&mut udp).is_none());
    assert_eq!(receive(&mut udp, a.1), None);
    arrive(&mut udp, received(THERE, HERE, &wire_to_here(5, 9, b"d")));
    assert!(matches!(
        to_ip(&mut udp),
        Some(IpRequest::<Mem>::PortUnreachable(_))
    ));
}

#[test]
fn a_full_port_or_entry_pool_drops_the_datagram_and_never_refuses_ip() {
    let mut udp = engine_with(2, 2, 2);
    let _ = bind(&mut udp, 9, None);
    // The row holds the oldest datagram and the two entries the next two:
    // the fourth finds no room.
    for _ in 0..4 {
        assert!(Room::<Up<IpUp<Mem>>>::room(&udp));
        arrive(&mut udp, received(THERE, HERE, &wire_to_here(5, 9, b"zz")));
    }
    assert_eq!(udp.drops(DropReason::Full), 1);
    // The receive buffer is 64 octets: a 70-octet datagram does not fit.
    let mut big = engine();
    let _ = bind(&mut big, 9, None);
    arrive(
        &mut big,
        received(THERE, HERE, &wire_to_here(5, 9, &[1; 62])),
    );
    assert_eq!(big.drops(DropReason::Full), 1);
}

#[test]
fn the_engine_has_no_timer() {
    let udp = engine();
    assert!(Wake::wake(&udp).is_none());
}

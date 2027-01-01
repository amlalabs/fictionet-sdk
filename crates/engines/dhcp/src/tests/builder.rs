//! What a client is refused for, and how its spans of time are counted.

use super::*;

#[test]
fn a_part_of_a_unit_counts_as_a_whole_one() {
    let c: C = config()
        .collect_offers(time::Duration::from_micros(1500))
        .nak_backoff_most(time::Duration::from_nanos(1))
        .bound_lease_least(time::Duration::from_millis(20_001))
        .build(Time::ZERO)
        .unwrap();
    assert_eq!(c.config.collect_milliseconds, 2);
    assert_eq!(c.config.nak_backoff_milliseconds_max, 1);
    assert_eq!(c.config.lease_seconds_min, 21);
}

#[test]
fn a_span_past_its_bound_is_refused_and_the_bound_is_not() {
    let most = LIMIT / 1000;
    let at_most = time::Duration::from_millis(LIMIT);
    let past = at_most + time::Duration::from_nanos(1);
    let lease = u64::from(u32::MAX);
    let c: C = config()
        .collect_offers(at_most)
        .nak_backoff_most(at_most)
        .bound_lease_least(time::Duration::from_secs(lease))
        .build(Time::ZERO)
        .unwrap();
    assert_eq!(c.config.collect_milliseconds, LIMIT);
    assert_eq!(c.config.nak_backoff_milliseconds_max, LIMIT);
    assert_eq!(c.config.lease_seconds_min, u32::MAX);
    for (span, seconds) in [(past, most), (time::Duration::MAX, u64::MAX)] {
        assert_eq!(
            refused(config().collect_offers(span)),
            BuildError::CollectOffers { seconds, most }
        );
        assert_eq!(
            refused(config().nak_backoff_most(span)),
            BuildError::NakBackoffMost { seconds, most }
        );
    }
    let past = time::Duration::new(lease, 1);
    for (span, seconds) in [(past, lease), (time::Duration::MAX, u64::MAX)] {
        let most = u32::MAX;
        assert_eq!(
            refused(config().bound_lease_least(span)),
            BuildError::BoundLeaseLeast { seconds, most }
        );
    }
}

#[test]
fn too_little_room_is_refused() {
    let hardware = Hardware::Ethernet(HW);
    let limits = |offers, outputs| Client::builder(hardware, Limits { offers, outputs });
    assert!(limits(1, 6).build::<Buf>(Time::ZERO).is_ok());
    assert_eq!(
        refused(limits(0, 6)),
        BuildError::Offers {
            offers: 0,
            least: 1
        }
    );
    assert_eq!(
        refused(limits(1, 5)),
        BuildError::Outputs {
            outputs: 5,
            least: 6
        }
    );
    assert_eq!(refused(limits(usize::MAX, 6)), BuildError::Allocation);
}

#[test]
fn a_client_a_server_could_not_know_is_refused() {
    // RFC 2131 sections 2 and 4.2, RFC 2132 section 9.14.
    let of = |address| Client::builder(Hardware::Other { kind: 6, address }, LIMITS);
    assert!(of(&[7; 16]).build::<Buf>(Time::ZERO).is_ok());
    assert_eq!(
        refused(of(&[7; 17])),
        BuildError::HardwareAddress {
            octets: 17,
            most: 16
        }
    );
    assert_eq!(refused(of(&[])), BuildError::NoIdentity);
    assert_eq!(
        refused(of(&[]).client_id(ClientId::Hardware)),
        BuildError::NoIdentity
    );
    let named = of(&[]).client_id(ClientId::Octets(&[1, 2]));
    assert!(named.clone().build::<Buf>(Time::ZERO).is_ok());
    assert_eq!(
        refused(named.hears_unicast_unconfigured(true)),
        BuildError::NoUnicast
    );
    assert_eq!(
        refused(config().client_id(ClientId::Octets(&[1]))),
        BuildError::ClientId {
            octets: 1,
            least: 2
        }
    );
}

#[test]
fn option_values_no_message_may_carry_are_refused() {
    // RFC 2132 section 9.8: a request list of at least one code, each an
    // option code (not pad or end); section 9.13: a vendor class of at
    // least one octet. A DHCPINFORM before any DHCPDISCOVER leaves 51, 58
    // and 59 out (RFC 2131 section 4.4.3), so the list keeps another code.
    for codes in [&[][..], &[1, 0], &[255, 3], &[51, 58, 59]] {
        assert_eq!(
            refused(config().request_list(codes)),
            BuildError::RequestList,
            "request list {codes:?}"
        );
    }
    assert_eq!(refused(config().vendor_class(&[])), BuildError::VendorClass);
    // RFC 2132 section 9.2: 0xffffffff means infinity.
    const TOO_LONG: LeaseTime = LeaseTime::Ends(time::Duration::from_secs(u32::MAX as u64));
    assert_eq!(
        refused(config().requested_lease(TOO_LONG)),
        BuildError::RequestedLease {
            seconds: u64::from(u32::MAX),
            most: u32::MAX - 1
        }
    );
    assert_eq!(
        refused(config().lease_least(TOO_LONG)),
        BuildError::LeaseLeast {
            seconds: u64::from(u32::MAX),
            most: u32::MAX - 1
        }
    );
    // A part of a second makes the longest lease one that would mean infinity.
    let most = u32::MAX - 1;
    for (span, seconds) in [
        (time::Duration::new(most.into(), 1), u64::from(u32::MAX)),
        (time::Duration::MAX, u64::MAX),
    ] {
        assert_eq!(
            refused(config().requested_lease(LeaseTime::Ends(span))),
            BuildError::RequestedLease { seconds, most }
        );
    }
    assert!(
        config()
            .requested_lease(LeaseTime::NoEnd)
            .build::<Buf>(Time::ZERO)
            .is_ok()
    );
    assert_eq!(
        refused(config().message_bytes(575)),
        BuildError::MessageBytes {
            bytes: 575,
            least: 576
        }
    );
    assert_eq!(
        refused(config().request_attempts(0)),
        BuildError::RequestAttempts
    );
}

/// A message counts a lease in seconds (RFC 2132 section 9.2), so a part of
/// one asks for the whole.
#[test]
fn a_lease_asked_for_is_never_cut_short() {
    let e = Mix(5);
    let mut c: C = config()
        .requested_lease(LeaseTime::Ends(time::Duration::from_millis(1500)))
        .build(Time::ZERO)
        .unwrap();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(c.wake().unwrap(), &e));
    let discover = sends(&drain_all(&mut c, &e));
    assert_eq!(discover[0].lease_time, Some(Duration::Seconds(2)));
}

/// RFC 2131 section 4.4.4: the client may send to "the address of a DHCP
/// server" it knows: a host address.
#[test]
fn a_known_server_that_is_not_a_host_address_is_refused() {
    for address in [Ipv4Addr::BROADCAST, Ipv4Addr::UNSPECIFIED] {
        assert_eq!(
            refused(config().known_server(address)),
            BuildError::KnownServer { address }
        );
    }
    assert!(
        config()
            .known_server(SERVER)
            .build::<Buf>(Time::ZERO)
            .is_ok()
    );
}

#[test]
fn control_codes_and_short_keepalives_are_refused() {
    for code in [0, 50, 53, 61, 255] {
        let value = Value::U8(1);
        assert_eq!(
            refused(config().defaults(&[Parameter { code, value }])),
            BuildError::Defaults { code }
        );
    }
    let host = HostContext {
        keepalive_interval_seconds: 7199,
        ..HostContext::STANDARD
    };
    assert_eq!(
        refused(config().host(host)),
        BuildError::KeepaliveInterval {
            seconds: 7199,
            least: 7200
        }
    );
}

#[test]
fn a_client_whose_longest_send_overruns_a_datagram_is_refused() {
    // Every send fits a 576-octet IPv4 datagram (RFC 791 section 3.1: "All
    // hosts must be prepared to accept datagrams of up to 576 octets"):
    // 548 octets of DHCP message after 20 of IP header and 8 of UDP. With
    // no client identifier, lease or vendor class, a DHCPREQUEST selecting
    // an offer takes 240 + 3 (53) + 6 (50) + 6 (54) + 4 (57) + 1 ('end')
    // octets and the request list: 284 codes take 288 octets in two
    // instances, 548 octets in all.
    let codes: Vec<u8> = (0..285).map(|i| (i % 50 + 1) as u8).collect();
    let e = Mix(5);
    let mut c = config()
        .request_list(&codes[..284])
        .build::<Buf>(Time::ZERO)
        .unwrap();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let Some(Output::Send(discover)) = c.give(&e) else {
        panic!("no DHCPDISCOVER")
    };
    let mut out = [0; MAX_SEND];
    let n = c.encode(&discover, &mut out).unwrap();
    assert!(dhcp::decode(&out[..n]).is_ok());
    assert_eq!(
        refused(config().request_list(&codes)),
        BuildError::SendTooLong {
            bytes: 549,
            most: MAX_SEND
        }
    );
}

/// Memory of any lengths.
struct Slices;

impl<B: 'static> Memory<B> for Slices {
    type Offers = Vec<Option<Offer<B>>>;
    type Outputs = Vec<Option<Output<B>>>;
    type Values = Vec<u8>;
    type Vendors = Vec<Span>;
    type Scratch = Vec<u8>;
}

fn memory(size: Layout) -> Arenas<Buf, Slices> {
    let empty = Span {
        start: 0,
        length: 0,
    };
    Arenas {
        offers: std::iter::repeat_with(|| None).take(size.offers).collect(),
        outputs: std::iter::repeat_with(|| None).take(size.outputs).collect(),
        values: std::vec![0; size.values],
        vendors: std::vec![empty; size.vendors],
        scratch: std::vec![0; size.scratch],
    }
}

const SERVERS: [Ipv4Addr; 2] = [SERVER, Ipv4Addr::new(192, 0, 2, 2)];

/// A builder with every list set.
fn with_lists() -> Builder<'static> {
    config()
        .client_id(ClientId::Octets(b"client"))
        .request_list(&[1, 3, 6])
        .vendor_class(b"mine")
        .recognized_vendors(&[b"first", b"", b"third"])
        .accept_servers(&SERVERS)
        .require_options(&[1, 3])
        .defaults(&[Parameter {
            code: 23,
            value: Value::U8(64),
        }])
}

#[test]
fn a_client_takes_memory_of_exactly_the_layout() {
    let builder = with_lists();
    let size = builder.layout();
    // 6 + 3 + 4, then 5 + 0 + 5 of the vendors, 8 of the servers, 2 and 1.
    assert_eq!((size.values, size.vendors), (34, 3));
    assert!(builder.clone().build_in(Time::ZERO, memory(size)).is_ok());

    type Part = fn(&mut Layout) -> &mut usize;
    let parts: [(Table, Part); 5] = [
        (Table::Offers, |size| &mut size.offers),
        (Table::Outputs, |size| &mut size.outputs),
        (Table::Values, |size| &mut size.values),
        (Table::Vendors, |size| &mut size.vendors),
        (Table::Scratch, |size| &mut size.scratch),
    ];
    for (table, part) in parts {
        let mut wrong = size;
        let needed = *part(&mut wrong);
        for length in [needed - 1, needed + 1] {
            *part(&mut wrong) = length;
            assert_eq!(
                builder.clone().build_in(Time::ZERO, memory(wrong)).err(),
                Some(BuildError::TableLength {
                    table,
                    length,
                    needed
                })
            );
        }
    }
}

#[test]
fn the_lists_are_copied_whole() {
    let builder = with_lists();
    let size = builder.layout();
    let c = builder.build_in(Time::ZERO, memory(size)).unwrap();
    let octets = |span: Span| span_octets(&c.values, span);
    assert!(matches!(c.config.client_id, Identifier::Octets(id) if octets(id) == b"client"));
    assert_eq!(c.config.prl.map(octets), Some(&[1, 3, 6][..]));
    assert_eq!(c.config.vendor_class.map(octets), Some(&b"mine"[..]));
    assert_eq!(
        c.config.acceptable_servers.map(octets),
        Some(&[192, 0, 2, 1, 192, 0, 2, 2][..])
    );
    assert_eq!(octets(c.config.required_offer_parameters), [1, 3]);
    assert_eq!(octets(c.config.defaults), [23]);
    let vendors: Vec<&[u8]> = c.vendors.iter().map(|&span| octets(span)).collect();
    assert_eq!(vendors, [&b"first"[..], b"", b"third"]);
}

/// The readable view fits the layout, but the last slot cannot be written.
struct ShortWrite<T>(Vec<T>, bool);

impl<T> AsRef<[T]> for ShortWrite<T> {
    fn as_ref(&self) -> &[T] {
        &self.0
    }
}

impl<T> AsMut<[T]> for ShortWrite<T> {
    fn as_mut(&mut self) -> &mut [T] {
        let length = self.0.len().saturating_sub(usize::from(self.1));
        &mut self.0[..length]
    }
}

struct SplitViews;

impl Memory<Buf> for SplitViews {
    type Offers = Vec<Option<Offer<Buf>>>;
    type Outputs = Vec<Option<Output<Buf>>>;
    type Values = ShortWrite<u8>;
    type Vendors = ShortWrite<Span>;
    type Scratch = Vec<u8>;
}

#[test]
fn construction_checks_the_slices_it_writes() {
    let builder = with_lists();
    let size = builder.layout();
    for (table, needed) in [(Table::Values, size.values), (Table::Vendors, size.vendors)] {
        let full = memory(size);
        let arenas = Arenas::<Buf, SplitViews> {
            offers: full.offers,
            outputs: full.outputs,
            values: ShortWrite(full.values, table == Table::Values),
            vendors: ShortWrite(full.vendors, table == Table::Vendors),
            scratch: full.scratch,
        };
        assert_eq!(
            builder.clone().build_in(Time::ZERO, arenas).err(),
            Some(BuildError::TableLength {
                table,
                length: needed - 1,
                needed,
            })
        );
    }
}

/// The client may have written more than the next read can see.
struct ReadBack<T> {
    rows: Vec<T>,
    hidden: fn(&[T]) -> bool,
}

impl<T> AsRef<[T]> for ReadBack<T> {
    fn as_ref(&self) -> &[T] {
        if (self.hidden)(&self.rows) {
            &[]
        } else {
            &self.rows
        }
    }
}

impl<T> AsMut<[T]> for ReadBack<T> {
    fn as_mut(&mut self) -> &mut [T] {
        &mut self.rows
    }
}

struct ShortRead;

impl Memory<Buf> for ShortRead {
    type Offers = ReadBack<Option<Offer<Buf>>>;
    type Outputs = Vec<Option<Output<Buf>>>;
    type Values = Vec<u8>;
    type Vendors = Vec<Span>;
    type Scratch = ReadBack<u8>;
}

fn selecting() -> (Client<Buf, ShortRead>, u32) {
    let builder = config();
    let full = memory(builder.layout());
    let arenas = Arenas::<Buf, ShortRead> {
        offers: ReadBack {
            rows: full.offers,
            hidden: |rows| rows.iter().any(Option::is_some),
        },
        outputs: full.outputs,
        values: full.values,
        vendors: full.vendors,
        scratch: ReadBack {
            rows: full.scratch,
            hidden: |rows| rows.first().is_some_and(|&x| x != 0),
        },
    };
    let mut c = builder.build_in(Time::ZERO, arenas).unwrap();
    let e = Mix(0);
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(c.wake().unwrap(), &e));
    let Some(Output::Send(discover)) = c.give(&e) else {
        panic!("no DHCPDISCOVER")
    };
    (c, discover.xid)
}

#[test]
fn choosing_with_no_readable_offer_returns() {
    let (mut c, xid) = selecting();
    c.take_below(c.now(), &Mix(0), message(2, xid, &lease_options(600)))
        .unwrap();
    assert_eq!(c.phase(), Phase::Selecting);
    assert_eq!(c.queued(), 0);
}

#[test]
fn an_unreadable_joined_server_identifier_cannot_supply_a_server() {
    let (mut c, xid) = selecting();
    let server = SERVER.octets();
    let offer = server_message(
        2,
        xid,
        ADDRESS.to_bits(),
        &[
            (54, &server[..2]),
            (54, &server[2..]),
            (51, &600u32.to_be_bytes()),
        ],
    );
    c.take_below(c.now(), &Mix(0), offer).unwrap();
    assert_eq!(c.phase(), Phase::Selecting);
    assert_eq!(c.queued(), 0);
}

struct SixReadable(Vec<Option<Output<Buf>>>);

impl AsRef<[Option<Output<Buf>>]> for SixReadable {
    fn as_ref(&self) -> &[Option<Output<Buf>>] {
        &self.0[..6]
    }
}

impl AsMut<[Option<Output<Buf>>]> for SixReadable {
    fn as_mut(&mut self) -> &mut [Option<Output<Buf>>] {
        &mut self.0
    }
}

impl Memory<Buf> for SixReadable {
    type Offers = Vec<Option<Offer<Buf>>>;
    type Outputs = SixReadable;
    type Values = Vec<u8>;
    type Vendors = Vec<Span>;
    type Scratch = Vec<u8>;
}

#[test]
fn discovery_retries_with_more_writable_than_readable_outputs() {
    let builder = Client::builder(
        Hardware::Ethernet(HW),
        Limits {
            offers: 1,
            outputs: 6,
        },
    );
    let full = memory(builder.layout());
    let arenas = Arenas::<Buf, SixReadable> {
        offers: full.offers,
        outputs: SixReadable(std::iter::repeat_with(|| None).take(8).collect()),
        values: full.values,
        vendors: full.vendors,
        scratch: full.scratch,
    };
    let mut c = builder.build_in(Time::ZERO, arenas).unwrap();
    let e = Mix(0);
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    for _ in 0..9 {
        assert!(c.step(c.wake().unwrap(), &e));
        let _ = c.give(&e);
    }
}

#[test]
fn required_options_can_disappear_between_reads() {
    use std::cell::Cell;

    struct Lists(Vec<u8>, Rc<Cell<usize>>);

    impl AsRef<[u8]> for Lists {
        fn as_ref(&self) -> &[u8] {
            let left = self.1.get();
            if left == 0 {
                return &[];
            }
            self.1.set(left - 1);
            &self.0
        }
    }

    impl AsMut<[u8]> for Lists {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut self.0
        }
    }

    struct Changing;
    impl Memory<Buf> for Changing {
        type Offers = Vec<Option<Offer<Buf>>>;
        type Outputs = Vec<Option<Output<Buf>>>;
        type Values = Lists;
        type Vendors = Vec<Span>;
        type Scratch = Vec<u8>;
    }

    let builder = config().require_options(&[1, 3]);
    let full = memory(builder.layout());
    let left = Rc::new(Cell::new(usize::MAX));
    let arenas = Arenas::<Buf, Changing> {
        offers: full.offers,
        outputs: full.outputs,
        values: Lists(full.values, left.clone()),
        vendors: full.vendors,
        scratch: full.scratch,
    };
    let mut c = builder.build_in(Time::ZERO, arenas).unwrap();
    let e = Mix(0);
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(c.wake().unwrap(), &e));
    let Some(Output::Send(discover)) = c.give(&e) else {
        panic!("no DHCPDISCOVER")
    };
    left.set(2);
    c.take_below(c.now(), &e, message(2, discover.xid, &lease_options(600)))
        .unwrap();
    assert_eq!(c.phase(), Phase::Selecting);
}

//! What a client is refused for, and how its spans of time are counted.

use super::*;

#[test]
fn a_part_of_a_unit_counts_as_a_whole_one() {
    let c: C = config()
        .collect_offers(time::Duration::from_micros(1500))
        .nak_backoff_most(time::Duration::from_nanos(1))
        .bound_lease_least(time::Duration::from_millis(20_001))
        .build(Time(0))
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
        .build(Time(0))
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
    assert!(limits(1, 6).build::<Buf>(Time(0)).is_ok());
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
    assert!(of(&[7; 16]).build::<Buf>(Time(0)).is_ok());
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
    assert!(named.clone().build::<Buf>(Time(0)).is_ok());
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
    assert_eq!(
        refused(config().requested_lease(Duration::Seconds(u32::MAX))),
        BuildError::RequestedLease {
            seconds: u32::MAX,
            most: u32::MAX - 1
        }
    );
    assert!(
        config()
            .requested_lease(Duration::Infinity)
            .build::<Buf>(Time(0))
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

/// RFC 2131 section 4.4.4: the client may send to "the address of a DHCP
/// server" it knows: a host address.
#[test]
fn a_known_server_that_is_not_a_host_address_is_refused() {
    for address in [BROADCAST, 0] {
        assert_eq!(
            refused(config().known_server(address)),
            BuildError::KnownServer { address }
        );
    }
    assert!(config().known_server(SERVER).build::<Buf>(Time(0)).is_ok());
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
        .build::<Buf>(Time(0))
        .unwrap();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time(c.now().0 + 10_000), &e));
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

/// A builder with every list set.
fn with_lists() -> Builder<'static> {
    config()
        .client_id(ClientId::Octets(b"client"))
        .request_list(&[1, 3, 6])
        .vendor_class(b"mine")
        .recognized_vendors(&[b"first", b"", b"third"])
        .accept_servers(&[0xc000_0201, 0xc000_0202])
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
    assert!(builder.clone().build_in(Time(0), memory(size)).is_ok());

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
                builder.clone().build_in(Time(0), memory(wrong)).err(),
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
    let c = builder.build_in(Time(0), memory(size)).unwrap();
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

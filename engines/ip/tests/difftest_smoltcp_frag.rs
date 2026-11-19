mod support;

use support::*;

/// smoltcp src/iface/fragmentation.rs:420,436; RFC 1122 §3.3.2:
/// "The IP layer MUST implement reassembly of IP datagrams."
/// RFC 791 §2.3: "placing the data portion of each fragment in the relative position indicated by the fragment offset".
#[test]
fn multiple_fragments_in_order_reversed_and_shuffled() {
    let mut rng = Rng(0x73a9_f052_8c17);
    for count in 2..=16 {
        let data = udp(&payload(count * 32 - 11));
        let parts = fragments(&data, 32, false, 29);
        assert_eq!(parts.len(), count);
        for ordering in 0..3 {
            let mut order = (0..count).collect::<Vec<_>>();
            if ordering == 1 {
                order.reverse();
            }
            if ordering == 2 {
                rng.shuffle(&mut order);
            }
            let mut e = engine(config());
            for (at, index) in order.iter().enumerate() {
                receive4(&mut e, parts[*index].clone(), LinkCast::Unicast);
                if at + 1 < count {
                    silent(&mut e);
                }
            }
            delivered4(&mut e, &data);
        }
    }
}

/// smoltcp src/iface/fragmentation.rs:407; RFC 791 §3.2:
/// "In the case that two or more fragments contain the same data either identically or through a partial overlap".
/// The RFC's example uses the recent copy; the host may discard or deliver octets present in a received copy.
#[test]
fn overlapping_fragments_never_invent_payload_octets() {
    for reverse in [false, true] {
        let mut pieces = vec![(0, true, vec![0x31; 24]), (16, true, vec![0xc7; 24])];
        if reverse {
            pieces.reverse();
        }
        pieces.push((40, false, vec![0xe8; 11]));
        overlap4(17, &pieces);
    }
}

/// smoltcp src/iface/fragmentation.rs:452,461; RFC 1122 §3.3.2:
/// "The IP layer MUST implement reassembly of IP datagrams."
/// The configured slot limit bounds concurrent retained datagrams; completed payloads must belong to their own fragments.
#[test]
fn slot_limit_bounds_incomplete_datagrams_and_freed_slots_work() {
    let mut c = config();
    c.slots = 2;
    let mut e = engine(c);
    let data = (0..5).map(|id| vec![id as u8 + 1; 24]).collect::<Vec<_>>();
    for (id, bytes) in data.iter().enumerate() {
        let taken = e.step(Message::Packet4(
            buf(fragment4(id as u16, 0, true, &bytes[..16])),
            LinkCast::Unicast,
        ));
        if id < 2 {
            assert_taken(&mut e, taken);
        }
        silent(&mut e);
    }
    let mut completed = Vec::new();
    for (id, bytes) in data.iter().enumerate() {
        let _ = e.step(Message::Packet4(
            buf(fragment4(id as u16, 16, false, &bytes[16..])),
            LinkCast::Unicast,
        ));
        for o in outputs(&mut e) {
            match o {
                Output::Deliver(d, h) => {
                    assert_eq!(
                        (d.source, d.destination, d.protocol),
                        (Address::V4(PEER4), Address::V4(HOST4), 17)
                    );
                    assert_eq!(d.payload.bytes(), bytes);
                    assert!(!completed.contains(&id));
                    completed.push(id);
                    assert!(e.step(Message::ReleaseDelivery(h)));
                }
                other => panic!("unexpected {}", output_name(&other)),
            }
        }
    }
    assert!(
        completed.len() <= 2,
        "more first fragments retained than configured slots"
    );
    assert!(e.step(Message::Tick(u64::from(c.timeout4) + 1)));
    let _ = frames(&mut e);
    no_output(&mut e);
    let fresh = udp(b"a free slot must reassemble");
    for part in fragments(&fresh, 16, false, 99) {
        receive4(&mut e, part, LinkCast::Unicast);
    }
    delivered4(&mut e, &fresh);
}

/// smoltcp src/iface/fragmentation.rs:470; RFC 791 §3.2:
/// "The protocol module assembling fragments judges fragments to belong to the same datagram if they have the same source, destination, protocol, and Identifier."
#[test]
fn interleaved_reassemblies_keep_their_payloads_separate() {
    let mut e = engine(config());
    let datagrams = (0..8)
        .map(|id| udp(&[id as u8 + 19; 77]))
        .collect::<Vec<_>>();
    let parts = datagrams
        .iter()
        .enumerate()
        .map(|(id, data)| fragments(data, 24, false, id as u32 + 100))
        .collect::<Vec<_>>();
    for at in 0..parts[0].len() {
        for (id, packets) in parts.iter().enumerate().rev() {
            receive4(&mut e, packets[at].clone(), LinkCast::Unicast);
            if at + 1 == packets.len() {
                delivered4(&mut e, &datagrams[id]);
            } else {
                silent(&mut e);
            }
        }
    }
}

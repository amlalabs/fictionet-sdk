//! Differential tests of the neighbor table and the initial host state
//! against smoltcp 0.14's `iface::neighbor` cache tests and its
//! solicited-node tests, and against RFC 4861 and RFC 4862 timing rules.
//! smoltcp's cache is private to its crate, so its tests are ported as
//! scenarios on our public API: what each one checks that RFC 4861 also
//! requires is checked here; where smoltcp makes a choice the RFC leaves
//! open (it evicts the oldest entry of a full cache), the property our
//! choice must keep is checked instead.

use fictionet_core::Queue;
use fictionet_engine_link::neighbor::Neighbors;
use fictionet_engine_link::{
    ArpAging, InitialConfig, InitialDraws, InitialEvent, initial, link_local_address,
    solicited_node,
};

fn address(last: u8) -> [u8; 16] {
    let mut address = [0; 16];
    address[0] = 0xfe;
    address[1] = 0x80;
    address[15] = last;
    address
}

const MAC_A: [u8; 6] = [2, 0, 0, 0, 0, 0xa];
const MAC_B: [u8; 6] = [2, 0, 0, 0, 0, 0xb];

/// smoltcp `test_fill`: each learned neighbor gets a live row of its
/// own, and learning it again finds the same row.
#[test]
fn fill_gives_each_neighbor_its_row() {
    let mut table = Neighbors::<u32, 4, 2>::new();
    let rows: Vec<usize> = (1..=4)
        .map(|key| table.learn(address(key), MAC_A, None, 0).expect("room"))
        .collect();
    let mut distinct = rows.clone();
    distinct.sort_unstable();
    distinct.dedup();
    assert_eq!(distinct.len(), 4);
    for (key, row) in (1..=4).zip(&rows) {
        assert_eq!(table.learn(address(key), MAC_A, None, 1), Some(*row));
    }
}

/// smoltcp `test_replace`: a new link address for a known neighbor
/// replaces the old one in the same row (RFC 4861 section 7.2.3), and the
/// packets waiting there are still the row's.
#[test]
fn replace_keeps_the_row_and_its_packets() {
    let mut table = Neighbors::<u32, 2, 3>::new();
    let row = table.learn(address(1), MAC_A, None, 0).expect("room");
    table.retain(row, 10).expect("queue room");
    table.retain(row, 11).expect("queue room");
    assert_eq!(table.learn(address(1), MAC_B, None, 5), Some(row));
    assert_eq!(table.release(row), Some(10));
    assert_eq!(table.release(row), Some(11));
    assert_eq!(table.release(row), None);
}

/// smoltcp `test_evict` fills its cache and expects the oldest entry to
/// make way for a new one. RFC 4861 section 5.3 leaves the policy to the
/// node ("a node may need to garbage-collect old entries"); ours refuses
/// the new neighbor. The property both keep: the working set already in
/// the table survives, with its rows and queued packets.
#[test]
fn full_table_keeps_its_working_set() {
    let mut table = Neighbors::<u32, 3, 1>::new();
    let rows: Vec<usize> = (1..=3)
        .map(|key| table.learn(address(key), MAC_A, None, 0).expect("room"))
        .collect();
    for (packet, row) in rows.iter().enumerate() {
        table.retain(*row, packet as u32).expect("queue room");
    }
    assert_eq!(table.learn(address(9), MAC_B, None, 1), None);
    for (key, row) in (1..=3).zip(&rows) {
        assert_eq!(table.learn(address(key), MAC_A, None, 2), Some(*row));
    }
    for (packet, row) in rows.iter().enumerate() {
        assert_eq!(table.release(*row), Some(packet as u32));
    }
}

/// RFC 4861 section 7.2.2: the queue for an unresolved neighbor is
/// bounded; when it is full the packet comes back to the caller, and the
/// queued ones leave in the order they came, each once.
#[test]
fn queues_are_bounded_and_first_in_first_out() {
    let mut table = Neighbors::<u32, 2, 3>::new();
    let row = table.learn(address(1), MAC_A, None, 0).expect("room");
    for packet in 0..3 {
        assert_eq!(table.retain(row, packet), Ok(()));
    }
    assert_eq!(table.retain(row, 99), Err(99));
    for packet in 0..3 {
        assert_eq!(table.release(row), Some(packet));
    }
    assert_eq!(table.release(row), None);
    // A row that does not exist takes nothing and gives nothing.
    assert_eq!(table.retain(1 - row, 5), Err(5));
    assert_eq!(table.release(1 - row), None);
}

/// Confirming reachability (RFC 4861 section 7.3.1) never moves or loses
/// a row; one table's rows stay apart.
#[test]
fn confirming_keeps_rows() {
    let mut table = Neighbors::<u32, 4, 1>::new();
    let one = table.learn(address(1), MAC_A, Some(true), 0).expect("room");
    let two = table
        .learn(address(2), MAC_B, Some(false), 0)
        .expect("room");
    table.retain(two, 7).expect("queue room");
    table.confirm(address(1), 10, 30_000);
    table.confirm(address(3), 10, 30_000);
    assert_eq!(table.learn(address(1), MAC_A, None, 11), Some(one));
    assert_eq!(table.learn(address(2), MAC_B, None, 11), Some(two));
    assert_eq!(table.release(one), None);
    assert_eq!(table.release(two), Some(7));
}

/// smoltcp `test_solicited_node_addrs` and RFC 4291 section 2.7.1: the
/// group is ff02::1:ff00:0/104 with the address's low 24 bits.
#[test]
fn solicited_node_groups_match_the_reference_examples() {
    let words = |w: [u16; 8]| {
        let mut out = [0u8; 16];
        for (i, word) in w.iter().enumerate() {
            out[2 * i..2 * i + 2].copy_from_slice(&word.to_be_bytes());
        }
        out
    };
    for (address, group) in [
        (
            words([0xfe80, 0, 0, 0, 1, 2, 0, 2]),
            words([0xff02, 0, 0, 0, 0, 1, 0xff00, 0x0002]),
        ),
        (
            words([0xfe80, 0, 0, 0, 3, 4, 0, 0xffff]),
            words([0xff02, 0, 0, 0, 0, 1, 0xff00, 0xffff]),
        ),
        (
            words([0x2001, 0xdb8, 0, 0, 0, 0, 0x12ab, 0xcdef]),
            words([0xff02, 0, 0, 0, 0, 1, 0xffab, 0xcdef]),
        ),
    ] {
        assert_eq!(solicited_node(address), group);
    }
    assert_ne!(
        solicited_node(words([0xfe80, 0, 0, 0, 0, 0, 0, 3])),
        words([0xff02, 0, 0, 0, 0, 1, 0xff00, 0x0002])
    );
}

fn config(dad_transmits: u32) -> InitialConfig {
    InitialConfig {
        mac: [2, 0, 0x5e, 0, 0x53, 1],
        ipv4: vec![[192, 0, 2, 1]],
        arp_timeout: 60_000,
        arp_aging: ArpAging::Timeout,
        arp_request_interval: 1000,
        arp_poll_interval: 1000,
        arp_queue_capacity: 4,
        arp_request_hardware: [0; 6],
        interface_id: [0, 0, 0x5e, 0xff, 0xfe, 0, 0x53, 1],
        hardware_derived_id: true,
        dad_transmits,
        multicast_loopback: false,
        autoconfigure: true,
        default_hop_limit: 64,
        queue_capacity: 4,
        rs_limit: 3,
        router_capacity: 4,
        prefix_capacity: 4,
        slaac_capacity: 4,
        work_capacity: 16,
        output_capacity: 16,
        manual_mtu: None,
        idle_retention: 600_000,
    }
}

fn drain(mut queue: Queue<InitialEvent, 5>) -> Vec<InitialEvent> {
    let mut events = Vec::new();
    while let Some(event) = queue.pop() {
        events.push(event);
    }
    events
}

const ALL_NODES: [u8; 16] = [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

/// RFC 4862 sections 5.3 and 5.4.2 with DAD on: the link-local address
/// is fe80::/64 with the interface identifier; it stays tentative (no
/// Assigned event); all-nodes is joined and the solicited-node group is
/// listened to before any probe, the probe and the join waiting a random
/// delay of at most MAX_RTR_SOLICITATION_DELAY (1 s).
#[test]
fn start_with_duplicate_address_detection() {
    for draw in [0, 1, 999, 1000, 1001, u16::MAX] {
        let start = initial(
            config(1),
            InitialDraws {
                reachable: 0,
                router_solicitation: 0,
                dad: draw,
            },
        );
        let link_local = link_local_address(start.config.interface_id);
        assert_eq!(start.link_local, link_local);
        assert_eq!(&link_local[..8], &[0xfe, 0x80, 0, 0, 0, 0, 0, 0]);
        assert_eq!(&link_local[8..], &start.config.interface_id);
        assert!(start.dad_pending);
        assert!(start.dad_due <= 1000, "draw {draw}");
        let group = solicited_node(link_local);
        let found = drain(start.events);
        assert!(found.contains(&InitialEvent::Join(ALL_NODES)));
        assert!(found.contains(&InitialEvent::Listen(group)));
        assert!(!found.contains(&InitialEvent::Assigned(link_local)));
    }
}

/// RFC 4862 section 5.4 with DupAddrDetectTransmits zero: the address is
/// assigned at once, and its solicited-node group joined (RFC 4861
/// section 7.2.1).
#[test]
fn start_without_duplicate_address_detection() {
    let start = initial(
        config(0),
        InitialDraws {
            reachable: 0,
            router_solicitation: 0,
            dad: 500,
        },
    );
    assert!(!start.dad_pending);
    let group = solicited_node(start.link_local);
    let link_local = start.link_local;
    let found = drain(start.events);
    assert!(found.contains(&InitialEvent::Join(ALL_NODES)));
    assert!(found.contains(&InitialEvent::Join(group)));
    assert!(found.contains(&InitialEvent::Assigned(link_local)));
}

/// RFC 4861 section 6.3.2: ReachableTime is drawn between
/// MIN_RANDOM_FACTOR (0.5) and MAX_RANDOM_FACTOR (1.5) times
/// BaseReachableTime (30 s); section 6.3.7: the first Router Solicitation
/// waits between 0 and MAX_RTR_SOLICITATION_DELAY (1 s). Every draw lands
/// in those ranges, and both ends are reachable.
#[test]
fn random_timers_stay_in_their_ranges() {
    let mut reachable = Vec::new();
    let mut solicitation = Vec::new();
    for draw in (0..=u16::MAX).step_by(97).chain([30_000, 1000, u16::MAX]) {
        let start = initial(
            config(1),
            InitialDraws {
                reachable: draw,
                router_solicitation: draw,
                dad: draw,
            },
        );
        assert!((15_000..=45_000).contains(&start.reachable_time), "{draw}");
        assert!(start.rs_due <= 1000, "{draw}");
        reachable.push(start.reachable_time);
        solicitation.push(start.rs_due);
    }
    assert_eq!(reachable.iter().min(), Some(&15_000));
    assert_eq!(reachable.iter().max(), Some(&45_000));
    assert_eq!(solicitation.iter().min(), Some(&0));
    assert_eq!(solicitation.iter().max(), Some(&1000));
}

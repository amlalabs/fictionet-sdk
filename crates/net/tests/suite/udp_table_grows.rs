//! On a heap, UDP sockets are not limited in number: the table takes more
//! memory when it is full, and a refusal changes nothing.

use std::env;
use std::net::Ipv4Addr;
use std::process::Command;

use fictionet_core::Cidr;
use fictionet_net::error::BindError;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

use super::allocator::{Ledger, builder};

const UDP: UdpBuffers = UdpBuffers::new();

const ADDRESS: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 1);

fn network<'l>(ledger: &'l Ledger, device: &mut Loopback) -> OwnedNet<&'l Ledger> {
    let mut net: Net<_, _, _, _> = builder()
        .allocator(ledger)
        .build(device, Instant::ZERO)
        .expect("a network");
    net.set_ip_addrs(&[Cidr::new(ADDRESS.into(), 24).expect("a prefix")])
        .expect("an address");
    net
}

#[test]
fn sockets_past_the_first_room_open_and_carry_data() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    // A datagram waits in the first socket while the table moves.
    let first = net
        .bind_udp(7000, UDP, UdpOptions::new())
        .expect("a socket");
    net.udp_mut(&first)
        .send_to(b"early", (ADDRESS, 7019))
        .expect("room to send");
    let rest: Vec<_> = (7001..7020)
        .map(|port| {
            net.bind_udp(port, UDP, UdpOptions::new())
                .expect("a socket")
        })
        .collect();
    for _ in 0..4 {
        net.poll(Instant::ZERO, &mut device);
    }
    let mut octets = [0; 9];
    let (len, from) = net
        .udp_mut(&rest[18])
        .recv_from(&mut octets)
        .expect("the datagram");
    assert_eq!(
        (&octets[..len], from.endpoint().port),
        (&b"early"[..], 7000)
    );
    drop(net);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_refused_request_leaves_the_sockets_as_they_were() {
    // The third socket needs room in two tables and four blocks for its queues.
    for granted in 0..6 {
        let ledger = Ledger::new(usize::MAX);
        let mut device = Loopback::new(Medium::Ip);
        let mut net = network(&ledger, &mut device);
        let one = net
            .bind_udp(7000, UDP, UdpOptions::new())
            .expect("a socket");
        let _two = net
            .bind_udp(7001, UDP, UdpOptions::new())
            .expect("a socket");
        ledger.grant(granted);
        assert_eq!(
            net.bind_udp(7002, UDP, UdpOptions::new()).err(),
            Some(BindError::Full),
            "{granted}"
        );
        net.udp_mut(&one)
            .send_to(b"still", (ADDRESS, 7001))
            .expect("the open sockets work");
        ledger.grant(usize::MAX);
        let _three = net
            .bind_udp(7002, UDP, UdpOptions::new())
            .expect("a later request is granted");
        drop(net);
        assert_eq!(ledger.live(), 0);
    }
}

#[test]
fn a_table_that_can_not_double_grows_by_one() {
    // The third socket needs room in two tables. Each asks for twice as much
    // first, and then for one place.
    for granted in [0, 1] {
        let ledger = Ledger::new(usize::MAX);
        let mut device = Loopback::new(Medium::Ip);
        let mut net = network(&ledger, &mut device);
        let _one = net
            .bind_udp(7000, UDP, UdpOptions::new())
            .expect("a socket");
        let _two = net
            .bind_udp(7001, UDP, UdpOptions::new())
            .expect("a socket");
        ledger.refuse_one_after(granted);
        assert!(
            net.bind_udp(7002, UDP, UdpOptions::new()).is_ok(),
            "{granted}"
        );
    }
}

#[test]
fn a_copy_and_its_original_grow_apart() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    // Three sockets in a table that grew to four places.
    let first = net
        .bind_udp(7000, UDP, UdpOptions::new())
        .expect("a socket");
    let mut last = first.clone();
    for port in 7001..7003 {
        last = net
            .bind_udp(port, UDP, UdpOptions::new())
            .expect("a socket");
    }
    let before = ledger.live();
    let mut copy = net.clone();
    assert_eq!(ledger.live(), 2 * before, "a block for each block");

    // The copy has the fourth place too: a socket takes its four queues only.
    ledger.grant(4);
    let own = copy
        .bind_udp(7003, UDP, UdpOptions::new())
        .expect("the place was copied");
    ledger.grant(usize::MAX);
    // The original does not see that port. Both go on past their places.
    for port in 7003..7010 {
        let _more = net
            .bind_udp(port, UDP, UdpOptions::new())
            .expect("a socket of the original");
    }
    for port in 7010..7020 {
        let _more = copy
            .bind_udp(port, UDP, UdpOptions::new())
            .expect("a socket of the copy");
    }
    let _same = net
        .bind_udp(7010, UDP, UdpOptions::new())
        .expect("only the copy has this port");

    // Octets sent in the original arrive there, and not in the copy.
    net.udp_mut(&first)
        .send_to(b"one", (ADDRESS, 7002))
        .expect("room to send");
    copy.udp_mut(&first)
        .send_to(b"copy", (ADDRESS, 7003))
        .expect("room to send");
    let mut other = Loopback::new(Medium::Ip);
    for _ in 0..4 {
        net.poll(Instant::ZERO, &mut device);
        copy.poll(Instant::ZERO, &mut other);
    }
    let mut octets = [0; 9];
    assert!(copy.udp_mut(&last).recv_from(&mut octets).is_err());
    let (len, _) = net.udp_mut(&last).recv_from(&mut octets).expect("one");
    assert_eq!(&octets[..len], b"one");

    drop(net);
    let (len, _) = copy.udp_mut(&own).recv_from(&mut octets).expect("copy");
    assert_eq!(&octets[..len], b"copy", "the copy outlives the original");
    drop(copy);
    assert_eq!(ledger.live(), 0, "each block went back once");
}

/// `clone` has no way to say that it was refused. It ends the program, whichever
/// request is refused, and never gives a network with less in it.
#[test]
fn a_copy_that_is_refused_ends_the_program() {
    const GRANTED: &str = "REQUESTS_GRANTED_TO_THE_COPY";
    let ledger = Ledger::new(usize::MAX);
    let net = network(&ledger, &mut Loopback::new(Medium::Ip));
    let requests = ledger.live();
    if let Ok(granted) = env::var(GRANTED) {
        ledger.grant(granted.parse().expect("a number"));
        drop(net.clone());
        return;
    }
    for granted in 0..=requests {
        let test = "suite::udp_table_grows::a_copy_that_is_refused_ends_the_program";
        let run = Command::new(env::current_exe().expect("this program"))
            .args(["--exact", test, "--nocapture"])
            .env(GRANTED, granted.to_string())
            .output()
            .expect("it runs");
        let told = String::from_utf8_lossy(&run.stderr);
        let refused = granted < requests;
        assert_eq!(run.status.success(), !refused, "{granted}: {told}");
        assert_eq!(told.contains("memory allocation of"), refused, "{told}");
    }
}

#[test]
fn a_port_in_use_leaves_the_new_place_free() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let mut net = network(&ledger, &mut device);
    let _one = net
        .bind_udp(7000, UDP, UdpOptions::new())
        .expect("a socket");
    let _two = net
        .bind_udp(7001, UDP, UdpOptions::new())
        .expect("a socket");
    // The table grows for this socket before its port is refused.
    assert_eq!(
        net.bind_udp(7000, UDP, UdpOptions::new()).err(),
        Some(BindError::InUse)
    );
    // The buffers of one socket are all that is asked for now.
    ledger.grant(4);
    let _three = net
        .bind_udp(7002, UDP, UdpOptions::new())
        .expect("the place is there");
    assert_eq!(
        net.bind_udp(7003, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
}

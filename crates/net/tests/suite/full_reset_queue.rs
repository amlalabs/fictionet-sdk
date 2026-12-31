//! Resets to silent hosts fill TCP's queue of replies. What another host waits
//! for still goes.

use fictionet_core::{Cidr, Endpoint};
use fictionet_interface_byte_stream::socket::TcpSocketFacade;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet, TcpStream};

use super::ninth_lookup::{asked_for, reply};
use super::no_neighbour_place_free::{frames, on_link, put};
use super::pair::{ipv4, ones};
use super::support::fixed_pipe::FixedPipe;

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(16).bytes(8192);

fn host(last: u8, port: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .tcp_capacity(3)
        .udp_capacity(1)
        .neighbors(fictionet_layer_link::NEIGHBOURS)
        .build(port, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(on_link(false, last), 24).unwrap()])
        .unwrap();
    net
}

/// A SYN of the host `last` to a port of host 1 that nobody listens on.
fn syn(last: u8) -> Vec<u8> {
    let (from, to) = ([10, 0, 0, last], [10, 0, 0, 1]);
    let mut tcp = vec![
        15, 160, 0, 9, 0, 0, 0, 1, 0, 0, 0, 0, 0x50, 2, 64, 0, 0, 0, 0, 0,
    ];
    let sum = ones(&[&from, &to, &[0, 6, 0, 20], &tcp]);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    let mut frame = vec![2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, last, 8, 0];
    frame.extend_from_slice(&ipv4(6, 1, 0, from, to, 40));
    frame.extend_from_slice(&tcp);
    frame.resize(60, 0);
    frame
}

/// Two hosts, their ports, and the connection the program of host 1 holds.
struct Given {
    one: OwnedNet,
    two: OwnedNet,
    port1: FixedPipe,
    port2: FixedPipe,
    kept: TcpStream,
    now: Instant,
}

/// Host 2 gave its connection to port 80 of host 1 up, and its reset was lost.
/// A listener of host 1 waits for the next one.
fn given_up() -> Given {
    let (mut port1, mut port2) = FixedPipe::pair();
    let (mut one, mut two) = (host(1, &mut port1), host(2, &mut port2));
    let mut listener = one.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let _second = one.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    let old = two
        .connect(server(), 10_001, TCP, TcpOptions::new())
        .unwrap();
    let mut now = Instant::ZERO;
    for _ in 0..100 {
        two.poll(now, &mut port2);
        one.poll(now, &mut port1);
        now += Duration::from_millis(10);
    }
    let kept = one.accept(&mut listener).unwrap().expect("the connection");
    two.abort(old).unwrap();
    two.poll(now, &mut port2);
    drop(frames(&mut port1));
    Given {
        one,
        two,
        port1,
        port2,
        kept,
        now,
    }
}

fn server() -> Endpoint {
    Endpoint::new(on_link(false, 1), 80)
}

/// The program of host 1 aborts the old connection while the resets to `silent`
/// hosts wait for a link address, and host 2 dials again from the same port.
fn redialled(silent: u8) -> Vec<(i64, u8)> {
    let mut given = given_up();
    for last in (100..).take(usize::from(silent)) {
        put(&mut given.port2, &syn(last));
    }
    given.one.poll(given.now, &mut given.port1);
    drop(frames(&mut given.port2));
    given.one.tcp_mut(&given.kept).abort();
    let _new = given
        .two
        .connect(server(), 10_001, TCP, TcpOptions::new())
        .unwrap();
    first_two(&mut given)
}

/// The first two segments that host 1 sends host 2: the milliseconds from now,
/// and the flags. Host 2 hears no answer, so that it goes on sending its SYN.
fn first_two(given: &mut Given) -> Vec<(i64, u8)> {
    let start = given.now;
    let mut sent = Vec::new();
    while sent.len() < 2 {
        given.two.poll(given.now, &mut given.port2);
        given.one.poll(given.now, &mut given.port1);
        for frame in frames(&mut given.port2) {
            if frame[12..14] == [8, 0] && frame[30..34] == [10, 0, 0, 2] {
                sent.push((
                    given.now.total_millis() - start.total_millis(),
                    frame[47] & 0x3f,
                ));
            }
        }
        given.now += Duration::from_millis(10);
    }
    sent
}

/// The queue has four places. With one free, the reset owed for the pair and
/// the SYN,ACK leave at once. With none free the SYN is dropped, and once the
/// silent hosts are given up the reset leaves, and the next SYN is answered.
#[test]
fn a_syn_is_answered_after_the_reset_owed_for_its_pair() {
    for silent in 0..=3 {
        assert_eq!(redialled(silent), [(0, 0x04), (0, 0x12)], "{silent}");
    }
    for silent in 4..=8 {
        assert_eq!(redialled(silent), [(3000, 0x04), (7000, 0x12)], "{silent}");
    }
}

/// Host 1 has lost the link address of host 2 when its program aborts the old
/// connection, and the answer to its request comes in the millisecond in which
/// host 2 dials again.
#[test]
fn a_reset_that_waited_for_a_link_address_leaves_first() {
    let mut given = given_up();
    let _new = given
        .two
        .connect(server(), 10_001, TCP, TcpOptions::new())
        .unwrap();
    given.two.poll(given.now, &mut given.port2);
    let dial = frames(&mut given.port1);
    assert_eq!(dial.len(), 1);
    // Other hosts take every place of the ARP table.
    let udp = given.one.bind_udp(9, UDP, UdpOptions::new()).unwrap();
    for last in (100..).take(fictionet_layer_link::NEIGHBOURS) {
        let to = Endpoint::new(on_link(false, last), 9000);
        given.one.udp_mut(&udp).send_to(b"a", to).unwrap();
        given.one.poll(given.now, &mut given.port1);
        put(&mut given.port2, &reply(last, [2, 0, 0, 0, 1, last]));
        given.one.poll(given.now, &mut given.port1);
        drop(frames(&mut given.port2));
    }
    given.now += Duration::from_secs(2);
    given.one.tcp_mut(&given.kept).abort();
    given.one.poll(given.now, &mut given.port1);
    let asked: Vec<_> = frames(&mut given.port2)
        .iter()
        .map(|f| asked_for(f))
        .collect();
    assert_eq!(asked, [Some(2)]);
    put(&mut given.port2, &reply(2, [2, 0, 0, 0, 0, 2]));
    put(&mut given.port2, &dial[0]);
    given.one.poll(given.now, &mut given.port1);
    let sent: Vec<_> = frames(&mut given.port2)
        .iter()
        .map(|f| f[47] & 0x3f)
        .collect();
    assert_eq!(sent, [0x04, 0x12]);
}

/// Host 1 gives the old connection up, 10 s after host 2 fell silent, in the
/// call that takes the new SYN of host 2. The reset of that keep-alive timer
/// leaves first too, and without a place for it the SYN is dropped.
#[test]
fn a_syn_is_answered_after_the_reset_of_a_timer_due_with_it() {
    for (silent, expected) in [
        (3, [(0, 0x04), (0, 0x12)]),
        (4, [(2500, 0x04), (3000, 0x12)]),
    ] {
        let mut given = given_up();
        let keep_alive = TcpOptions::new().keep_alive(Some(Duration::from_secs(1)));
        given
            .one
            .tcp_mut(&given.kept)
            .set_options(keep_alive)
            .unwrap();
        let dial = given.now + Duration::from_secs(10);
        while given.now < dial {
            if given.now + Duration::from_millis(500) == dial {
                for last in (100..).take(silent) {
                    put(&mut given.port2, &syn(last));
                }
            }
            given.one.poll(given.now, &mut given.port1);
            drop(frames(&mut given.port2));
            given.now += Duration::from_millis(1);
        }
        let _new = given
            .two
            .connect(server(), 10_001, TCP, TcpOptions::new())
            .unwrap();
        assert_eq!(first_two(&mut given), expected, "{silent}");
    }
}

//! A listener's backlog on a machine: the connections done with their
//! handshake that wait for the program to take them, which the program's
//! node pays for while they wait, and what the machine answers once as
//! many wait as the backlog allows.

use crate::stdlib::network::state::Queued;

use super::*;

/// The flags and sequence number of each TCP segment among what came back
/// on the cable that the server sent to the scanner's `port`, in order.
fn to_scanner(world: &World<Web, Proc<Kinds>>, port: u16) -> Vec<(u8, u32)> {
    world
        .state()
        .returned
        .iter()
        .filter_map(|packet| {
            let ip = Header::parse_whole(packet)?;
            let t = packet.get(ip.payload)?;
            let to = u16::from_be_bytes([t[2], t[3]]);
            (ip.protocol == protocol::TCP && ip.src == SERVER && to == port)
                .then(|| (t[13], u32::from_be_bytes([t[4], t[5], t[6], t[7]])))
        })
        .collect()
}

/// The sequence number of the server's SYN-ACK to the scanner's `port`, if
/// it sent one.
fn syn_ack(world: &World<Web, Proc<Kinds>>, port: u16) -> Option<u32> {
    to_scanner(world, port)
        .into_iter()
        .find(|&(flags, _)| flags & 0x17 == 0x12)
        .map(|(_, seq)| seq)
}

/// Whether the server reset the scanner's `port`.
fn reset(world: &World<Web, Proc<Kinds>>, port: u16) -> bool {
    to_scanner(world, port)
        .iter()
        .any(|&(flags, _)| flags & 0x04 != 0)
}

/// The scanner's SYN from `port`.
fn syn(port: u16) -> Packet {
    segment(
        SocketAddr::new(SCANNER, port),
        SocketAddr::new(SERVER, WEB),
        1000,
        0x02,
    )
}

/// The scanner's ACK from `port` of the SYN-ACK whose sequence number is
/// `iss`, which finishes the handshake.
fn ack(port: u16, iss: u32) -> Packet {
    acking(
        SocketAddr::new(SCANNER, port),
        SocketAddr::new(SERVER, WEB),
        1001,
        iss.wrapping_add(1),
        0x10,
    )
}

/// The scanner's RST from `port`, in the window of a finished handshake.
fn rst(port: u16) -> Packet {
    segment(
        SocketAddr::new(SCANNER, port),
        SocketAddr::new(SERVER, WEB),
        1001,
        0x04,
    )
}

/// The port the server's program listens on.
fn web(world: &World<Web, Proc<Kinds>>) -> Port {
    Port {
        machine: world.state().server,
        protocol: Protocol::Tcp,
        number: WEB,
    }
}

/// Has the scanner open a connection from `port` and finish its handshake,
/// if the server answers its SYN. Gives whether it did.
fn finish(world: &mut World<Web, Proc<Kinds>>, port: u16) -> bool {
    send(world, vec![syn(port)]);
    let Some(iss) = syn_ack(world, port) else {
        return false;
    };
    send(world, vec![ack(port, iss)]);
    true
}

#[test]
fn a_listener_that_never_takes_holds_no_more_than_its_backlog_as_connections_finish_and_reset() {
    let mut world = listening(Listening {
        backlog: 4,
        takes: false,
        ..Listening::default()
    });
    let before = world.live();
    let ports = 50_000..50_012;
    for port in ports.clone() {
        if finish(&mut world, port) {
            send(&mut world, vec![rst(port)]);
        }
    }
    let web = web(&world);
    assert_eq!(world.state().network.accepted(&web), 4);
    let answered: Vec<u16> = ports
        .clone()
        .filter(|&port| syn_ack(&world, port).is_some())
        .collect();
    assert_eq!(
        answered,
        [50_000, 50_001, 50_002, 50_003],
        "a SYN past the full backlog opens nothing"
    );
    assert!(
        ports.clone().skip(4).all(|port| !reset(&world, port)),
        "a listener that does not reset a full queue drops the SYN"
    );
    // The connections reset, and their procs ended. They still wait to
    // be taken, as Linux keeps a reset connection in its accept queue.
    assert_eq!(world.live(), before);
}

#[test]
fn a_syn_past_a_full_backlog_gets_a_reset_from_a_listener_that_says_so() {
    let mut world = listening(Listening {
        backlog: 2,
        reset_full_queue: true,
        takes: false,
        ..Listening::default()
    });
    let ports = 50_100..50_104;
    for port in ports.clone() {
        finish(&mut world, port);
    }
    assert_eq!(world.state().network.accepted(&web(&world)), 2);
    for port in ports.skip(2) {
        assert_eq!(syn_ack(&world, port), None);
        assert!(reset(&world, port), "the SYN from {port} is reset");
    }
}

#[test]
fn half_open_connections_reserve_the_backlog_before_any_ack_arrives() {
    let mut world = listening(Listening {
        backlog: 2,
        takes: false,
        ..Listening::default()
    });
    let ports = [50_200, 50_201, 50_202];
    let before = world.live();
    send(&mut world, ports.iter().map(|&port| syn(port)).collect());
    let port = web(&world);
    assert_eq!(world.state().network.pending(&port), 2);
    assert_eq!(world.state().network.accepted(&port), 0);
    assert_eq!(world.live(), before + 2);
    assert_eq!(syn_ack(&world, ports[2]), None);
    assert!(
        !world
            .state()
            .network
            .handshaking(&scanned(&world, ports[2]))
    );
    let acknowledgments = ports[..2]
        .iter()
        .map(|&port| ack(port, syn_ack(&world, port).expect("reserved SYN answered")))
        .collect();
    send(&mut world, acknowledgments);
    assert_eq!(world.state().network.pending(&port), 2);
    assert_eq!(world.state().network.accepted(&port), 2);
    assert!(!reset(&world, ports[2]));
}

#[test]
fn the_listeners_node_pays_for_each_connection_it_has_not_taken() {
    // The program's inbox has a node of its own, with room for three
    // rings, and the backlog has room for many more.
    let rings = Listening {
        backlog: 16,
        takes: false,
        rings: Some(3 * std::mem::size_of::<(ProcId, Queued<()>)>()),
        ..Listening::default()
    };
    let mut world = listening(rings);
    let before = world.live();
    let ports = 50_300..50_305;
    for port in ports.clone() {
        let completed = finish(&mut world, port);
        assert_eq!(
            completed,
            port < 50_303,
            "only paid accept places answer SYNs"
        );
    }
    assert_eq!(world.state().network.accepted(&web(&world)), 3);
    for port in ports.skip(3) {
        assert!(
            reset(&world, port),
            "the program's node has no room for {port}"
        );
    }
    // The three it holds live on, and those it had no room for ended.
    assert_eq!(world.live(), before + 3);

    // A program that takes each connection gives each ring back, so the
    // same node has room for every one.
    let mut world = listening(Listening {
        takes: true,
        ..rings
    });
    let ports = 50_400..50_405;
    for port in ports.clone() {
        assert!(finish(&mut world, port));
    }
    assert_eq!(world.state().accepted.len(), ports.len());
    assert!(ports.clone().all(|port| !reset(&world, port)));
}

#[derive(Debug)]
struct Cookies;
impl crate::stdlib::network::tcp::SynCookies for Cookies {
    fn issue(
        &self,
        input: &crate::stdlib::network::tcp::CookieInput<'_>,
    ) -> crate::stdlib::network::tcp::CookieReply {
        let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, input.key);
        let mut bytes = Vec::new();
        crate::stdlib::network::tcp::socket::put_ends(&mut bytes, [input.local, input.remote]);
        bytes.extend_from_slice(&input.sequence.to_be_bytes());
        bytes.extend_from_slice(&(input.now.as_secs() / 37).to_be_bytes());
        let tag = ring::hmac::sign(&key, &bytes);
        crate::stdlib::network::tcp::CookieReply {
            sequence: u32::from_be_bytes(tag.as_ref()[..4].try_into().unwrap()),
            options: Vec::new(),
            ecn: false,
        }
    }
    fn validate(
        &self,
        input: &crate::stdlib::network::tcp::CookieInput<'_>,
        cookie: u32,
    ) -> Option<crate::stdlib::network::tcp::CookieState> {
        (self.issue(input).sequence == cookie).then_some(crate::stdlib::network::tcp::CookieState {
            mss: 536,
            scale: None,
            sack: false,
            ecn: false,
            timestamp: None,
        })
    }
}

#[test]
fn cookies_admit_a_real_peer_without_discarding_kept_handshakes() {
    let mut world = listening(Listening {
        backlog: 2,
        takes: false,
        cookies: Some(&Cookies),
        ..Listening::default()
    });
    send(&mut world, vec![syn(51000), syn(51001), syn(51002)]);
    let port = web(&world);
    assert_eq!(world.state().network.pending(&port), 2);
    let first = syn_ack(&world, 51000).unwrap();
    let second = syn_ack(&world, 51001).unwrap();
    let cookie = syn_ack(&world, 51002).unwrap();
    send(&mut world, vec![ack(51002, cookie)]);
    assert_eq!(world.state().network.accepted(&port), 1);
    send(&mut world, vec![ack(51000, first)]);
    assert_eq!(world.state().network.accepted(&port), 2);
    assert_eq!(world.state().network.pending(&port), 3);
    send(&mut world, vec![ack(51001, second)]);
    assert_eq!(
        world.state().network.accepted(&port),
        2,
        "a kept ACK cannot overflow the accept backlog"
    );
    assert!(
        !reset(&world, 51001),
        "the existing handshake remains available"
    );
    world.state_mut().listening.takes = true;
    world.ring(world.state().program_proc.unwrap());
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!(world.state().accepted.len(), 3);
    assert_eq!(
        world
            .state()
            .accepted
            .iter()
            .map(|accepted| accepted.flow.remote.port())
            .collect::<Vec<_>>(),
        [51002, 51000, 51001]
    );
    assert_eq!(world.state().network.pending(&port), 0);
}

fn send_now(world: &mut World<Web, Proc<Kinds>>, packets: Vec<Packet>) {
    world.spawn(None, Proc::Own(Own::Send(packets)));
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
}

#[test]
fn unanswered_syns_from_many_addresses_leave_nothing_behind() {
    let mut world = listening(Listening {
        backlog: 1000,
        takes: false,
        ..Listening::default()
    });
    let before = world.live();
    let port = web(&world);
    let packets = (0..1000u32)
        .map(|n| {
            segment(
                SocketAddr::new(Ipv4Addr::from(0x0b000000 + n).into(), 4000),
                SocketAddr::new(SERVER, WEB),
                7,
                2,
            )
        })
        .collect();
    send_now(&mut world, packets);
    assert_eq!(world.live(), before + 1000);
    assert_eq!(world.state().network.pending(&port), 1000);
    assert_eq!(world.state().network.accepted(&port), 0);
    let until = world.now() + Settings::default().handshake_timeout + Duration::from_secs(1);
    run_until(&mut world, until);
    assert_eq!(world.live(), before);
    assert_eq!(world.state().network.pending(&port), 0);
    assert_eq!(world.state().network.accepted(&port), 0);
    for n in 0..1000u32 {
        let flow = Flow {
            port,
            local: SERVER,
            remote: SocketAddr::new(Ipv4Addr::from(0x0b000000 + n).into(), 4000),
        };
        assert!(world.state().network.connection(&flow).is_none());
        assert_eq!(
            world.state().network.pending_peer(&port, flow.remote.ip()),
            0
        );
    }
}

#[test]
fn a_burst_of_reset_handshakes_leaves_no_pool_of_sockets() {
    let mut world = listening(Listening {
        backlog: 1000,
        takes: false,
        ..Listening::default()
    });
    let before = world.live();
    let port = web(&world);
    for _ in 0..2 {
        send_now(
            &mut world,
            (0..1000u32)
                .map(|n| {
                    segment(
                        SocketAddr::new(Ipv4Addr::from(0x0b000000 + n).into(), 4000),
                        SocketAddr::new(SERVER, WEB),
                        7,
                        2,
                    )
                })
                .collect(),
        );
        assert_eq!(world.live(), before + 1000);
        assert_eq!(world.state().network.pending(&port), 1000);
        send_now(
            &mut world,
            (0..1000u32)
                .map(|n| {
                    segment(
                        SocketAddr::new(Ipv4Addr::from(0x0b000000 + n).into(), 4000),
                        SocketAddr::new(SERVER, WEB),
                        8,
                        4,
                    )
                })
                .collect(),
        );
        assert_eq!(world.live(), before);
        assert_eq!(world.state().network.pending(&port), 0);
    }
}

#[test]
fn retransmitted_syn_reuses_the_existing_connection() {
    let mut world = listening(Listening {
        takes: false,
        ..Listening::default()
    });
    let before = world.live();
    send_now(&mut world, vec![syn(52000)]);
    let flow = scanned(&world, 52000);
    let route = world.state().network.connection(&flow).unwrap();
    let sequence = syn_ack(&world, 52000).unwrap();
    for _ in 0..4 {
        send_now(&mut world, vec![syn(52000)]);
        assert_eq!(world.live(), before + 1);
        assert_eq!(world.state().network.connection(&flow), Some(route));
        assert_eq!(world.state().network.pending(&web(&world)), 1);
        assert!(
            to_scanner(&world, 52000)
                .iter()
                .filter(|(flags, _)| flags & 0x17 == 0x12)
                .all(|(_, seq)| *seq == sequence)
        );
    }
}

#[test]
fn syns_from_no_hosts_address_get_nothing_even_when_cookies_are_used() {
    let mut world = listening(Listening {
        backlog: 1,
        takes: false,
        cookies: Some(&Cookies),
        ..Listening::default()
    });
    send_now(&mut world, vec![syn(52010)]);
    let before = world.live();
    for source in ["0.0.0.0", "224.0.0.1", "239.1.2.3", "255.255.255.255"] {
        let source: IpAddr = source.parse().unwrap();
        send_now(
            &mut world,
            vec![segment(
                SocketAddr::new(source, 52011),
                SocketAddr::new(SERVER, WEB),
                7,
                2,
            )],
        );
        assert!(world.state().returned.iter().all(|packet|Header::parse_whole(packet).is_none_or(|header|header.dst!=source)));
    }
    assert_eq!(world.live(), before);
    assert_eq!(world.state().network.pending(&web(&world)), 1);
    send_now(&mut world, vec![syn(52012)]);
    assert!(syn_ack(&world, 52012).is_some());
    assert_eq!(world.live(), before, "a cookie holds no connection state");
}

#[test]
fn a_handshake_restarted_in_one_batch_uses_fresh_connection_state() {
    let mut world = listening(Listening {
        takes: false,
        ..Listening::default()
    });
    let peer = SocketAddr::new(SCANNER, 52020);
    let local = SocketAddr::new(SERVER, WEB);
    send_now(
        &mut world,
        vec![
            segment(peer, local, 100, 2),
            segment(peer, local, 101, 4),
            segment(peer, local, 300, 2),
        ],
    );
    let flow = scanned(&world, peer.port());
    let post = world
        .state()
        .network
        .connection(&flow)
        .expect("the replacement owns the flow");
    let sequence = to_scanner(&world, peer.port())
        .into_iter()
        .rev()
        .find(|(flags, _)| flags & 0x17 == 0x12)
        .expect("the replacement answered its SYN")
        .1;
    send_now(
        &mut world,
        vec![acking(peer, local, 301, sequence.wrapping_add(1), 16)],
    );
    assert_eq!(world.state().network.connection(&flow), Some(post));
    assert_eq!(world.state().network.accepted(&web(&world)), 1);
    assert_eq!(
        world.state().network.pending_peer(&web(&world), peer.ip()),
        0
    );
    assert!(
        !reset(&world, peer.port()),
        "the new handshake was not reported reset"
    );
}

#[test]
fn resetting_one_handshake_in_a_batch_does_not_reset_another_peer() {
    let mut world = listening(Listening {
        takes: false,
        ..Listening::default()
    });
    let first = SocketAddr::new(SCANNER, 52030);
    let second = SocketAddr::new("198.51.100.10".parse().unwrap(), 52031);
    let local = SocketAddr::new(SERVER, WEB);
    send_now(
        &mut world,
        vec![
            segment(first, local, 100, 2),
            segment(first, local, 101, 4),
            segment(second, local, 500, 2),
        ],
    );
    assert_eq!(
        world.state().network.pending_peer(&web(&world), first.ip()),
        0
    );
    assert_eq!(
        world
            .state()
            .network
            .pending_peer(&web(&world), second.ip()),
        1
    );
    let sequence = syn_ack(&world, second.port()).unwrap();
    send_now(
        &mut world,
        vec![acking(second, local, 501, sequence.wrapping_add(1), 16)],
    );
    assert_eq!(world.state().network.accepted(&web(&world)), 1);
    assert_eq!(
        world
            .state()
            .network
            .pending_peer(&web(&world), second.ip()),
        0
    );
    assert!(!reset(&world, second.port()));
}

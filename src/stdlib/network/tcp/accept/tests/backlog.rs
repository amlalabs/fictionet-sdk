//! A listener's backlog on a machine: the connections done with their
//! handshake that wait for the program to take them, which the program's
//! node pays for while they wait, and what the machine answers once as
//! many wait as the backlog allows.

use fictionet::PACKET_COST;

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
fn an_ack_that_would_finish_a_handshake_past_a_full_backlog_is_dropped_and_the_handshake_waits() {
    let mut world = listening(Listening {
        backlog: 2,
        takes: false,
        ..Listening::default()
    });
    let ports = [50_200, 50_201, 50_202];
    // Each SYN finds room, so each gets its SYN-ACK.
    send(&mut world, ports.iter().map(|&port| syn(port)).collect());
    let iss: Vec<u32> = ports
        .iter()
        .map(|&port| syn_ack(&world, port).expect("a SYN-ACK"))
        .collect();
    send(
        &mut world,
        ports
            .iter()
            .zip(&iss)
            .map(|(&port, &iss)| ack(port, iss))
            .collect(),
    );
    assert_eq!(world.state().network.accepted(&web(&world)), 2);
    let last = scanned(&world, ports[2]);
    assert!(
        world.state().network.handshaking(&last),
        "the third handshake waits for room"
    );
    assert!(!reset(&world, ports[2]));
}

#[test]
fn the_listeners_node_pays_for_each_connection_it_has_not_taken() {
    // The program's inbox has a node of its own, with room for three
    // rings, and the backlog has room for many more.
    let rings = Listening {
        backlog: 16,
        takes: false,
        rings: Some(3 * PACKET_COST),
        ..Listening::default()
    };
    let mut world = listening(rings);
    let before = world.live();
    let ports = 50_300..50_305;
    for port in ports.clone() {
        assert!(finish(&mut world, port), "the SYN from {port} is answered");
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

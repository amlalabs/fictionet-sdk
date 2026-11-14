//! A machine of a run in a fabric, with a client from outside it: a task
//! listens on the machine and takes what it accepts, and a listener's
//! stack answers by itself.

use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::time::Duration;

use super::*;
use crate::stdlib::network::net::Router;
use crate::stdlib::network::{ConnectionExt, Protocol, ip, tcp};
use crate::sync::Mutex;
use crate::{Packet, Seed, block_on, lab, pair};

const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));

/// A peer that sends SYNs and never finishes a handshake.
const FLOODER: IpAddr = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 66));

/// The backlog each test's task listens with: more than any test leaves
/// waiting.
const BACKLOG: usize = 16;

/// A fabric of one router, its server machine routed at [`SERVER`], and a
/// client's TCP endpoint at [`CLIENT`].
struct Net {
    fabric: FabricId,
    router: ElementId,
    server: MachineId,
    client: tcp::Endpoint,
}

fn network(fcx: &Cx) -> Net {
    let (router_side, client_side) = pair();
    let mut fabric = RunFabric::new();
    let router = fabric.add(Router::new());
    let net = start(fcx, fabric);
    wire(
        fcx,
        net,
        router,
        router_side,
        Role::Route(vec!["192.0.2.1/32".parse().expect("a prefix")]),
    );
    let server = machine(fcx);
    attach(
        fcx,
        net,
        server,
        router,
        Role::Route(vec!["10.0.0.2/32".parse().expect("a prefix")]),
    );
    let (tcp, _udp, _icmp, _other) = ip::split_protocols(fcx, client_side);
    Net {
        fabric: net,
        router,
        server,
        client: tcp::endpoint(fcx, tcp, CLIENT),
    }
}

/// A raw end at [`FLOODER`] on `net`'s router, which sends what a test
/// writes by hand.
fn flooder(fcx: &Cx, net: &Net) -> End {
    let (router_side, flooder) = pair();
    wire(
        fcx,
        net.fabric,
        net.router,
        router_side,
        Role::Route(vec!["192.0.2.66/32".parse().expect("a prefix")]),
    );
    flooder
}

/// The sequence number of the flooder's SYNs.
const ISS: u32 = 1000;

/// A TCP segment from `from` to `to` with `seq`, `ack` and `flags`,
/// carrying `payload`, its checksum filled in.
fn segment(
    from: SocketAddr,
    to: SocketAddr,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
) -> Packet {
    let mut tcp = vec![0u8; 20];
    tcp[0..2].copy_from_slice(&from.port().to_be_bytes());
    tcp[2..4].copy_from_slice(&to.port().to_be_bytes());
    tcp[4..8].copy_from_slice(&seq.to_be_bytes());
    tcp[8..12].copy_from_slice(&ack.to_be_bytes());
    tcp[12] = 5 << 4;
    tcp[13] = flags;
    tcp[14..16].copy_from_slice(&u16::MAX.to_be_bytes());
    tcp.extend_from_slice(payload);
    let sum = ip::transport_checksum(from.ip(), to.ip(), ip::protocol::TCP, &tcp);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from.ip(), to.ip(), ip::protocol::TCP, &tcp)
}

/// A SYN from `from` to `to`.
fn syn(from: SocketAddr, to: SocketAddr) -> Packet {
    segment(from, to, ISS, 0, 0x02, &[])
}

/// The sequence number of the TCP segment `packet`.
fn seq_of(packet: &Packet) -> u32 {
    let header = ip::Header::parse_whole(packet).expect("an IP packet");
    let tcp = &packet[header.payload];
    u32::from_be_bytes([tcp[4], tcp[5], tcp[6], tcp[7]])
}

/// Opens a connection from `from` to `to` by hand on `flooder`: a SYN,
/// and the ACK of the SYN-ACK that comes back. Gives the server's next
/// sequence number.
async fn handshake(
    fcx: &Cx,
    flooder: &mut End,
    from: SocketAddr,
    to: SocketAddr,
) -> crate::Result<u32> {
    flooder.send(syn(from, to));
    let syn_ack = fcx.recv(flooder).await?;
    let next = seq_of(&syn_ack).wrapping_add(1);
    flooder.send(segment(from, to, ISS + 1, next, 0x10, &[]));
    Ok(next)
}

/// The connections `accepting` holds for its task that the task has not
/// taken: in the listener, and in the network's accepted queue.
fn held(fcx: &Cx, accepting: &Accepting) -> usize {
    let port = accepting.port();
    fcx.run.state(|state| {
        let handed = state
            .listening(&port)
            .map_or(0, |listener| listener.handed.len());
        handed + state.network().accepted(&port)
    })
}

fn web(machine: MachineId) -> Port {
    Port {
        machine,
        protocol: Protocol::Tcp,
        number: 80,
    }
}

/// Reads until `want` bytes came, or the stream ended.
async fn read_some<C: ConnectionExt<AsyncState, RunProc> + Unpin>(
    fcx: &Cx,
    conn: &mut C,
    want: usize,
) -> Vec<u8> {
    let mut got = Vec::new();
    let mut buf = [0; 64];
    while got.len() < want {
        let n = fcx.run(conn.read(&mut buf)).await.expect("the read");
        if n == 0 {
            break;
        }
        got.extend_from_slice(&buf[..n]);
    }
    got
}

#[test]
fn a_task_takes_a_connection_its_machine_accepted_and_talks_over_it() {
    block_on(lab(Seed::from_u64(7), |fcx| async move {
        let Net { server, client, .. } = network(&fcx);
        let mut accepting = accepting(&fcx, web(server), BACKLOG, None)?;
        let served = fcx.spawn(move |fcx| async move {
            let (flow, mut conn) = accepting.accept(&fcx).await?;
            assert_eq!(flow.remote.ip(), CLIENT);
            assert_eq!(flow.local, SERVER);
            assert_eq!(read_some(&fcx, &mut conn, 4).await, b"ping");
            fcx.run(conn.write_all(b"pong")).await?;
            fcx.run(conn.shutdown()).await?;
            Ok(())
        });
        let mut conn = client.connect(&fcx, SocketAddr::new(SERVER, 80)).await?;
        fcx.run(conn.write_all(b"ping")).await?;
        assert_eq!(read_some(&fcx, &mut conn, 5).await, b"pong");
        served.join(&fcx).await?;
        // The client's tasks read an end the fabric holds for as long as
        // the run: the lab ends once they are cancelled.
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_listener_that_refuses_a_peer_resets_its_syn_and_a_dropped_one_frees_the_port() {
    block_on(lab(Seed::from_u64(8), |fcx| async move {
        let Net { server, client, .. } = network(&fcx);
        let refusing = listen(&fcx, web(server), BACKLOG, |_| None)?;
        assert!(
            matches!(listen(&fcx, web(server), BACKLOG, |_| None), Err(InUse::Port(_))),
            "a listened port is held"
        );
        assert_eq!(
            client
                .connect(&fcx, SocketAddr::new(SERVER, 80))
                .await
                .err(),
            Some(ConnError::Refused),
        );
        drop(refusing);
        // The port goes back as the world steps its lease, in this turn: a
        // task placed in the next turn listens there again.
        let slot = Arc::new(Mutex::new(None));
        let fill = slot.clone();
        fcx.spawn(move |fcx| async move {
            *fill.lock() = Some(accepting(&fcx, web(server), BACKLOG, None)?);
            Ok(())
        })
        .join(&fcx)
        .await?;
        let mut again = slot.lock().take().expect("the task listened");
        let taken = fcx.spawn(move |fcx| async move {
            again.accept(&fcx).await?;
            Ok(())
        });
        client.connect(&fcx, SocketAddr::new(SERVER, 80)).await?;
        taken.join(&fcx).await?;
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_syn_flood_that_never_finishes_a_handshake_leaves_nothing_with_the_listener() {
    block_on(lab(Seed::from_u64(9), |fcx| async move {
        let net = network(&fcx);
        let mut flooder = flooder(&fcx, &net);
        let Net { server, client, .. } = net;
        let mut accepting = accepting(&fcx, web(server), BACKLOG, None)?;
        let to = SocketAddr::new(SERVER, 80);
        let flows: Vec<Flow> = (0..64)
            .map(|i| Flow {
                port: web(server),
                local: SERVER,
                remote: SocketAddr::new(FLOODER, 40_000 + i),
            })
            .collect();
        for flow in &flows {
            flooder.send(syn(flow.remote, to));
        }
        // Each SYN is answered: the machine opened a connection for it.
        for _ in &flows {
            fcx.recv(&mut flooder).await?;
        }
        let open = |fcx: &Cx| {
            fcx.run.state(|state| {
                let network = state.network();
                flows
                    .iter()
                    .filter(|flow| network.connection(flow).is_some())
                    .count()
            })
        };
        assert_eq!(open(&fcx), flows.len(), "each SYN opened a connection");
        assert_eq!(
            held(&fcx, &accepting),
            0,
            "a handshake under way holds nothing for the listener"
        );
        // The flooder never answers a SYN-ACK: each connection gives up by
        // its own timer, well within ten minutes.
        fcx.sleep(Duration::from_secs(600)).await?;
        assert_eq!(open(&fcx), 0, "every half-open connection ended");
        assert_eq!(held(&fcx, &accepting), 0);
        // The listener still takes a peer that finishes its handshake.
        let taken = fcx.spawn(move |fcx| async move {
            let (flow, _) = accepting.accept(&fcx).await?;
            assert_eq!(flow.remote.ip(), CLIENT);
            Ok(())
        });
        client.connect(&fcx, to).await?;
        taken.join(&fcx).await?;
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_connection_reset_before_accept_and_its_tuple_reused_are_each_taken_as_themselves() {
    block_on(lab(Seed::from_u64(10), |fcx| async move {
        let net = network(&fcx);
        let mut flooder = flooder(&fcx, &net);
        let mut accepting = accepting(&fcx, web(net.server), BACKLOG, None)?;
        let (from, to) = (
            SocketAddr::new(FLOODER, 40_000),
            SocketAddr::new(SERVER, 80),
        );
        // The first connection on the tuple finishes its handshake and is
        // reset before the task accepts it.
        let next = handshake(&fcx, &mut flooder, from, to).await?;
        flooder.send(segment(from, to, ISS + 1, next, 0x04, &[]));
        fcx.idle().await?;
        // A second connection on the same tuple finishes its handshake and
        // sends its bytes.
        let next = handshake(&fcx, &mut flooder, from, to).await?;
        flooder.send(segment(from, to, ISS + 1, next, 0x18, b"two"));
        fcx.idle().await?;
        // The task takes them in order, each as itself.
        let (first, mut reset) = accepting.accept(&fcx).await?;
        assert_eq!(first.remote, from);
        let mut buf = [0; 8];
        assert_eq!(
            fcx.run(reset.read(&mut buf)).await,
            Err(ConnError::Reset),
            "the first connection was reset"
        );
        let (second, mut live) = accepting.accept(&fcx).await?;
        assert_eq!(second.remote, from);
        assert_eq!(read_some(&fcx, &mut live, 3).await, b"two");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// The TCP flags and options of the segment `packet`.
fn flags_and_options(packet: &Packet) -> (u8, Vec<tcp::TcpOption>) {
    let header = ip::Header::parse_whole(packet).expect("an IP packet");
    let segment = &packet[header.payload];
    let options = tcp::options(segment).expect("a whole TCP header");
    (segment[13], options)
}

/// A listener's answer has its say in the handshakes the run's machine
/// answers: what it adds goes on the SYN-ACK after the socket's own
/// options, and a SYN it refuses gets a RST with its options.
#[test]
fn a_listeners_answer_has_its_say_in_the_handshakes_of_the_runs_machine() {
    block_on(lab(Seed::from_u64(11), |fcx| async move {
        let net = network(&fcx);
        let mut flooder = flooder(&fcx, &net);
        let mark = tcp::TcpOption::Unknown {
            kind: 253,
            data: vec![1],
        };
        let refused = SocketAddr::new(FLOODER, 4001);
        let added = mark.clone();
        let answer: Box<tcp::DynAnswer> = Box::new(move |syn: &tcp::Syn<'_>| {
            if syn.from == refused {
                tcp::SynAnswer::Refuse(vec![added.clone()])
            } else {
                tcp::SynAnswer::Accept(vec![added.clone()])
            }
        });
        let _accepting = accepting(&fcx, web(net.server), Some(answer))?;
        let to = SocketAddr::new(SERVER, 80);

        flooder.send(syn(SocketAddr::new(FLOODER, 4000), to));
        let (flags, options) = flags_and_options(&fcx.recv(&mut flooder).await?);
        assert_eq!(flags & 0x17, 0x12, "a SYN-ACK");
        assert!(matches!(
            options.first(),
            Some(tcp::TcpOption::MaxSegmentSize(_))
        ));
        assert_eq!(options.last(), Some(&mark), "what the answer added");

        flooder.send(syn(refused, to));
        let (flags, options) = flags_and_options(&fcx.recv(&mut flooder).await?);
        assert_eq!(flags & 0x04, 0x04, "a RST");
        assert_eq!(options, [mark], "with the refusal's options alone");
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

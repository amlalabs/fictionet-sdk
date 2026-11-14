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

/// A SYN from `from` to `to`, its checksum filled in.
fn syn(from: SocketAddr, to: SocketAddr) -> Packet {
    let mut tcp = [0u8; 20];
    tcp[0..2].copy_from_slice(&from.port().to_be_bytes());
    tcp[2..4].copy_from_slice(&to.port().to_be_bytes());
    tcp[4..8].copy_from_slice(&1000u32.to_be_bytes());
    tcp[12] = 5 << 4;
    tcp[13] = 0x02;
    tcp[14..16].copy_from_slice(&u16::MAX.to_be_bytes());
    let sum = ip::transport_checksum(from.ip(), to.ip(), ip::protocol::TCP, &tcp);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from.ip(), to.ip(), ip::protocol::TCP, &tcp)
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
        let mut accepting = accepting(&fcx, web(server))?;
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
        let refusing = listen(&fcx, web(server), |_| None)?;
        assert!(
            matches!(listen(&fcx, web(server), |_| None), Err(InUse::Port(_))),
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
            *fill.lock() = Some(accepting(&fcx, web(server))?);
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
        let Net {
            fabric,
            router,
            server,
            client,
        } = network(&fcx);
        let mut accepting = accepting(&fcx, web(server))?;
        let (router_side, mut flooder) = pair();
        wire(
            &fcx,
            fabric,
            router,
            router_side,
            Role::Route(vec!["192.0.2.66/32".parse().expect("a prefix")]),
        );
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

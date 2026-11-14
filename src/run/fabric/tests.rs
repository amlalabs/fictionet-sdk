//! A machine of a run in a fabric, with a client from outside it: a task
//! listens on the machine and takes what it accepts, and a listener's
//! stack answers by itself.

use std::net::{IpAddr, Ipv4Addr, SocketAddr};

use super::*;
use crate::stdlib::network::net::Router;
use crate::stdlib::network::{ConnectionExt, Protocol, ip, tcp};
use crate::{Seed, block_on, lab, pair};

const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));

/// A fabric of one router, with the server machine routed at [`SERVER`]
/// and a client's TCP endpoint at [`CLIENT`]. Gives the machine and the
/// client.
fn network(fcx: &Cx) -> (MachineId, tcp::Endpoint) {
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
    (server, tcp::endpoint(fcx, tcp, CLIENT))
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
        let (server, client) = network(&fcx);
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
        let (server, client) = network(&fcx);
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

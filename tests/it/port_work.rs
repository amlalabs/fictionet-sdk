//! Applications whose stacks hand the world work, served by a host's port:
//! each runs as a child of the host's TCP endpoint, and what its work
//! gives back reaches the layer that asked for it.

use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

use fictionet::stdlib::network::{ConnectionExt, ip, tcp};
use fictionet::stdlib::web::{Request, Response, httpd};
use fictionet::stdlib::world::net::{self, Application, Arrival, Host};
use fictionet::{Cx, Seed};

const SERVER: Ipv4Addr = Ipv4Addr::new(104, 18, 0, 1);

/// Starts a network with one host, which `host` gives its ports, and
/// connects a client to `port` on it.
async fn connect(fcx: &Cx, port: u16, host: impl FnOnce(Host) -> Host) -> tcp::TcpConnection {
    let (attacher, attachments) = fictionet::attachments();
    net::Net::new(fictionet_extras::network::cdn_pools())
        .host("server", |h| host(h.at(SERVER).dns_name("server.test")))
        .start(fcx, attachments)
        .unwrap();
    let end = attacher.attach("client").unwrap();
    let (t, _u, _i, _o) = ip::split_protocols(fcx, end);
    let endpoint = tcp::endpoint(fcx, t, Ipv4Addr::new(10, 0, 0, 2).into());
    fcx.run(endpoint
        .connect(fcx, SocketAddr::from((SERVER, port))))
        .await
        .unwrap()
}

/// Reads until the peer ends its side.
async fn read_to_end(fcx: &Cx, conn: &mut tcp::TcpConnection) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut buf = [0; 1024];
    loop {
        let n = fcx.until_cancelled(conn.read(&mut buf)).await.unwrap();
        if n == 0 {
            return bytes;
        }
        bytes.extend_from_slice(&buf[..n]);
    }
}

/// Answers later, after the world's clock moves, with the path it was
/// asked for.
struct Later;

impl httpd::Handler for Later {
    fn call(&self, request: Request, _: &mut httpd::Exchange<'_>) -> httpd::Reply {
        let path = request.head.path().to_owned();
        httpd::Reply::Later(Box::new(move |fcx| {
            Box::pin(async move {
                fcx.sleep(Duration::from_millis(5)).await?;
                Ok(Response::new(httpd::Body::from(format!("later {path}"))))
            })
        }))
    }
}

/// A handler's later answer is made in a task of the run, and the
/// response it makes reaches the client through the HTTP layer that asked
/// for it.
#[test]
fn a_later_answer_reaches_the_client_through_the_endpoint() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(41), |fcx| async move {
        let mut conn = connect(&fcx, 80, |host| {
            host.port_server(80, httpd::Server::new(Later))
        })
        .await;
        let asked = fcx.now();
        fcx.until_cancelled(
            conn.write_all(b"GET /made HTTP/1.1\r\nHost: server.test\r\nConnection: close\r\n\r\n"),
        )
        .await
        .unwrap();
        let response = String::from_utf8(read_to_end(&fcx, &mut conn).await).unwrap();
        assert!(response.starts_with("HTTP/1.1 200"), "{response}");
        assert!(response.ends_with("later /made"), "{response}");
        assert!(fcx.now() >= asked + Duration::from_millis(5));
        // The network runs until the lab is stopped.
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

/// Serves each connection with async code that answers what it reads in
/// capitals: an application with no stack of its own, which the host runs
/// in a tunnel.
struct Capitals;

impl Application for Capitals {
    fn serve_connection(
        &self,
        fcx: Cx,
        arrival: Arrival,
    ) -> fictionet::RunPickStep<()> {
        let mut conn = arrival.conn;
        fictionet::RunPickStep::new(fictionet::Spawned::new(move |fcx| async move {
            let mut buf = [0; 64];
            let Ok(n) = fcx.until_cancelled(conn.read(&mut buf)).await else {
                return;
            };
            let answer = buf[..n].to_ascii_uppercase();
            let _ = fcx.until_cancelled(conn.write_all(&answer)).await;
            let _ = fcx.until_cancelled(conn.shutdown()).await;
        })).map(|_| ())
    }
}

/// Code that takes the connection over runs in a task of the run, and
/// what it writes goes out through the tunnel under the endpoint.
#[test]
fn code_that_takes_the_connection_over_answers_through_the_endpoint() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(42), |fcx| async move {
        let mut conn = connect(&fcx, 7000, |host| {
            host.port_server(7000, net::Port::new(Capitals))
        })
        .await;
        fcx.until_cancelled(conn.write_all(b"quiet words"))
            .await
            .unwrap();
        assert_eq!(read_to_end(&fcx, &mut conn).await, b"QUIET WORDS");
        // The network runs until the lab is stopped.
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

//! The admin's endpoint on the world's management subnet.
use fictionet::stdlib::network::tcp;
use fictionet::tokio::ConnectionTokioExt;
use fictionet::{Cx, End};
use std::io;
use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;
use tokio::sync::{mpsc, oneshot, watch};

/// The admin address on the management subnet.
pub const JUMP_ADDR: Ipv4Addr = Ipv4Addr::new(10, 10, 5, 20);

/// An admin endpoint that connects to guests across the world network.
pub struct Jump {
    requests: mpsc::UnboundedSender<Connect>,
}

struct Connect {
    address: SocketAddr,
    reply: oneshot::Sender<io::Result<tokio::io::DuplexStream>>,
}

impl Jump {
    /// Creates the endpoint on the supplied admin attachment.
    pub fn new(fcx: &Cx, link: End) -> Self {
        let endpoint = tcp::endpoint(fcx, link, JUMP_ADDR.into());
        let (requests, mut incoming) = mpsc::unbounded_channel::<Connect>();
        fcx.spawn(move |fcx| async move {
            while let Some(request) = fcx.race(None, incoming.recv()).await? {
                let endpoint = endpoint.clone();
                fcx.spawn(move |fcx| async move {
                    let Connect { address, mut reply } = request;
                    let connected = tokio::select! {
                        connected = fcx.run(endpoint.connect(&fcx, address)) => connected,
                        _ = reply.closed() => return Ok(()),
                    };
                    match connected {
                        Ok(connection) => {
                            let (stream, mut bridge) = tokio::io::duplex(64 * 1024);
                            if reply.send(Ok(stream)).is_ok() {
                                let mut connection = connection.into_tokio(&fcx);
                                let _ = fcx
                                    .race(
                                        None,
                                        tokio::io::copy_bidirectional(&mut bridge, &mut connection),
                                    )
                                    .await?;
                            }
                        }
                        Err(error) => {
                            let _ = reply.send(Err(error.into()));
                        }
                    }
                    Ok(())
                });
            }
            Ok(())
        });
        Self { requests }
    }
    /// Waits for the guest address and connects to its port within the timeout.
    pub(super) async fn connect_addr(
        &self,
        mut guest: watch::Receiver<Option<Ipv4Addr>>,
        port: u16,
        timeout: Duration,
    ) -> io::Result<tokio::io::DuplexStream> {
        tokio::time::timeout(timeout, async {
            let addr = guest
                .wait_for(Option::is_some)
                .await
                .map_err(io::Error::other)?
                .unwrap();
            let (reply, result) = oneshot::channel();
            self.requests
                .send(Connect {
                    address: SocketAddr::from((addr, port)),
                    reply,
                })
                .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "the world stopped"))?;
            result
                .await
                .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "the world stopped"))?
        })
        .await
        .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "the guest did not answer"))?
    }
}

//! The other way to run an axum service in a world: stock `axum::serve`,
//! with hyper and a real tokio runtime, over a `fictionet-tokio` listener.
//! HTTP is then hyper's, not the engine's, and the world is stepped on the
//! real clock, so the run is not repeatable.

#[path = "../../tokio/tests/world/mod.rs"]
mod world;

use axum::{Router, body::Bytes, http::Request, routing::get};
use fictionet_core::Time;
use fictionet_tokio::{Handle, TcpListener, TcpStream};
use std::{
    io,
    net::{Ipv4Addr, SocketAddr},
    time::{Duration, Instant},
};
use world::World;

struct Listener(TcpListener);

impl axum::serve::Listener for Listener {
    type Io = TcpStream;
    type Addr = SocketAddr;

    async fn accept(&mut self) -> (TcpStream, SocketAddr) {
        loop {
            if let Ok(accepted) = self.0.accept().await {
                return accepted;
            }
        }
    }

    fn local_addr(&self) -> io::Result<SocketAddr> {
        self.0.local_addr()
    }
}

const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);

async fn ask(host: Handle) -> io::Result<(u16, Bytes)> {
    let stream = TcpStream::connect(&host, (SERVER, 80).into()).await?;
    let request = Request::get("http://server.test/hello")
        .body(Bytes::new())
        .map_err(io::Error::other)?;
    let response = fictionet_axum::request(&host, stream, request).await?;
    Ok((response.status().as_u16(), response.into_body()))
}

#[test]
fn stock_axum_serve_answers_over_the_engines() -> Result<(), Box<dyn std::error::Error>> {
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()?;
    let (status, body) = runtime.block_on(async {
        let mut world = World::new(100);
        let server = world.host(SERVER, 1)?;
        let client = world.host(Ipv4Addr::new(192, 0, 2, 2), 2)?;
        let listener = TcpListener::bind(&server, (Ipv4Addr::UNSPECIFIED, 80).into()).await?;
        let app = Router::new().route(
            "/hello",
            get(|| async {
                // Tokio's own timer, on the real clock.
                tokio::time::sleep(Duration::from_millis(2)).await;
                "hello from hyper"
            }),
        );
        tokio::spawn(async move { axum::serve(Listener(listener), app).await });
        let asked = tokio::spawn(tokio::time::timeout(
            Duration::from_secs(30),
            ask(client.clone()),
        ));
        tokio::pin!(asked);
        // Step the world on the real clock until the client has its answer.
        let started = Instant::now();
        loop {
            let now = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
            world.now = Time(now.max(world.now.0));
            let wants = world.settle();
            let timer = async {
                match wants {
                    Some(at) => {
                        let wait = at.0.saturating_sub(world.now.0);
                        tokio::time::sleep(Duration::from_micros(wait)).await
                    }
                    None => std::future::pending().await,
                }
            };
            tokio::select! {
                biased;
                answer = &mut asked => break Ok::<_, Box<dyn std::error::Error>>(answer???),
                () = server.touched() => {}
                () = client.touched() => {}
                () = timer => {}
            }
        }
    })?;
    assert_eq!(status, 200);
    assert_eq!(body, "hello from hyper");
    Ok(())
}

//! The same sockets used by tasks on a real tokio runtime: `tokio::spawn`,
//! tokio's own timers, and hyper. The world is stepped on the real clock,
//! so these runs are not repeatable; the tests check what was said, not
//! when.

mod world;

use fictionet_core::Time;
use fictionet_tokio::{Handle, TcpListener, TcpStream};
use http_body_util::{BodyExt, Full};
use hyper::{Request, Response, body::Bytes, service::service_fn};
use hyper_util::rt::TokioIo;
use std::{
    convert::Infallible,
    future::Future,
    io,
    net::{Ipv4Addr, SocketAddr},
    time::{Duration, Instant},
};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use world::World;

const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const CLIENT: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 2);

/// Steps the world on the real clock until `task` finishes: whenever a task
/// has touched a socket, and whenever the time the world asked for comes.
async fn drive<T>(mut world: World, hosts: [Handle; 2], task: impl Future<Output = T>) -> T {
    let started = Instant::now();
    let [first, second] = hosts;
    tokio::pin!(task);
    loop {
        let now = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
        world.now = Time(now.max(world.now.0));
        let wants = world.settle();
        let timer = async {
            match wants {
                Some(at) => {
                    tokio::time::sleep(Duration::from_micros(at.0.saturating_sub(world.now.0)))
                        .await
                }
                None => std::future::pending().await,
            }
        };
        tokio::select! {
            biased;
            output = &mut task => return output,
            () = first.touched() => {}
            () = second.touched() => {}
            () = timer => {}
        }
    }
}

fn block_on<T>(task: impl Future<Output = T>) -> io::Result<T> {
    Ok(tokio::runtime::Builder::new_current_thread()
        .enable_time()
        .build()?
        .block_on(task))
}

/// Answers each connection's bytes in upper case, after a real pause.
async fn shout(handle: Handle) -> io::Result<()> {
    let listener = TcpListener::bind(&handle, (Ipv4Addr::UNSPECIFIED, 9000).into()).await?;
    loop {
        let (mut stream, _) = listener.accept().await?;
        tokio::spawn(async move {
            let mut heard = Vec::new();
            stream.read_to_end(&mut heard).await?;
            tokio::time::sleep(Duration::from_millis(5)).await;
            stream.write_all(&heard.to_ascii_uppercase()).await?;
            stream.shutdown().await
        });
    }
}

async fn say(handle: Handle, words: Vec<u8>) -> io::Result<Vec<u8>> {
    let mut stream = TcpStream::connect(&handle, SocketAddr::new(SERVER.into(), 9000)).await?;
    stream.write_all(&words).await?;
    stream.shutdown().await?;
    let mut heard = Vec::new();
    stream.read_to_end(&mut heard).await?;
    Ok(heard)
}

#[test]
fn tasks_on_a_tokio_runtime_talk_over_the_engines() -> Result<(), Box<dyn std::error::Error>> {
    // More than one TCP send buffer, so writes wait for the peer.
    let words: Vec<u8> = (0..200_000u32).map(|at| b'a' + (at % 26) as u8).collect();
    let heard = block_on(async {
        let mut world = World::new(100);
        let server = world.host(SERVER, 1)?;
        let client = world.host(CLIENT, 2)?;
        tokio::spawn(shout(server.clone()));
        let asked = tokio::spawn(tokio::time::timeout(
            Duration::from_secs(30),
            say(client.clone(), words.clone()),
        ));
        Ok::<_, Box<dyn std::error::Error>>(drive(world, [server, client], asked).await???)
    })??;
    assert!(heard == words.to_ascii_uppercase());
    Ok(())
}

async fn hello(
    request: Request<hyper::body::Incoming>,
) -> Result<Response<Full<Bytes>>, Infallible> {
    let path = request.uri().path().to_string();
    let body = match request.into_body().collect().await {
        Ok(body) => body.to_bytes(),
        Err(_) => Bytes::new(),
    };
    let text = format!("{path} got {} bytes", body.len());
    Ok(Response::new(Full::new(Bytes::from(text))))
}

async fn serve_hyper(handle: Handle) -> io::Result<()> {
    let listener = TcpListener::bind(&handle, (Ipv4Addr::UNSPECIFIED, 80).into()).await?;
    loop {
        let (stream, _) = listener.accept().await?;
        tokio::spawn(
            hyper::server::conn::http1::Builder::new()
                .serve_connection(TokioIo::new(stream), service_fn(hello)),
        );
    }
}

async fn post(handle: Handle) -> Result<(u16, Bytes), Box<dyn std::error::Error + Send + Sync>> {
    let stream = TcpStream::connect(&handle, SocketAddr::new(SERVER.into(), 80)).await?;
    let (mut sender, connection) =
        hyper::client::conn::http1::handshake(TokioIo::new(stream)).await?;
    tokio::spawn(connection);
    let request = Request::post("/upload")
        .header("host", "server.test")
        .body(Full::new(Bytes::from(vec![7u8; 3000])))?;
    let response = sender.send_request(request).await?;
    let status = response.status().as_u16();
    Ok((status, response.into_body().collect().await?.to_bytes()))
}

#[test]
fn hyper_serves_and_calls_over_the_streams() -> Result<(), Box<dyn std::error::Error>> {
    let (status, body) = block_on(async {
        let mut world = World::new(100);
        let server = world.host(SERVER, 1)?;
        let client = world.host(CLIENT, 2)?;
        tokio::spawn(serve_hyper(server.clone()));
        let asked = tokio::spawn(tokio::time::timeout(
            Duration::from_secs(30),
            post(client.clone()),
        ));
        drive(world, [server, client], asked)
            .await??
            .map_err(|error| -> Box<dyn std::error::Error> { error })
    })??;
    assert_eq!(status, 200);
    assert_eq!(body, "/upload got 3000 bytes");
    Ok(())
}

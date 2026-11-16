//! A UDP server that answers each datagram reversed, and its client.

mod world;

use fictionet_tokio::{Handle, UdpSocket};
use std::{
    io,
    net::{Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex},
};
use world::{UDP_PORT, World};

const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);

async fn echo(handle: Handle) -> io::Result<()> {
    let socket = UdpSocket::bind(&handle, (Ipv4Addr::UNSPECIFIED, UDP_PORT).into()).await?;
    let mut bytes = [0; 1500];
    loop {
        let (count, from) = socket.recv_from(&mut bytes).await?;
        let reply: Vec<u8> = bytes.iter().take(count).rev().copied().collect();
        socket.send_to(&reply, from).await?;
    }
}

/// Each reply and who sent it.
type Replies = Vec<(String, SocketAddr)>;

async fn ask(handle: Handle, words: &[&str]) -> io::Result<Replies> {
    let socket = UdpSocket::bind(&handle, (Ipv4Addr::UNSPECIFIED, UDP_PORT).into()).await?;
    let mut heard = Vec::new();
    let mut bytes = [0; 1500];
    for word in words {
        socket
            .send_to(word.as_bytes(), (SERVER, UDP_PORT).into())
            .await?;
        let (count, from) = socket.recv_from(&mut bytes).await?;
        let reply = bytes.get(..count).unwrap_or_default();
        heard.push((String::from_utf8_lossy(reply).into_owned(), from));
    }
    Ok(heard)
}

type Heard = Arc<Mutex<Option<io::Result<Replies>>>>;

fn run() -> Result<(Replies, usize), &'static str> {
    let mut world = World::new(500);
    let server = world.host(SERVER, 1)?;
    let client = world.host(Ipv4Addr::new(192, 0, 2, 2), 2)?;
    server.clone().spawn(async move {
        let _ = echo(server).await;
    });
    let heard = Heard::default();
    let slot = heard.clone();
    client.clone().spawn(async move {
        let result = ask(client, &["stressed", "drawer", ""]).await;
        if let Ok(mut slot) = slot.lock() {
            *slot = Some(result);
        }
    });
    if !world.run(|| heard.lock().is_ok_and(|slot| slot.is_some())) {
        return Err("the world went idle before the client finished");
    }
    let heard = heard
        .lock()
        .map_err(|_| "lock")?
        .take()
        .ok_or("no result")?
        .map_err(|_| "the client failed")?;
    Ok((heard, world.sent.len()))
}

#[test]
fn each_datagram_comes_back_reversed_from_the_server() -> Result<(), &'static str> {
    let (heard, packets) = run()?;
    let replies: Vec<&str> = heard.iter().map(|(reply, _)| reply.as_str()).collect();
    assert_eq!(replies, ["desserts", "reward", ""]);
    assert!(
        heard
            .iter()
            .all(|(_, from)| *from == SocketAddr::from((SERVER, UDP_PORT)))
    );
    // One datagram each way per word.
    assert_eq!(packets, 6);
    assert_eq!(run()?, (heard, packets));
    Ok(())
}

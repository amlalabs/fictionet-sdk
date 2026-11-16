//! A line-protocol server and its clients, written against the socket
//! types and tokio's I/O helpers alone, run inside a world.
//!
//! The protocol: `SET key value`, `GET key`, and `WAIT millis`, one per
//! line. The server keeps one store for all connections.

mod world;

use fictionet_tokio::{Handle, TcpListener, TcpStream};
use std::{
    collections::BTreeMap,
    io,
    net::{Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex},
    time::Duration,
};
use tokio::io::{AsyncBufReadExt, AsyncWriteExt, BufReader};
use world::{Sent, World};

type Store = Arc<Mutex<BTreeMap<String, String>>>;

const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const PORT: u16 = 7000;

async fn serve(handle: Handle) -> io::Result<()> {
    let listener = TcpListener::bind(&handle, (Ipv4Addr::UNSPECIFIED, PORT).into()).await?;
    let store = Store::default();
    loop {
        let (stream, _) = listener.accept().await?;
        let (store, clock) = (store.clone(), handle.clone());
        handle.spawn(async move {
            let _ = answer(stream, store, clock).await;
        });
    }
}

async fn answer(stream: TcpStream, store: Store, clock: Handle) -> io::Result<()> {
    let (read, mut write) = tokio::io::split(stream);
    let mut lines = BufReader::new(read).lines();
    while let Some(line) = lines.next_line().await? {
        let mut words = line.splitn(3, ' ');
        let reply = match (words.next(), words.next(), words.next()) {
            (Some("SET"), Some(key), Some(value)) => {
                if let Ok(mut store) = store.lock() {
                    store.insert(key.into(), value.into());
                }
                "OK".to_string()
            }
            (Some("GET"), Some(key), None) => {
                match store.lock().ok().and_then(|store| store.get(key).cloned()) {
                    Some(value) => format!("VALUE {value}"),
                    None => "NONE".to_string(),
                }
            }
            (Some("WAIT"), Some(millis), None) => match millis.parse() {
                Ok(millis) => {
                    let before = clock.now().0;
                    clock.sleep(Duration::from_millis(millis)).await;
                    format!("WAITED {}", clock.now().0.saturating_sub(before))
                }
                Err(_) => "ERROR".to_string(),
            },
            _ => "ERROR".to_string(),
        };
        write.write_all(reply.as_bytes()).await?;
        write.write_all(b"\n").await?;
    }
    write.shutdown().await
}

/// Sends each line and collects the reply to it.
async fn ask(handle: Handle, lines: &[&str]) -> io::Result<Vec<String>> {
    let stream = TcpStream::connect(&handle, SocketAddr::new(SERVER.into(), PORT)).await?;
    let (read, mut write) = tokio::io::split(stream);
    let mut replies = BufReader::new(read).lines();
    let mut heard = Vec::new();
    for line in lines {
        write.write_all(line.as_bytes()).await?;
        write.write_all(b"\n").await?;
        match replies.next_line().await? {
            Some(reply) => heard.push(reply),
            None => return Err(io::ErrorKind::UnexpectedEof.into()),
        }
    }
    write.shutdown().await?;
    Ok(heard)
}

type Heard = Arc<Mutex<Option<io::Result<Vec<String>>>>>;

fn client(handle: Handle, lines: &'static [&'static str]) -> Heard {
    let heard = Heard::default();
    let slot = heard.clone();
    handle.clone().spawn(async move {
        let result = ask(handle, lines).await;
        if let Ok(mut slot) = slot.lock() {
            *slot = Some(result);
        }
    });
    heard
}

fn taken(heard: &Heard) -> Result<Vec<String>, &'static str> {
    heard
        .lock()
        .map_err(|_| "lock")?
        .take()
        .ok_or("the client did not finish")?
        .map_err(|_| "the client failed")
}

struct Run {
    first: Vec<String>,
    second: Vec<String>,
    sent: Vec<Sent>,
    ended: u64,
}

fn run(delay: u64) -> Result<Run, &'static str> {
    let mut world = World::new(delay);
    let server = world.host(SERVER, 1)?;
    let one = world.host(Ipv4Addr::new(192, 0, 2, 2), 2)?;
    let two = world.host(Ipv4Addr::new(192, 0, 2, 3), 3)?;
    server.clone().spawn(async move {
        let _ = serve(server).await;
    });
    let first = client(one, &["SET color green", "WAIT 250", "GET shape"]);
    let second = client(two, &["GET color", "SET shape round", "GET color", "BOGUS"]);
    let done = |heard: &Heard| heard.lock().is_ok_and(|slot| slot.is_some());
    if !world.run(|| done(&first) && done(&second)) {
        return Err("the world went idle before the clients finished");
    }
    // Let the connections close.
    world.run(|| false);
    Ok(Run {
        first: taken(&first)?,
        second: taken(&second)?,
        sent: world.sent,
        ended: world.now.0,
    })
}

#[test]
fn clients_on_two_hosts_share_the_servers_store() -> Result<(), &'static str> {
    let run = run(1_000)?;
    let [set, waited, shape] = run.first.as_slice() else {
        return Err("three replies to the first client");
    };
    assert_eq!(set, "OK");
    // The wait is on the world's clock: at least the 250 ms asked for.
    let waited: u64 = waited
        .strip_prefix("WAITED ")
        .and_then(|micros| micros.parse().ok())
        .ok_or("a wait reply")?;
    assert!(waited >= 250_000);
    // The second client stored the shape long before the wait ended.
    assert_eq!(shape, "VALUE round");
    let [before, set, after, bogus] = run.second.as_slice() else {
        return Err("four replies to the second client");
    };
    assert!(before == "NONE" || before == "VALUE green");
    assert_eq!(set, "OK");
    assert_eq!(after, "VALUE green");
    assert_eq!(bogus, "ERROR");
    assert!(run.ended >= 250_000);
    Ok(())
}

#[test]
fn the_same_world_sends_the_same_packets_every_run() -> Result<(), &'static str> {
    let first = run(1_000)?;
    for _ in 0..3 {
        let again = run(1_000)?;
        assert!(!again.sent.is_empty());
        assert!(again.sent == first.sent);
        assert_eq!(again.first, first.first);
        assert_eq!(again.second, first.second);
        assert_eq!(again.ended, first.ended);
    }
    // A slower wire is a different world: the same replies, later.
    let slower = run(20_000)?;
    assert_eq!(slower.first.len(), first.first.len());
    assert!(slower.ended > first.ended);
    Ok(())
}

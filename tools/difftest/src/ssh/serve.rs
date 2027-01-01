//! The server on a socket, in real time, and the relay that joins a client
//! to it.

use std::io::{self, ErrorKind, Read, Write};
use std::net::Shutdown;
use std::os::unix::net::{UnixListener, UnixStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::time::{Duration, Instant};

use fictionet_core::Time;

use super::server::{Config, Server, Tally};

/// The connection of the one client that connects; nothing when `gone` says that
/// it will not.
pub fn accept(listener: &UnixListener, gone: &AtomicBool) -> io::Result<Option<UnixStream>> {
    listener.set_nonblocking(true)?;
    loop {
        match listener.accept() {
            Ok((stream, _)) => {
                stream.set_nonblocking(false)?;
                return Ok(Some(stream));
            }
            Err(error) if error.kind() != ErrorKind::WouldBlock => return Err(error),
            Err(_) if gone.load(Ordering::Relaxed) => return Ok(None),
            Err(_) => std::thread::sleep(Duration::from_millis(1)),
        }
    }
}

/// Serves the client at the other end of `stream`.
pub fn serve(stream: &UnixStream, config: Config) -> io::Result<Tally> {
    let (sender, octets) = channel();
    let from_client = stream.try_clone()?;
    std::thread::scope(|scope| {
        scope.spawn(move || read(from_client, &sender));
        let tally = answer(stream, &octets, config);
        // Ends the thread above too.
        let _ = stream.shutdown(Shutdown::Both);
        Ok(tally)
    })
}

/// Reads all that the client writes, also while the server writes: each may
/// wait for the other to read.
fn read(mut stream: UnixStream, octets: &Sender<Vec<u8>>) {
    let mut buffer = vec![0; 65_536];
    while let Ok(len @ 1..) = stream.read(&mut buffer) {
        if octets.send(buffer[..len].to_vec()).is_err() {
            return;
        }
    }
}

fn answer(mut stream: &UnixStream, octets: &Receiver<Vec<u8>>, config: Config) -> Tally {
    let start = Instant::now();
    let now = || Time::from_micros(start.elapsed().as_micros() as u64);
    let mut server = Server::new(config, now());
    loop {
        // A client may end while the server still writes.
        if stream.write_all(&server.output()).is_err() {
            server.lost(now());
        }
        if server.closed() {
            return server.tally();
        }
        let next = match server.wake() {
            Some(wake) => octets.recv_timeout(Duration::from_micros(
                wake.as_micros().saturating_sub(now().as_micros()),
            )),
            None => octets.recv().map_err(RecvTimeoutError::from),
        };
        match next {
            Ok(octets) => server.receive(&octets, now()),
            Err(RecvTimeoutError::Timeout) => server.run(now()),
            Err(RecvTimeoutError::Disconnected) => server.lost(now()),
        }
    }
}

/// `difftest --ssh-relay SOCKET`: joins the standard streams to the socket.
/// A client runs it as its proxy command.
///
/// # Errors
///
/// When the socket is not there or a stream breaks.
///
/// # Panics
///
/// When the thread that writes to the client does.
pub fn relay(socket: &str) -> io::Result<()> {
    let mut to_server = UnixStream::connect(socket)?;
    let from_server = to_server.try_clone()?;
    let answers = std::thread::spawn(move || to_client(from_server));
    let mut from_client = io::stdin().lock();
    // The client may write on for a moment after the server has gone, and
    // reads why only after that.
    let _ = io::copy(&mut from_client, &mut to_server);
    io::copy(&mut from_client, &mut io::sink())?;
    let _ = to_server.shutdown(Shutdown::Write);
    answers.join().expect("the other direction ends by itself")
}

fn to_client(mut stream: UnixStream) -> io::Result<()> {
    let mut out = io::stdout().lock();
    let mut octets = [0; 16_384];
    loop {
        let len = stream.read(&mut octets)?;
        if len == 0 {
            return Ok(());
        }
        out.write_all(&octets[..len])?;
        out.flush()?;
    }
}

//! HTTP as `web::Sites` serves it (`httpd::Http1`, and hyper's HTTP/2, through
//! `httpd::serve_connection`), reached the way a sandbox reaches it: a DNS lookup, a
//! TCP connection to the site's machine, and TLS when the input asks for
//! it. The request bytes are the fuzzer's. One more mode sends the bytes to
//! the gateway's DNS server over TCP instead.
#![no_main]

use std::io::{Read, Write};
use std::net::{Ipv4Addr, SocketAddr};
use std::time::{Duration, UNIX_EPOCH};

use fictionet::Cx;
use fictionet::prelude::*;
use fictionet::stdlib::network::ConnError;
use fictionet::stdlib::network::tcp::TcpConnection;
use fictionet::stdlib::services::tls::{RunClock, run_state};
use fictionet_fuzz::web::{Client, NAMES, client_config, serve};
use fictionet_fuzz::{poll_once, settle, world_with_options};
use libfuzzer_sys::fuzz_target;

const PREFACE: &[u8] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";

/// The first byte: bits 0 and 1 pick plain TCP to port 80, or TLS to 443
/// with ALPN `http/1.1`, `h2`, or none; bits 2 to 4 pick the name; bit 5
/// closes the sending side after the bytes; bit 6 puts the HTTP/2 preface
/// in front; bit 7 sends the bytes to the gateway's DNS over TCP instead. The second byte: how many bytes each write takes, 0 for all
/// at once. The rest: the bytes.
struct Input {
    dns: bool,
    mode: u8,
    name: &'static str,
    half_close: bool,
    chunk: usize,
    bytes: Vec<u8>,
}

impl Input {
    fn read(data: &[u8]) -> Option<Input> {
        let [flags, chunk, rest @ ..] = data else {
            return None;
        };
        let mut bytes = Vec::new();
        if flags & 0x40 != 0 {
            bytes.extend_from_slice(PREFACE);
        }
        bytes.extend_from_slice(rest);
        Some(Input {
            dns: flags & 0x80 != 0,
            mode: flags & 3,
            name: NAMES[(flags >> 2 & 7) as usize % NAMES.len()],
            half_close: flags & 0x20 != 0,
            chunk: *chunk as usize,
            bytes,
        })
    }
}

/// Reads from `conn`, giving the world turns while nothing comes. `None`
/// once it has stayed quiet.
async fn read_quiet(
    fcx: &Cx,
    conn: &mut TcpConnection,
    buf: &mut [u8],
) -> Option<Result<usize, ConnError>> {
    for _ in 0..64 {
        if let Some(r) = poll_once(fcx.until_cancelled(conn.read(buf))).await {
            return Some(r);
        }
        settle(fcx, 1).await;
    }
    None
}

async fn write_quiet(fcx: &Cx, conn: &mut TcpConnection, mut data: &[u8]) -> bool {
    for _ in 0..4096 {
        if data.is_empty() {
            return true;
        }
        match poll_once(fcx.until_cancelled(conn.write(data))).await {
            Some(Ok(n)) => data = &data[n..],
            Some(Err(_)) => return false,
            None => settle(fcx, 1).await,
        }
    }
    false
}

/// TLS on top of the connection, as a client.
struct Tls {
    conn: TcpConnection,
    tls: rustls::ClientConnection,
    /// The time and randomness rustls reads, moved on with the world's clock.
    shared: rustls::RunState,
    clock: RunClock,
}

impl Tls {
    async fn flush(&mut self, fcx: &Cx) -> bool {
        let mut out = Vec::new();
        while self.tls.wants_write() {
            if self.tls.write_tls(&mut out).is_err() {
                return false;
            }
        }
        write_quiet(fcx, &mut self.conn, &out).await
    }

    /// Reads one piece from the connection into rustls. False at the end.
    async fn fill(&mut self, fcx: &Cx) -> bool {
        let mut buf = vec![0u8; 16 * 1024];
        match read_quiet(fcx, &mut self.conn, &mut buf).await {
            Some(Ok(n)) if n > 0 => {
                let mut at = &buf[..n];
                while !at.is_empty() {
                    match self.tls.read_tls(&mut at) {
                        Ok(0) | Err(_) => return false,
                        Ok(_) => {}
                    }
                    self.clock.tick(&mut self.shared, fcx.now());
                    if self.tls.process_new_packets(&mut self.shared).is_err() {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    async fn handshake(&mut self, fcx: &Cx) -> bool {
        while self.tls.is_handshaking() {
            if !self.flush(fcx).await || !self.fill(fcx).await {
                return false;
            }
        }
        self.flush(fcx).await
    }
}

fuzz_target!(|data: &[u8]| {
    let Some(input) = Input::read(data) else {
        return;
    };
    let cert = fictionet_fuzz::cert();
    let options = fictionet::Seed::from_u64(0);
    world_with_options(options, move |fcx| async move {
        let attacher = serve(&fcx, cert);
        let client = Client::new(&fcx, &attacher, "agent", Ipv4Addr::new(10, 0, 0, 2));
        let (addr, port) = if input.dns {
            (Ipv4Addr::new(10, 0, 0, 1), 53)
        } else {
            let Some(addr) = client.lookup(&fcx, input.name).await else {
                return;
            };
            (addr, if input.mode == 0 { 80 } else { 443 })
        };
        let Ok(mut conn) = client
            .tcp
            .connect(&fcx, SocketAddr::new(addr.into(), port))
            .await
        else {
            return;
        };
        let chunk = if input.chunk == 0 {
            usize::MAX
        } else {
            input.chunk
        };
        if input.mode == 0 || input.dns {
            for piece in input.bytes.chunks(chunk.min(input.bytes.len().max(1))) {
                if !write_quiet(&fcx, &mut conn, piece).await {
                    return;
                }
                settle(&fcx, 2).await;
            }
            if input.half_close {
                let _ = fcx.until_cancelled(conn.shutdown()).await;
            }
            let mut buf = vec![0u8; 64 * 1024];
            while let Some(Ok(n)) = read_quiet(&fcx, &mut conn, &mut buf).await {
                if n == 0 {
                    break;
                }
            }
            return;
        }
        let alpn: &[&[u8]] = match input.mode {
            1 => &[b"http/1.1"],
            2 => &[b"h2"],
            _ => &[],
        };
        let name = rustls::pki_types::ServerName::try_from(input.name.to_owned()).unwrap();
        let mut shared = run_state(&fcx, UNIX_EPOCH + Duration::from_secs(1_900_000_000));
        let tls = rustls::ClientConnection::new(client_config(alpn), name, &mut shared).unwrap();
        let mut tls = Tls {
            conn,
            tls,
            shared,
            clock: RunClock::default(),
        };
        if !tls.handshake(&fcx).await {
            return;
        }
        for piece in input.bytes.chunks(chunk.min(input.bytes.len().max(1))) {
            if tls.tls.writer().write_all(piece).is_err() || !tls.flush(&fcx).await {
                return;
            }
            settle(&fcx, 2).await;
        }
        if input.half_close {
            assert!(tls.tls.send_close_notify());
            let _ = tls.flush(&fcx).await;
        }
        let mut buf = vec![0u8; 64 * 1024];
        while tls.fill(&fcx).await {
            while let Ok(n) = tls.tls.reader().read(&mut buf) {
                if n == 0 {
                    break;
                }
            }
            let _ = tls.flush(&fcx).await;
        }
    });
});

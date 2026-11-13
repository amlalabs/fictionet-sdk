//! `fictionet attach http-proxy` and `attach socks5`: the binary
//! against a `web::Sites` world in this process, with clients that speak
//! the proxy protocols by hand, and curl.
//!
//! The Docker test in `tests/docker/proxy` runs the same engine with more
//! clients (wget, git, Python, Go, Node) and measures it.

use crate::common::io;
use fictionet_test_support::{certs, temp};

use io::read_all;

use fictionet::InterfaceExt;
use std::collections::HashSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use axum::extract::DefaultBodyLimit;
use axum::routing::{get, post};
use fictionet::stdlib::world::net::{Application, Arrival, Port};
use fictionet::stdlib::{protocols::http1, services::tls, web};
use rustls::pki_types::PrivateKeyDer;

const BIN: &str = env!("CARGO_BIN_EXE_fictionet");
const TOKEN: &str = "tok-3f9a2c";
/// "relay:tok-3f9a2c" in base64.
const BASIC: &str = "Basic cmVsYXk6dG9rLTNmOWEyYw==";
/// The address `secure.test` has, with TLS on 443.
const SECURE: Ipv4Addr = Ipv4Addr::new(203, 0, 113, 10);
/// The address `zero.test` has, with an HTTP answer on TCP port 0.
const ZERO: Ipv4Addr = Ipv4Addr::new(203, 0, 113, 30);

/// A service on the literal TCP port 0: reads one request head and answers.
struct ZeroPort;

impl Application for ZeroPort {
    fn serve_connection(
        &self,
        fcx: fictionet::Cx,
        arrival: Arrival,
    ) -> std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>> {
        use fictionet::tokio::ConnectionTokioExt;
        use tokio::io::{AsyncReadExt, AsyncWriteExt};

        Box::pin(async move {
            let mut conn = arrival.conn.into_tokio(&fcx);
            let mut head = Vec::new();
            while !head.ends_with(b"\r\n\r\n") {
                match conn.read_u8().await {
                    Ok(b) => head.push(b),
                    Err(_) => return,
                }
            }
            let _ = conn
                .write_all(
                    b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: close\r\n\r\nzero\n",
                )
                .await;
            let _ = conn.shutdown().await;
        })
    }
}

/// A world in a thread: `plain.test` (plain HTTP) and `secure.test`
/// (HTTPS, at 203.0.113.10), every other name NXDOMAIN.
#[derive(Default)]
struct Queries(Mutex<std::collections::HashMap<String, usize>>);

struct World {
    dir: PathBuf,
    sock: String,
    stop: Option<fictionet::End>,
    thread: Option<std::thread::JoinHandle<()>>,
    /// The source and destination IPv4 addresses of the packets a
    /// [`World::black_hole`] has taken in.
    seen: Arc<(Mutex<HashSet<[u8; 8]>>, Condvar)>,
    /// How many `A` queries for each name reached the world's DNS.
    queries: Arc<Queries>,
}

impl World {
    fn start() -> World {
        Self::with_site(None)
    }

    fn with_site(raw: Option<ResetSite>) -> World {
        let dir = temp::dir();
        let sock = dir.join("w.sock").to_str().unwrap().to_owned();
        let ca_path = dir.join("ca.pem");
        let (stop, mut stopped) = fictionet::pair();
        let sock2 = sock.clone();
        let queries: Arc<Queries> = Arc::default();
        let queries2 = queries.clone();
        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let thread = std::thread::spawn(move || {
            let (attacher, attachments) = fictionet::attachments();
            let listening = fictionet::listen(
                fictionet::WorldSocket::UnixSocket(sock2.clone().into()),
                attacher,
            )
            .unwrap();
            // Axum runs WebSockets in tokio tasks.
            let rt = tokio::runtime::Builder::new_multi_thread()
                .worker_threads(2)
                .enable_all()
                .build()
                .unwrap();
            let _entered = rt.enter();
            let _ = fictionet::block_on(fictionet::run(
                fictionet::Seed::random(),
                move |fcx| async move {
                    let attachments = fictionet_test_support::sandbox::watch_dns(
                        &fcx,
                        attachments,
                        move |name, kind| {
                            if kind == fictionet::stdlib::protocols::dns::rr::RecordType::A {
                                *queries2
                                    .0
                                    .lock()
                                    .unwrap()
                                    .entry(name.to_ascii().trim_end_matches('.').to_owned())
                                    .or_default() += 1;
                            }
                        },
                    );
                    let (chain, key) = certs(&fcx, &ca_path);
                    ready_tx.send(()).unwrap();
                    let config = Arc::new(tls::CertifiedKey { chain, key });
                    let app = axum::Router::new()
                        .route("/", get(|| async { "plain site\n" }))
                        .route("/mb", get(|| async { vec![b'x'; 1 << 20] }))
                        .route("/upload", post(upload).layer(DefaultBodyLimit::disable()));
                    let secure = axum::Router::new().route("/", get(|| async { "secure site\n" }));

                    let mut net = web::Sites::new(
                        fictionet::stdlib::world::net::Pools {
                            v4: Some("104.18.0.0/15".parse().unwrap()),
                            v6: Some("2606:4700:100::/48".parse().unwrap()),
                        },
                        move |host: &str| match host {
                            "plain.test" => Some(web::SiteConfig::handler(
                                fictionet_extras::httpd::tower(app.clone()),
                            )),
                            "ws.test" => {
                                Some(web::SiteConfig::handler(fictionet_test_support::EchoSocket))
                            }
                            "secure.test" => Some(
                                web::SiteConfig::handler(fictionet_extras::httpd::tower(
                                    secure.clone(),
                                ))
                                .at(SECURE)
                                .tls(config.clone()),
                            ),
                            _ => None,
                        },
                    )
                    .into_net();
                    if let Some(raw) = raw {
                        net = net.host("reset", |h| {
                            h.at("203.0.113.20".parse::<Ipv4Addr>().unwrap())
                                .port_server(80, Port::new(raw))
                        });
                    }
                    net = net.host("zero", |h| {
                        h.at(ZERO)
                            .dns_name("zero.test")
                            .port_server(0, Port::new(ZeroPort))
                            .port_server(8080, Port::new(ZeroPort))
                    });
                    net.start(&fcx, attachments)?;
                    assert_eq!(stopped.recv(&fcx).await, Err(fictionet::RecvError::Closed));
                    // Ends the run: every attachment closes.
                    Err::<(), fictionet::Error>(fictionet::Error::msg("stopped"))
                },
            ));
            drop(listening);
        });
        ready_rx.recv().unwrap();
        World {
            dir,
            sock,
            stop: Some(stop),
            thread: Some(thread),
            seen: Arc::default(),
            queries,
        }
    }

    /// A world that takes every packet from every sandbox and answers
    /// none. A connection through attach waits for an answer to its SYN
    /// until the world stops.
    fn black_hole() -> World {
        Self::with_packets(|_| Vec::new())
    }

    /// A raw world whose replies are chosen by the test.
    fn with_packets(
        answer: impl Fn(&[u8]) -> Vec<fictionet::Packet> + Send + Sync + 'static,
    ) -> World {
        use fictionet::{Interface, InterfaceExt};
        let answer = Arc::new(answer);
        let dir = temp::dir();
        let sock = dir.join("w.sock").to_str().unwrap().to_owned();
        let (stop, mut stopped) = fictionet::pair();
        let seen: Arc<(Mutex<HashSet<[u8; 8]>>, Condvar)> = Arc::default();
        let (sock2, seen2) = (sock.clone(), seen.clone());
        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let thread = std::thread::spawn(move || {
            let (attacher, mut attachments) = fictionet::attachments();
            let listening = fictionet::listen(
                fictionet::WorldSocket::UnixSocket(sock2.clone().into()),
                attacher,
            )
            .unwrap();
            ready_tx.send(()).unwrap();
            let _ = fictionet::block_on(fictionet::run(
                fictionet::Seed::from_u64(1),
                move |fcx| async move {
                    fcx.spawn(move |fcx| async move {
                        while let Ok(mut sandbox) = attachments.next(&fcx).await {
                            let seen = seen2.clone();
                            let answer = answer.clone();
                            fcx.spawn(move |fcx| async move {
                                while let Ok(p) = sandbox.recv(&fcx).await {
                                    if let Some(addrs) = p.get(12..20) {
                                        seen.0.lock().unwrap().insert(addrs.try_into().unwrap());
                                        seen.1.notify_all();
                                    }
                                    for reply in answer(&p[..]) {
                                        sandbox.send(reply);
                                    }
                                }
                                Ok(())
                            });
                        }
                        Ok(())
                    });
                    assert_eq!(stopped.recv(&fcx).await, Err(fictionet::RecvError::Closed));
                    // Ends the run: every attachment closes.
                    Err::<(), fictionet::Error>(fictionet::Error::msg("stopped"))
                },
            ));
            drop(listening);
        });
        ready_rx.recv().unwrap();
        World {
            dir,
            sock,
            stop: Some(stop),
            thread: Some(thread),
            seen,
            queries: Arc::default(),
        }
    }

    fn ca(&self) -> PathBuf {
        self.dir.join("ca.pem")
    }

    /// Ends the world: attach reads its connection close.
    fn stop(&mut self) {
        drop(self.stop.take());
        if let Some(t) = self.thread.take() {
            t.join().unwrap();
        }
    }
}

impl Drop for World {
    fn drop(&mut self) {
        self.stop();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// Resets only after the test has received the response prefix, or after
/// the site has read the upload prefix. No timer decides how much gets through.
struct ResetSite {
    download: bool,
    reset: Mutex<Option<tokio::sync::oneshot::Receiver<()>>>,
}

impl Application for ResetSite {
    fn serve_connection(
        &self,
        fcx: fictionet::Cx,
        arrival: Arrival,
    ) -> std::pin::Pin<Box<dyn std::future::Future<Output = ()> + Send>> {
        use fictionet::tokio::ConnectionTokioExt;
        use tokio::io::{AsyncReadExt, AsyncWriteExt};

        let download = self.download;
        let reset = self.reset.lock().unwrap().take().unwrap();
        Box::pin(async move {
            let mut conn = arrival.conn.into_tokio(&fcx);
            let mut head = Vec::new();
            while !head.ends_with(b"\r\n\r\n") {
                head.push(conn.read_u8().await.unwrap());
            }
            if download {
                conn.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n")
                    .await
                    .unwrap();
                conn.write_all(&[b'x'; 100]).await.unwrap();
            } else {
                // Make the client send its body after the proxy has read
                // the request head, so this tests the streaming upload.
                conn.write_all(b"HTTP/1.1 100 Continue\r\n\r\n")
                    .await
                    .unwrap();
                let mut prefix = [0; 1000];
                conn.read_exact(&mut prefix).await.unwrap();
                assert_eq!(prefix, [b'x'; 1000]);
            }
            reset.await.unwrap();
            arrival.socket.reset();
        })
    }
}

/// Answers a POST with the number of bytes in its body.
async fn upload(body: axum::body::Body) -> String {
    use http_body_util::BodyExt;
    let mut body = body;
    let mut n = 0usize;
    while let Some(Ok(frame)) = body.frame().await {
        n += frame.data_ref().map_or(0, |d| d.len());
    }
    format!("{n}\n")
}

/// A CA, written to `ca_path`, and a certificate for `secure.test`.
fn certs(
    fcx: &fictionet::Cx,
    ca_path: &Path,
) -> (
    Vec<rustls::pki_types::CertificateDer<'static>>,
    PrivateKeyDer<'static>,
) {
    let (ca, leaf) = certs::issue(fcx, "proxy test CA", &["secure.test"]).unwrap();
    std::fs::write(ca_path, ca.cert_pem()).unwrap();
    (leaf.chain, leaf.key)
}

/// A running attach.
struct Attach {
    child: Option<Child>,
    addr: SocketAddr,
    log: Arc<(Mutex<String>, Condvar)>,
    reader: Option<std::thread::JoinHandle<()>>,
}

impl Attach {
    /// Starts attach with `kind` on a free port and waits until it says
    /// it is attached.
    fn start(world: &World, kind: &str, name: &str, ip: &str) -> Attach {
        let token = world.dir.join("token");
        std::fs::write(&token, format!("{TOKEN}\n")).unwrap();
        let mut child = Command::new(BIN)
            .args([
                "attach",
                kind,
                "--world",
                &format!("unix:{}", world.sock),
                "--name",
                name,
            ])
            .args([
                "--listen",
                "127.0.0.1:0",
                "--token-file",
                token.to_str().unwrap(),
            ])
            .args(["--ip-addr", ip, "--dns", "10.0.0.1"])
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut lines = BufReader::new(child.stderr.take().unwrap()).lines();
        let first = lines.next().unwrap().unwrap();
        // "... attached; HTTP proxy on 127.0.0.1:41234, as ..."
        let addr = first
            .split(" on ")
            .nth(1)
            .and_then(|r| r.split(',').next())
            .unwrap_or_else(|| panic!("{first}"));
        let addr: SocketAddr = addr.parse().unwrap();
        let log = Arc::new((Mutex::new(format!("{first}\n")), Condvar::new()));
        let log2 = log.clone();
        let reader = std::thread::spawn(move || {
            for line in lines.map_while(Result::ok) {
                log2.0.lock().unwrap().push_str(&(line + "\n"));
                log2.1.notify_all();
            }
        });
        Attach {
            child: Some(child),
            addr,
            log,
            reader: Some(reader),
        }
    }

    fn connect(&self) -> TcpStream {
        let s = TcpStream::connect(self.addr).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
        s
    }

    fn log(&self) -> String {
        self.log.0.lock().unwrap().clone()
    }

    /// Waits up to 5 s for attach to log a line containing `text`. Lines
    /// about a connection come when it ends.
    fn logged(&self, text: &str) -> bool {
        self.logged_within(text, Instant::now() + Duration::from_secs(5))
    }

    fn logged_within(&self, text: &str, deadline: Instant) -> bool {
        let (log, _) = self
            .log
            .1
            .wait_timeout_while(
                self.log.0.lock().unwrap(),
                deadline.saturating_duration_since(Instant::now()),
                |log| !log.contains(text),
            )
            .unwrap();
        log.contains(text)
    }

    /// Waits for attach to exit, at most 10 s.
    fn wait(&mut self) -> std::process::ExitStatus {
        let mut child = self.child.take().unwrap();
        let (child, status) = fictionet_test_support::within(Duration::from_secs(10), move || {
            let status = child.wait().unwrap();
            (child, status)
        });
        self.child = Some(child);
        self.reader.take().unwrap().join().unwrap();
        status
    }
}

impl Drop for Attach {
    fn drop(&mut self) {
        if let Some(child) = &mut self.child {
            let _ = child.kill();
            let _ = child.wait();
        }
        if let Some(reader) = self.reader.take() {
            let _ = reader.join();
        }
    }
}

fn tcp_pair() -> (TcpStream, TcpStream) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let client = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
    let (server, _) = listener.accept().unwrap();
    client
        .set_read_timeout(Some(Duration::from_secs(30)))
        .unwrap();
    (client, server)
}

#[test]
#[should_panic(expected = "read until EOF")]
fn timeout_is_not_close() {
    let (mut client, server) = tcp_pair();
    client
        .set_read_timeout(Some(Duration::from_millis(200)))
        .unwrap();
    read_all(&mut client);
    drop(server);
}

#[test]
#[should_panic(expected = "ConnectionReset")]
fn injected_read_error_after_header() {
    use std::os::fd::AsRawFd;

    let (mut client, mut server) = tcp_pair();
    server.write_all(b"HTTP/1.1 200 OK\r\n").unwrap();
    let linger = libc::linger {
        l_onoff: 1,
        l_linger: 0,
    };
    // SAFETY: server owns the socket; linger's pointer and length match SO_LINGER.
    let result = unsafe {
        libc::setsockopt(
            server.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_LINGER,
            (&raw const linger).cast(),
            std::mem::size_of_val(&linger) as libc::socklen_t,
        )
    };
    assert_eq!(result, 0, "{}", std::io::Error::last_os_error());
    drop(server);
    read_all(&mut client);
}

/// Reads one HTTP head, byte by byte, so nothing after it is taken.
fn read_head(s: &mut impl Read) -> String {
    let head = io::read_until(s, b"\r\n\r\n");
    String::from_utf8_lossy(&head).into_owned()
}

#[test]
#[should_panic(expected = "read until delimiter")]
fn incomplete_http_head_is_rejected() {
    read_head(&mut b"HTTP/1.1 200 OK\r\n".as_slice());
}

/// Sends `CONNECT target` with `auth`, and returns the answer's head.
fn connect(a: &Attach, target: &str, auth: Option<&str>) -> (TcpStream, String) {
    let mut s = a.connect();
    let auth = auth
        .map(|v| format!("Proxy-Authorization: {v}\r\n"))
        .unwrap_or_default();
    write!(
        s,
        "CONNECT {target} HTTP/1.1\r\nHost: {target}\r\n{auth}\r\n"
    )
    .unwrap();
    let head = read_head(&mut s);
    (s, head)
}

/// An HTTP/1.1 request with `Connection: close` on `s`, and the whole
/// answer.
fn http_get(s: &mut TcpStream, host: &str, path: &str) -> String {
    write!(
        s,
        "GET {path} HTTP/1.1\r\nHost: {host}\r\nConnection: close\r\n\r\n"
    )
    .unwrap();
    String::from_utf8_lossy(&read_all(s)).into_owned()
}

fn body(answer: &str) -> &str {
    answer.split_once("\r\n\r\n").map_or("", |(_, b)| b)
}

/// The SOCKS5 greeting and login. Returns the server's two answers.
fn socks_login(s: &mut TcpStream, user: &[u8], password: &[u8]) -> ([u8; 2], [u8; 2]) {
    s.write_all(&[5, 1, 2]).unwrap();
    let mut method = [0u8; 2];
    s.read_exact(&mut method).unwrap();
    let mut login = vec![1, user.len() as u8];
    login.extend_from_slice(user);
    login.push(password.len() as u8);
    login.extend_from_slice(password);
    s.write_all(&login).unwrap();
    let mut status = [0u8; 2];
    s.read_exact(&mut status).unwrap();
    (method, status)
}

/// A SOCKS5 CONNECT by name, after logging in with the token. Returns the
/// stream and the reply.
fn socks_connect(a: &Attach, name: &str, port: u16) -> (TcpStream, [u8; 10]) {
    let mut s = a.connect();
    assert_eq!(
        socks_login(&mut s, b"relay", TOKEN.as_bytes()),
        ([5, 2], [1, 0])
    );
    let mut req = vec![5, 1, 0, 3, name.len() as u8];
    req.extend_from_slice(name.as_bytes());
    req.extend_from_slice(&port.to_be_bytes());
    s.write_all(&req).unwrap();
    let mut reply = [0u8; 10];
    s.read_exact(&mut reply).unwrap();
    (s, reply)
}

#[test]
fn http_door_connects_and_forwards() {
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "h1", "10.0.0.2");

    // CONNECT, then HTTP inside the tunnel.
    let (mut s, head) = connect(&a, "plain.test:80", Some(BASIC));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
    let answer = http_get(&mut s, "plain.test", "/");
    assert!(answer.starts_with("HTTP/1.1 200 OK\r\n"), "{answer}");
    assert_eq!(body(&answer), "plain site\n");
    // The tunnel ends, and is logged, once both sides have closed.
    drop(s);

    // A plain-HTTP request in absolute form: passed on, and answered with
    // Connection: close.
    let mut s = a.connect();
    write!(s, "GET http://plain.test/ HTTP/1.1\r\nHost: plain.test\r\nProxy-Authorization: {BASIC}\r\n\r\n").unwrap();
    let answer = String::from_utf8_lossy(&read_all(&mut s)).into_owned();
    assert!(answer.starts_with("HTTP/1.1 200 OK\r\n"), "{answer}");
    assert!(answer.contains("\r\nConnection: close\r\n"), "{answer}");
    assert_eq!(body(&answer), "plain site\n");
    drop(s);

    // Bearer works too, and the CONNECT target may be an address. (Sites
    // gives plain.test its address at the first lookup, above.)
    let (_, head) = connect(&a, "104.18.0.1:80", Some(&format!("Bearer {TOKEN}")));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");

    assert!(
        a.logged("CONNECT plain.test:80 (104.18.0.1) 200"),
        "{}",
        a.log()
    );
    assert!(
        a.logged("GET http://plain.test:80/ (104.18.0.1) 200"),
        "{}",
        a.log()
    );
}

/// A service at TCP port 0 is reachable from a TUN sandbox; a sandbox
/// behind the HTTP door must reach it too, by CONNECT and by absolute URI.
#[test]
fn port_zero_through_the_http_door() {
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "zero-http", "10.0.0.2");

    // The same service at 8080: the control.
    let (mut s, head) = connect(&a, "203.0.113.30:8080", Some(BASIC));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
    let answer = http_get(&mut s, "203.0.113.30:8080", "/");
    assert_eq!(body(&answer), "zero\n", "{answer}");
    drop(s);

    let (mut s, head) = connect(&a, "203.0.113.30:0", Some(BASIC));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
    let answer = http_get(&mut s, "203.0.113.30:0", "/");
    assert!(answer.starts_with("HTTP/1.1 200 OK\r\n"), "{answer}");
    assert_eq!(body(&answer), "zero\n");
    drop(s);

    let mut s = a.connect();
    write!(
        s,
        "GET http://zero.test:0/ HTTP/1.1\r\nHost: zero.test:0\r\nProxy-Authorization: {BASIC}\r\n\r\n"
    )
    .unwrap();
    let answer = String::from_utf8_lossy(&read_all(&mut s)).into_owned();
    assert!(answer.starts_with("HTTP/1.1 200 OK\r\n"), "{answer}");
    assert_eq!(body(&answer), "zero\n");
}

/// The same service through the SOCKS5 door: CONNECT to port 0 must
/// succeed, as it does for any other listening port.
#[test]
fn port_zero_through_the_socks5_door() {
    let world = World::start();
    let a = Attach::start(&world, "socks5", "zero-socks", "10.0.0.3");

    // The same service at 8080: the control.
    let (mut s, reply) = socks_connect(&a, "zero.test", 8080);
    assert_eq!(reply[..2], [5, 0], "SOCKS5 reply {reply:?}: {}", a.log());
    let answer = http_get(&mut s, "zero.test:8080", "/");
    assert_eq!(body(&answer), "zero\n", "{answer}");
    drop(s);

    let (mut s, reply) = socks_connect(&a, "zero.test", 0);
    assert_eq!(reply[..2], [5, 0], "SOCKS5 reply {reply:?}: {}", a.log());
    let answer = http_get(&mut s, "zero.test:0", "/");
    assert!(answer.starts_with("HTTP/1.1 200 OK\r\n"), "{answer}");
    assert_eq!(body(&answer), "zero\n");
}

#[test]
fn upstream_truncates_after_headers() {
    let (reset, when) = tokio::sync::oneshot::channel();
    let world = World::with_site(Some(ResetSite {
        download: true,
        reset: Mutex::new(Some(when)),
    }));
    let a = Attach::start(&world, "http-proxy", "truncated", "10.0.0.2");
    let mut s = a.connect();
    write!(
        s,
        "GET http://203.0.113.20/ HTTP/1.1\r\nHost: 203.0.113.20\r\nProxy-Authorization: {BASIC}\r\n\r\n"
    )
    .unwrap();
    s.shutdown(std::net::Shutdown::Write).unwrap();
    let head = read_head(&mut s);
    assert!(head.starts_with("HTTP/1.1 200 OK\r\n"), "{head}");
    assert!(head.to_lowercase().contains("content-length: 1000\r\n"));
    let mut prefix = [0; 100];
    s.read_exact(&mut prefix).unwrap();
    assert_eq!(prefix, [b'x'; 100]);
    reset.send(()).unwrap();
    let mut rest = Vec::new();
    let error = s
        .read_to_end(&mut rest)
        .expect_err("truncated body must reset");
    assert_eq!(error.kind(), std::io::ErrorKind::ConnectionReset);
    assert!(rest.is_empty());
    assert!(a.logged("ended early by the world"), "{}", a.log());
    let log = a.log();
    let line = log.lines().find(|l| l.contains("GET http://")).unwrap();
    // Forwarded counts exclude the HTTP heads in both directions.
    assert!(line.contains("200, 0 bytes up, 100 down,"), "{line}");
    assert_eq!(
        line.matches("ended early by the world").count(),
        1,
        "{line}"
    );
}

#[test]
fn upload_fails_after_prefix() {
    let (reset, when) = tokio::sync::oneshot::channel();
    let world = World::with_site(Some(ResetSite {
        download: false,
        reset: Mutex::new(Some(when)),
    }));
    let a = Attach::start(&world, "http-proxy", "upload", "10.0.0.2");
    let mut s = a.connect();
    write!(
        s,
        "POST http://203.0.113.20/ HTTP/1.1\r\nHost: 203.0.113.20\r\nProxy-Authorization: {BASIC}\r\nContent-Length: 1000000\r\n\r\n"
    )
    .unwrap();
    assert!(read_head(&mut s).starts_with("HTTP/1.1 100 Continue\r\n"));
    s.write_all(&[b'x'; 1000]).unwrap();
    reset.send(()).unwrap();
    // Keep the upload open. Its count must survive the proxy dropping it.
    let mut response = Vec::new();
    s.read_to_end(&mut response).expect("complete proxy error");
    assert_eq!(
        fictionet_test_support::response(&response, "POST", false)
            .head
            .status,
        502
    );
    // The log can follow the 502 by the documented five-second upload grace.
    assert!(
        a.logged_within(
            "ended early by the world",
            Instant::now() + Duration::from_secs(10)
        ),
        "{}",
        a.log()
    );
    let log = a.log();
    let line = log.lines().find(|l| l.contains("POST http://")).unwrap();
    assert!(line.contains("502, 1000 bytes up, 0 down,"), "{line}");
    assert!(!line.contains("200,"), "{line}");
    assert!(line.contains("no answer from the site"), "{line}");
    assert_eq!(
        line.matches("ended early by the world").count(),
        1,
        "{line}"
    );
}

#[test]
fn https_through_both_doors_with_curl() {
    let world = World::start();
    let h = Attach::start(&world, "http-proxy", "c1", "10.0.0.2");
    let s = Attach::start(&world, "socks5", "c2", "10.0.0.3");
    let ca = world.ca();
    let run = |proxy: String, url: &str, ca: Option<&Path>| {
        let mut c = Command::new("curl");
        c.args(["-sS", "-m", "20", "-x", &proxy, url]);
        if let Some(ca) = ca {
            c.arg("--cacert").arg(ca);
        }
        let out = c.output().expect("curl is not installed");
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
    };
    let http = format!("http://relay:{TOKEN}@{}", h.addr);
    let socks = format!("socks5h://relay:{TOKEN}@{}", s.addr);
    assert_eq!(
        run(http.clone(), "https://secure.test/", Some(&ca)),
        "secure site\n"
    );
    assert_eq!(
        run(http.clone(), "http://plain.test/", None),
        "plain site\n"
    );
    assert_eq!(
        run(socks.clone(), "https://secure.test/", Some(&ca)),
        "secure site\n"
    );
    assert_eq!(
        run(socks.clone(), "http://plain.test/", None),
        "plain site\n"
    );
    // TLS is end to end: without the world's CA, curl refuses the site.
    assert!(run(http.clone(), "https://secure.test/", None).contains("(60)"));
    // Failures, as curl reports them.
    assert!(run(http.clone(), "https://nope.test/", None).contains("response 502"));
    assert!(run(socks.clone(), "https://nope.test/", None).contains("(4)"));
    assert!(
        run(format!("http://{}", h.addr), "https://secure.test/", None).contains("response 407")
    );
    assert!(
        run(
            format!("socks5h://relay:wrong@{}", s.addr),
            "https://secure.test/",
            None
        )
        .contains("rejected")
    );
}

/// An axum WebSocket handler in the world, through the HTTP door with a
/// plain `ws://` request: the upgrade passes through, then messages go
/// both ways.
#[test]
fn websockets_pass_through_the_http_door() {
    use fictionet::stdlib::codec::{Stream, Wire};
    use fictionet::stdlib::protocols::websocket::{Message, Messages};
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "ws1", "10.0.0.2");
    let mut s = a.connect();
    write!(
        s,
        "GET http://ws.test/echo HTTP/1.1\r\nHost: ws.test\r\nProxy-Authorization: {BASIC}\r\nUpgrade: websocket\r\n\
         Connection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n"
    )
    .unwrap();
    let head = read_head(&mut s).to_lowercase();
    assert!(head.starts_with("http/1.1 101 "), "{head}");
    assert!(head.contains("\r\nupgrade: websocket\r\n"), "{head}");
    assert!(
        head.contains("sec-websocket-accept: s3pplmbitxaq9kygzzhzrbk+xoo="),
        "{head}"
    );
    let frame = Message::Text("hello".into())
        .to_frame(Some([9, 8, 7, 6]))
        .unwrap();
    s.write_all(&frame.to_bytes().unwrap()).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    let mut stream = Stream::new(Messages::for_receiver(
        fictionet::stdlib::codec::Side::Client,
    ));
    let mut buf = [0u8; 1024];
    let reply = loop {
        if let Some(m) = stream.next() {
            break m.unwrap();
        }
        let n = s.read(&mut buf).unwrap();
        assert!(n > 0, "the WebSocket closed");
        assert_eq!(stream.push(&buf[..n]), n);
    };
    assert_eq!(reply, Message::Text("echo: hello".into()));
}

#[test]
fn tokens_are_checked() {
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "t1", "10.0.0.2");
    for auth in [
        None,
        Some("Basic cmVsYXk6d3Jvbmc="),
        Some("Bearer wrong"),
        Some("Basic !!"),
    ] {
        let (mut s, head) = connect(&a, "plain.test:80", auth);
        assert!(
            head.starts_with("HTTP/1.1 407 Proxy Authentication Required\r\n"),
            "{auth:?}: {head}"
        );
        assert!(
            head.contains("Proxy-Authenticate: Basic realm=\"proxy\""),
            "{head}"
        );
        let why = if auth.is_some() {
            "wrong token"
        } else {
            "no token"
        };
        let expected = format!("{why}: give the sandbox's token as the proxy password\n");
        assert!(
            head.contains(&format!("\r\nContent-Length: {}\r\n", expected.len())),
            "{head}"
        );
        assert_eq!(read_all(&mut s), expected.as_bytes(), "body, then EOF");
    }
    // Plain-HTTP requests need it too.
    let mut s = a.connect();
    write!(
        s,
        "GET http://plain.test/ HTTP/1.1\r\nHost: plain.test\r\n\r\n"
    )
    .unwrap();
    let answer = read_all(&mut s);
    let answer = fictionet_test_support::response(&answer, "GET", false);
    assert_eq!(answer.head.version, http1::Version::Http11);
    assert_eq!(answer.head.status, 407);
    assert_eq!(
        answer.body,
        b"no token: give the sandbox's token as the proxy password\n"
    );

    let b = Attach::start(&world, "socks5", "t2", "10.0.0.3");
    let mut s = b.connect();
    assert_eq!(socks_login(&mut s, b"relay", b"wrong"), ([5, 2], [1, 1]));
    assert_eq!(read_all(&mut s), b"", "closed after a wrong token");
    // A client that offers only "no authentication" is turned away.
    let mut s = b.connect();
    s.write_all(&[5, 1, 0]).unwrap();
    assert_eq!(read_all(&mut s), [5, 0xff]);
    assert!(
        a.logged("CONNECT plain.test:80 407 no token"),
        "{}",
        a.log()
    );
    assert!(
        a.logged("CONNECT plain.test:80 407 wrong token"),
        "{}",
        a.log()
    );
    assert!(b.logged("socks5: wrong token"), "{}", b.log());
}

#[test]
fn an_icmp_error_fails_only_one_proxy_connect_to_the_same_destination() {
    use fictionet::stdlib::network::{icmp, ip};

    let pending = Mutex::new(Vec::<Vec<u8>>::new());
    let world = World::with_packets(move |p| {
        let Some(header) = ip::Header::parse_whole(p) else {
            return Vec::new();
        };
        let tcp = header.payload(p);
        if header.protocol != ip::protocol::TCP || tcp.len() < 20 || tcp[13] != 2 {
            return Vec::new();
        }
        let mut pending = pending.lock().unwrap();
        if !pending.iter().any(|syn| syn[20..22] == tcp[..2]) {
            pending.push(p.to_vec());
            if pending.len() == 2 {
                // Both clients are waiting. Only the first flow is unreachable.
                return vec![
                    icmp::host_unreachable(&pending[0], "10.0.0.1".parse().unwrap()).unwrap(),
                ];
            }
        }
        if pending.len() != 2 || pending[1][20..22] != tcp[..2] {
            return Vec::new();
        }
        // Answer the second flow's retransmission, after the error was handled.
        // An immediate SYN-ACK could hide the old destination-wide cancellation.
        let mut reply = tcp[..20].to_vec();
        reply[..2].copy_from_slice(&tcp[2..4]);
        reply[2..4].copy_from_slice(&tcp[..2]);
        let seq = u32::from_be_bytes(tcp[4..8].try_into().unwrap());
        reply[4..8].copy_from_slice(&1000u32.to_be_bytes());
        reply[8..12].copy_from_slice(&seq.wrapping_add(1).to_be_bytes());
        reply[12] = 0x50;
        reply[13] = 0x12;
        reply[16..18].fill(0);
        let sum = ip::transport_checksum(header.dst, header.src, ip::protocol::TCP, &reply);
        reply[16..18].copy_from_slice(&sum.to_be_bytes());
        vec![ip::packet(
            header.dst,
            header.src,
            ip::protocol::TCP,
            &reply,
        )]
    });
    let a = Attach::start(&world, "http-proxy", "icmp", "10.0.0.2");
    let mut clients = [a.connect(), a.connect()];
    for client in &mut clients {
        write!(client, "CONNECT 192.0.2.7:443 HTTP/1.1\r\nHost: 192.0.2.7:443\r\nProxy-Authorization: {BASIC}\r\n\r\n").unwrap();
    }
    let mut replies: Vec<_> = clients.iter_mut().map(read_head).collect();
    replies.sort();
    assert!(replies[0].starts_with("HTTP/1.1 200 "), "{replies:?}");
    assert!(replies[1].starts_with("HTTP/1.1 502 "), "{replies:?}");
    assert!(replies[1].contains("X-Proxy-Error: host unreachable\r\n"));
}

#[test]
fn failures_get_proxy_answers() {
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "f1", "10.0.0.2");
    let cases = [
        (
            "nope.test:443",
            "502 Bad Gateway",
            "no such name in the world",
        ),
        ("plain.test:443", "502 Bad Gateway", "connection refused"),
        // An address with no machine: the world answers "host
        // unreachable", and the answer comes at once.
        ("192.0.2.1:443", "502 Bad Gateway", "host unreachable"),
        // Nothing outside the world: a real address is just another
        // address in the world, and has no machine either.
        ("1.1.1.1:443", "502 Bad Gateway", "host unreachable"),
        (
            "[2606:4700::1111]:443",
            "502 Bad Gateway",
            "IPv6 is not supported: attach's stack is IPv4 only",
        ),
    ];
    for (target, status, why) in cases {
        let (_, head) = connect(&a, target, Some(BASIC));
        assert!(
            head.starts_with(&format!("HTTP/1.1 {status}\r\n")),
            "{target}: {head}"
        );
        assert!(
            head.contains(&format!("X-Proxy-Error: {why}\r\n")),
            "{target}: {head}"
        );
    }
    // A request that is not a proxy request.
    let mut s = a.connect();
    write!(s, "GET / HTTP/1.1\r\nHost: plain.test\r\n\r\n").unwrap();
    let answer = String::from_utf8_lossy(&read_all(&mut s)).into_owned();
    assert!(answer.starts_with("HTTP/1.1 400 "), "{answer}");

    let b = Attach::start(&world, "socks5", "f2", "10.0.0.3");
    for (name, port, code) in [
        ("nope.test", 443, 4),
        ("plain.test", 443, 5),
        ("192.0.2.1", 80, 4),
        ("1.1.1.1", 443, 4),
    ] {
        let (_, reply) = socks_connect(&b, name, port);
        assert_eq!(reply[..2], [5, code], "{name}:{port}");
    }
    // UDP ASSOCIATE: not supported.
    let mut s = b.connect();
    socks_login(&mut s, b"", TOKEN.as_bytes());
    s.write_all(&[5, 3, 0, 1, 0, 0, 0, 0, 0, 0]).unwrap();
    assert_eq!(read_all(&mut s), [5, 7, 0, 1, 0, 0, 0, 0, 0, 0]);
}

#[test]
fn socks5_carries_bytes_both_ways() {
    let world = World::start();
    let a = Attach::start(&world, "socks5", "s1", "10.0.0.2");
    let (mut s, reply) = socks_connect(&a, "plain.test", 80);
    // Succeeded, bound at the sandbox's address.
    assert_eq!(reply[..8], [5, 0, 0, 1, 10, 0, 0, 2]);
    let answer = http_get(&mut s, "plain.test", "/");
    assert_eq!(body(&answer), "plain site\n");
    // By address, with ATYP 1.
    let mut s = a.connect();
    socks_login(&mut s, b"x", TOKEN.as_bytes());
    s.write_all(&[5, 1, 0, 1, 104, 18, 0, 1, 0, 80]).unwrap();
    let mut reply = [0u8; 10];
    s.read_exact(&mut reply).unwrap();
    assert_eq!(reply[1], 0);
    assert_eq!(body(&http_get(&mut s, "plain.test", "/")), "plain site\n");
}

/// Writes a POST of `n` bytes to /upload and returns the answer's body.
fn post_upload(s: &mut TcpStream, n: usize, absolute: bool) -> String {
    let target = if absolute {
        "http://plain.test/upload"
    } else {
        "/upload"
    };
    let auth = if absolute {
        format!("Proxy-Authorization: {BASIC}\r\n")
    } else {
        String::new()
    };
    write!(s, "POST {target} HTTP/1.1\r\nHost: plain.test\r\n{auth}Content-Length: {n}\r\nConnection: close\r\n\r\n").unwrap();
    let chunk = vec![b'u'; 64 * 1024];
    let mut left = n;
    while left > 0 {
        let k = left.min(chunk.len());
        s.write_all(&chunk[..k]).unwrap();
        left -= k;
    }
    body(&String::from_utf8_lossy(&read_all(s))).to_owned()
}

#[test]
fn big_uploads_and_many_downloads_at_once() {
    let world = World::start();
    let a = Attach::start(&world, "http-proxy", "u1", "10.0.0.2");
    let n = 8 << 20;
    let (mut s, head) = connect(&a, "plain.test:80", Some(BASIC));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
    assert_eq!(
        post_upload(&mut s, n, false),
        format!("{n}\n"),
        "through CONNECT"
    );
    let mut s = a.connect();
    assert_eq!(
        post_upload(&mut s, n, true),
        format!("{n}\n"),
        "as a plain-HTTP request"
    );

    // Ten downloads at once, each 1 MiB, all of it.
    let addr = a.addr;
    let threads: Vec<_> = (0..10)
        .map(|_| {
            std::thread::spawn(move || {
                let mut s = TcpStream::connect(addr).unwrap();
                s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
                write!(
                    s,
                    "CONNECT plain.test:80 HTTP/1.1\r\nProxy-Authorization: {BASIC}\r\n\r\n"
                )
                .unwrap();
                let head = read_head(&mut s);
                assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
                write!(
                    s,
                    "GET /mb HTTP/1.1\r\nHost: plain.test\r\nConnection: close\r\n\r\n"
                )
                .unwrap();
                let answer = read_all(&mut s);
                let at = answer.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
                answer.len() - at
            })
        })
        .collect();
    for t in threads {
        assert_eq!(t.join().unwrap(), 1 << 20);
    }
}

#[test]
fn the_world_closing_ends_attach_and_closes_the_port() {
    let mut world = World::start();
    let mut a = Attach::start(&world, "http-proxy", "w1", "10.0.0.2");
    let (_, head) = connect(&a, "plain.test:80", Some(BASIC));
    assert!(head.starts_with("HTTP/1.1 200 "), "{head}");
    world.stop();
    let status = a.wait();
    assert_eq!(status.code(), Some(0), "{}", a.log());
    assert!(
        a.logged("the world closed the connection; the proxy is closed"),
        "{}",
        a.log()
    );
    // Fails closed: nothing listens any more.
    assert!(TcpStream::connect(a.addr).is_err());
}

#[test]
fn a_second_attach_under_the_same_name_is_refused() {
    let world = World::start();
    let _a = Attach::start(&world, "socks5", "dup", "10.0.0.2");
    let token = world.dir.join("token");
    let out = Command::new(BIN)
        .args([
            "attach",
            "http-proxy",
            "--world",
            &format!("unix:{}", world.sock),
            "--name",
            "dup",
        ])
        .args([
            "--listen",
            "127.0.0.1:0",
            "--token-file",
            token.to_str().unwrap(),
            "--ip-addr",
            "10.0.0.3",
            "--dns",
            "10.0.0.1",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(3));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("the world refused: dup is already attached")
    );
}

#[test]
fn proxy_types_refuse_tun_flags_and_need_a_token() {
    let base = [
        "attach",
        "http-proxy",
        "--world",
        "unix:/nowhere",
        "--name",
        "a",
        "--listen",
        "127.0.0.1:0",
    ];
    let out = Command::new(BIN)
        .args(base)
        .args([
            "--token-file",
            "/t",
            "--ip-addr",
            "10.0.0.2",
            "--dns",
            "10.0.0.1",
            "--gateway",
            "10.0.0.1",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("unexpected argument '--gateway'"), "{err}");

    let out = Command::new(BIN)
        .args(base)
        .args(["--ip-addr", "10.0.0.2", "--dns", "10.0.0.1"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("--token-file <TOKEN_FILE>"));

    // A token file that is missing or empty stops attach before it
    // connects to the world.
    let dir = temp::dir();
    let empty = dir.join("empty");
    std::fs::write(&empty, "\n").unwrap();
    for (file, why) in [
        (dir.join("missing"), "reading the token file"),
        (empty, "it is empty"),
    ] {
        let out = Command::new(BIN)
            .args(base)
            .args([
                "--token-file",
                file.to_str().unwrap(),
                "--ip-addr",
                "10.0.0.2",
                "--dns",
                "10.0.0.1",
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(why), "{err}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn clients_waiting_for_a_connection_hear_that_the_world_is_gone() {
    let mut world = World::black_hole();
    let mut h = Attach::start(&world, "http-proxy", "g1", "10.0.0.2");
    let mut s = Attach::start(&world, "socks5", "g2", "10.0.0.3");
    // Clients on both doors, each waiting for an answer to its SYN. Each
    // goes to an address of its own, so the world can tell when every one
    // has sent its SYN.
    let n: u8 = 8;
    let mut https = Vec::new();
    let mut socks = Vec::new();
    for i in 1..=n {
        let mut c = h.connect();
        write!(
            c,
            "CONNECT 192.0.2.{i}:443 HTTP/1.1\r\nProxy-Authorization: {BASIC}\r\n\r\n"
        )
        .unwrap();
        https.push(c);
        let mut c = s.connect();
        assert_eq!(
            socks_login(&mut c, b"relay", TOKEN.as_bytes()),
            ([5, 2], [1, 0])
        );
        c.write_all(&[5, 1, 0, 1, 192, 0, 2, i, 1, 187]).unwrap();
        socks.push(c);
    }
    let (seen, _) = world
        .seen
        .1
        .wait_timeout_while(
            world.seen.0.lock().unwrap(),
            Duration::from_secs(5),
            |seen| seen.len() < 2 * n as usize,
        )
        .unwrap();
    assert_eq!(
        seen.len(),
        2 * n as usize,
        "the world saw {} connections",
        seen.len()
    );
    drop(seen);
    world.stop();
    for mut c in https {
        let head = read_head(&mut c);
        assert!(head.starts_with("HTTP/1.1 503 "), "{head:?}\n{}", h.log());
        assert!(
            head.contains("X-Proxy-Error: the world is gone\r\n"),
            "{head}"
        );
    }
    for mut c in socks {
        let mut reply = [0u8; 10];
        c.read_exact(&mut reply)
            .unwrap_or_else(|e| panic!("{e}\n{}", s.log()));
        assert_eq!(reply[..2], [5, 1], "general failure");
    }
    assert_eq!(h.wait().code(), Some(0), "{}", h.log());
    assert_eq!(s.wait().code(), Some(0), "{}", s.log());
}

/// A world that answers one `hello` with `answer`, then closes. It
/// listens on `sock` before this returns.
fn answer_hello(sock: &Path, answer: Vec<u8>) -> std::thread::JoinHandle<()> {
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    // SAFETY: plain syscalls on fds this function owns, and a sockaddr_un
    // filled within its bounds.
    let listener = unsafe {
        let fd = libc::socket(libc::AF_UNIX, libc::SOCK_SEQPACKET | libc::SOCK_CLOEXEC, 0);
        assert!(fd >= 0);
        let listener = OwnedFd::from_raw_fd(fd);
        let (addr, len) = fictionet::relay::unix::address(sock).unwrap();
        assert_eq!(libc::bind(fd, (&raw const addr).cast(), len), 0);
        assert_eq!(libc::listen(fd, 1), 0);
        listener
    };
    std::thread::spawn(move || {
        // Close-on-exec, so a child process that another test starts does not
        // keep the connection open.
        // SAFETY: the listener stays open; null address pointers request no peer address.
        let fd = unsafe {
            libc::accept4(
                listener.as_raw_fd(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                libc::SOCK_CLOEXEC,
            )
        };
        assert!(fd >= 0, "accept: {}", std::io::Error::last_os_error());
        // SAFETY: accept4 succeeded and its fresh descriptor is transferred once.
        let conn = unsafe { OwnedFd::from_raw_fd(fd) };
        fictionet::relay::unix::raise_buffers(conn.as_raw_fd());
        let mut buf = vec![0u8; fictionet::relay::MAX_MESSAGE];
        fictionet::relay::unix::recv(conn.as_raw_fd(), &mut buf, false).unwrap();
        fictionet::relay::unix::send(conn.as_raw_fd(), &answer, false).unwrap();
        // Hold the connection until attach has read the answer and closed.
        let _ = fictionet::relay::unix::recv(conn.as_raw_fd(), &mut buf, false);
    })
}

#[test]
fn an_oversized_answer_to_hello_is_an_error_not_a_refusal() {
    let dir = temp::dir();
    let sock = dir.join("w.sock");
    let token = dir.join("token");
    std::fs::write(&token, format!("{TOKEN}\n")).unwrap();
    let attach = |sock: &Path| {
        Command::new(BIN)
            .args([
                "attach",
                "http-proxy",
                "--world",
                &format!("unix:{}", sock.display()),
                "--name",
                "big",
            ])
            .args([
                "--listen",
                "127.0.0.1:0",
                "--token-file",
                token.to_str().unwrap(),
                "--ip-addr",
                "10.0.0.2",
                "--dns",
                "10.0.0.1",
            ])
            .output()
            .unwrap()
    };
    // A refuse of 65,537 bytes in all: one byte past the limit.
    let mut refuse = vec![3u8];
    refuse.resize(fictionet::relay::MAX_MESSAGE + 1, b'a');
    let world = answer_hello(&sock, refuse);
    let out = attach(&sock);
    world.join().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("longer than 65,536 bytes"), "{err}");
    // A refuse at the limit is still a refusal.
    std::fs::remove_file(&sock).unwrap();
    let mut refuse = vec![3u8];
    refuse.resize(fictionet::relay::MAX_MESSAGE, b'a');
    let world = answer_hello(&sock, refuse);
    let out = attach(&sock);
    world.join().unwrap();
    assert_eq!(
        out.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// Clients that ask for the same name at once share one lookup, and a name
/// the world does not know is not asked for again right away.
#[test]
fn lookups_of_one_name_are_shared_and_misses_remembered() {
    let world = World::start();
    let attach = Attach::start(&world, "http-proxy", "dns-share", "10.0.0.2");
    let gate = Arc::new(std::sync::Barrier::new(16));
    let clients: Vec<_> = (0..16)
        .map(|_| {
            let (gate, mut s) = (gate.clone(), attach.connect());
            std::thread::spawn(move || {
                gate.wait();
                write!(s, "GET http://plain.test/ HTTP/1.1\r\nHost: plain.test\r\nProxy-Authorization: {BASIC}\r\n\r\n").unwrap();
                String::from_utf8_lossy(&read_all(&mut s)).into_owned()
            })
        })
        .collect();
    for c in clients {
        let answer = c.join().unwrap();
        assert!(answer.starts_with("HTTP/1.1 200"), "{answer}");
        assert_eq!(body(&answer), "plain site\n");
    }
    assert_eq!(world.queries.0.lock().unwrap().get("plain.test"), Some(&1));
    for _ in 0..5 {
        let mut s = attach.connect();
        write!(s, "GET http://nope.test/ HTTP/1.1\r\nHost: nope.test\r\nProxy-Authorization: {BASIC}\r\n\r\n").unwrap();
        let answer = String::from_utf8_lossy(&read_all(&mut s)).into_owned();
        assert!(answer.starts_with("HTTP/1.1 502"), "{answer}");
        assert!(
            answer.contains("\r\nX-Proxy-Error: no such name in the world\r\n"),
            "{answer}"
        );
        assert_eq!(body(&answer), "no such name in the world\n");
    }
    assert_eq!(world.queries.0.lock().unwrap().get("nope.test"), Some(&1));
    drop(attach);
}

mod routing {
    use fictionet::stdlib::web::httpd::{self, Body, Handler, Routing, VHost, VirtualHosts};
    use fictionet::stdlib::web::{Head, Site};
    use http::{Request, Response};
    use std::net::SocketAddr;

    pub(super) fn request(uri: &str, host: &str) -> Request<Body> {
        Request::builder()
            .uri(uri)
            .header("host", host)
            .body(Body::empty())
            .unwrap()
    }

    pub(super) fn route(vhosts: &VirtualHosts, request: Request<Body>, port: u16) -> httpd::Reply {
        let conn = fictionet::stdlib::network::ConnInfo::new(
            1,
            SocketAddr::from(([203, 0, 113, 1], port)),
            "10.0.0.2:5000".parse().unwrap(),
        );
        let entropy = fictionet::SeededEntropy::new(fictionet::Seed::from_u64(0));
        let mut ex = httpd::Exchange::new(
            fictionet::time::Instant::ZERO,
            &entropy,
            &conn,
            fictionet::stdlib::web::httpd::Responses::new(&fictionet::Budget::unlimited()),
        );
        let (parts, body) = request.into_parts();
        let head = Head::new(
            parts.method.as_str(),
            &parts.uri.to_string(),
            fictionet::stdlib::protocols::http1::Version::Http11,
            parts
                .headers
                .iter()
                .map(|(n, v)| (n.as_str(), v.as_bytes())),
        );
        vhosts.call(
            fictionet::stdlib::web::Request {
                head,
                body,
                site: Site::connection(&conn),
            },
            &mut ex,
        )
    }

    #[test]
    fn virtual_hosts_report_exact_and_fallback_matches() {
        let site = VHost::new(fictionet_test_support::handler(
            |_: &mut fictionet::stdlib::web::httpd::Exchange<'_>,
             request: http::Request<bytes::Bytes>| {
                let target = request.extensions().get::<Site>().unwrap().clone();
                let mut response = Response::new(bytes::Bytes::new());
                response
                    .extensions_mut()
                    .insert(fictionet::stdlib::web::Facts::new(target));
                response
            },
        ));
        let vhosts = VirtualHosts::new();
        vhosts.insert("allowed.test", site.clone());
        vhosts.set_default(site);
        for (uri, host, name, routing) in [
            ("/", "Allowed.Test.:1234", "allowed.test", Routing::Exact),
            ("/", "unknown.test", "unknown.test", Routing::Fallback),
            ("/", "127.0.0.1", "127.0.0.1", Routing::Fallback),
            (
                "http://unknown.test/",
                "allowed.test",
                "unknown.test",
                Routing::Fallback,
            ),
            (
                "http://allowed.test/",
                "unknown.test",
                "allowed.test",
                Routing::Exact,
            ),
        ] {
            let httpd::Reply::Now(response) = route(&vhosts, request(uri, host), 80) else {
                panic!("the router answers immediately");
            };
            let target = response.facts.as_ref().unwrap().get::<Site>().unwrap();
            assert_eq!(&*target.name, name);
            assert_eq!(target.routing, routing);
            assert_eq!(target.scheme, http::uri::Scheme::HTTP);
            assert_eq!(target.port, 80);
        }
    }
}

#[cfg(feature = "web-proxy")]
mod upstream {
    use super::routing::{request, route};
    use fictionet::stdlib::web;
    use fictionet::stdlib::web::httpd::{self, Body, VHost, VirtualHosts};
    use fictionet::{Cx, Seed};
    use http::StatusCode;
    use std::net::SocketAddr;
    use tokio::io::{AsyncReadExt, AsyncWriteExt};

    /// Runs `work` as a real run on a thread of its own, under
    /// `fictionet::block_on` with the test's runtime entered, and fails the
    /// test if the run fails or panics.
    async fn run<F, Fut>(work: F)
    where
        F: FnOnce(Cx) -> Fut + Send + 'static,
        Fut: std::future::Future<Output = Result<(), fictionet::Error>> + Send + 'static,
    {
        let handle = tokio::runtime::Handle::current();
        let (sender, receiver) = tokio::sync::oneshot::channel();
        let thread = std::thread::spawn(move || {
            let _entered = handle.enter();
            let result = fictionet::block_on(fictionet::run(Seed::from_u64(0), work));
            let _ = sender.send(result);
        });
        let result = receiver.await;
        if let Err(panic) = thread.join() {
            std::panic::resume_unwind(panic);
        }
        result.unwrap().unwrap();
    }

    async fn response(fcx: &Cx, reply: httpd::Reply) -> web::Response {
        match reply {
            httpd::Reply::Now(response) => response,
            httpd::Reply::Later(work) => work(fcx.clone()).await.unwrap(),
        }
    }

    /// Reads `body` to its end.
    async fn bytes(mut body: Body) -> Result<Vec<u8>, fictionet::Error> {
        let mut bytes = Vec::new();
        while let Some(chunk) = std::future::poll_fn(|cx| body.poll_next(cx)).await {
            bytes.extend_from_slice(&chunk?);
        }
        Ok(bytes)
    }

    async fn origin() -> (SocketAddr, tokio::task::JoinHandle<String>) {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let address = listener.local_addr().unwrap();
        let server = tokio::spawn(async move {
            let (mut conn, _) = listener.accept().await.unwrap();
            let mut received = Vec::new();
            let mut buf = [0; 4096];
            while !received.ends_with(b"\r\n\r\n") {
                let n = conn.read(&mut buf).await.unwrap();
                assert_ne!(n, 0);
                received.extend_from_slice(&buf[..n]);
            }
            conn.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok")
                .await
                .unwrap();
            String::from_utf8(received).unwrap()
        });
        (address, server)
    }

    #[tokio::test]
    async fn proxy_rejects_fallback_hosts_before_upstream_io() {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let port = listener.local_addr().unwrap().port();
        run(move |fcx| async move {
            let site = VHost::new(web::proxy(
                &fcx,
                std::sync::Arc::new(
                    fictionet_host::Client::new(&fictionet::Budget::unlimited()).unwrap(),
                ),
            )?);
            let vhosts = VirtualHosts::new();
            vhosts.insert("allowed.test", site.clone());
            vhosts.set_default(site);
            for (uri, host) in [
                ("/", "127.0.0.1"),
                ("/", "169.254.169.254"),
                ("/", "unknown.test"),
                ("http://127.0.0.1/", "allowed.test"),
            ] {
                let reply = route(&vhosts, request(uri, host), port);
                let mut response = Box::pin(response(&fcx, reply));
                let response = std::future::poll_fn(|cx| {
                    let polled = response.as_mut().poll(cx);
                    assert!(
                        polled.is_ready(),
                        "fallback rejection must not wait for I/O"
                    );
                    polled
                })
                .await;
                assert_eq!(response.status, StatusCode::MISDIRECTED_REQUEST);
            }
            Ok(())
        })
        .await;
    }

    #[tokio::test]
    async fn proxy_forwards_exact_hosts_even_when_the_site_is_default() {
        let (address, server) = origin().await;
        run(move |fcx| async move {
            let site = VHost::new(web::proxy(
                &fcx,
                std::sync::Arc::new(
                    fictionet_host::Client::new(&fictionet::Budget::unlimited()).unwrap(),
                ),
            )?);
            let vhosts = VirtualHosts::new();
            vhosts.insert("127.0.0.1", site.clone());
            vhosts.set_default(site);
            let reply = route(&vhosts, request("/page?q=1", "127.0.0.1:1"), address.port());
            let response = response(&fcx, reply).await;
            assert_eq!(response.status, StatusCode::OK);
            assert_eq!(bytes(response.body).await?, b"ok");
            Ok(())
        })
        .await;
        let received = server.await.unwrap().to_ascii_lowercase();
        assert!(received.starts_with("get /page?q=1 http/1.1\r\n"));
        assert!(received.contains(&format!("host: {address}\r\n")));
    }

    #[tokio::test]
    async fn forward_accepts_fallback_hosts_at_its_fixed_origin() {
        let (address, server) = origin().await;
        run(move |fcx| async move {
            let site = VHost::new(web::forward(
                &fcx,
                format!("http://{address}").parse()?,
                std::sync::Arc::new(
                    fictionet_host::Client::new(&fictionet::Budget::unlimited()).unwrap(),
                ),
            )?);
            let vhosts = VirtualHosts::new();
            vhosts.insert("allowed.test", site.clone());
            vhosts.set_default(site);
            let reply = route(&vhosts, request("/page?q=1", "unknown.test"), 80);
            let response = response(&fcx, reply).await;
            assert_eq!(response.status, StatusCode::OK);
            assert_eq!(bytes(response.body).await?, b"ok");
            Ok(())
        })
        .await;
        let received = server.await.unwrap().to_ascii_lowercase();
        assert!(received.starts_with("get /page?q=1 http/1.1\r\n"));
        assert!(received.contains("host: unknown.test\r\n"));
    }
}

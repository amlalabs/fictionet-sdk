//! A real browser-style form submission and redirect. The bridge moves raw
//! bytes between curl's loopback socket and a client TCP stream in the Net.

use std::io::{ErrorKind, Write};
use std::net::{Ipv4Addr, TcpListener};
use std::num::NonZeroUsize;
use std::process::{Command, Stdio};
use std::time::Instant;

use fictionet_core::{Address, Cidr, Time};
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant as Tick;
use fictionet_net::{Net, OwnedNet, Secrets};
use fictionet_web::{Limits, Server, Turn, Visit};
use fictionet_web_app_reddit::{HOST, NewUser, Reddit, Start};

#[cfg(feature = "rustls")]
#[path = "https/config.rs"]
mod config;

#[path = "../../web-apps/common/tests/support/loopback.rs"]
mod loopback;

#[test]
#[ignore = "needs an unprivileged network namespace"]
fn curl_logs_in_then_reads_the_inbox() {
    loopback::run(|| login(false));
}

#[cfg(feature = "rustls")]
#[test]
#[ignore = "needs an unprivileged network namespace"]
fn curl_trusts_the_site_certificate_and_reuses_secure_cookies() {
    loopback::run(|| login(true));
}

fn network(
    device: &mut Loopback,
) -> (
    OwnedNet,
    fictionet_net::TcpStream,
    fictionet_net::TcpListener,
) {
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .build(device, Tick::ZERO)
        .unwrap();
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24).unwrap()])
        .unwrap();
    let listener = net
        .listen(80, 1, TcpBuffers::new(), TcpOptions::new())
        .unwrap();
    let peer = net
        .connect(
            (address, 80),
            LocalPort::Any,
            TcpBuffers::new(),
            TcpOptions::new(),
        )
        .unwrap();
    (net, peer, listener)
}

#[path = "support/relay.rs"]
mod relay;

fn login_and_follow(port: u16, roots: Option<String>) -> std::process::Output {
    let mut command = Command::new("curl");
    let scheme = if roots.is_some() { "https" } else { "http" };
    command
        .args([
            "--disable",
            "--noproxy",
            "*",
            "--http1.1",
            "--fail-with-body",
            "--silent",
            "--show-error",
            "--max-time",
            "10",
            "--include",
            "--location",
            "--max-redirs",
            "1",
            "--cookie",
            "",
            "--header",
        ])
        .arg(format!("Host: {HOST}"))
        .args([
            "--data",
            "user=ann&passwd=a+kite+in+May&remember=on&dest=/message/inbox",
        ])
        .arg("--resolve")
        .arg(format!("{HOST}:{port}:127.0.0.1"))
        .arg(format!("{scheme}://{HOST}:{port}/post/login"));
    if let Some(pem) = roots {
        let mut child = command
            .args(["--cacert", "/dev/stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(pem.as_bytes())
            .unwrap();
        child.wait_with_output().unwrap()
    } else {
        command.output().unwrap()
    }
}

enum Service {
    Plain(Box<Server<Reddit>>),
    #[cfg(feature = "rustls")]
    Secure(Box<Server<Reddit, fictionet_web::Https>>),
}

fn service(listener: fictionet_net::TcpListener, secure: bool) -> (Service, Option<String>) {
    #[cfg(feature = "rustls")]
    if secure {
        let (settings, _, pem) = config::configs(HOST);
        return (
            Service::Secure(Box::new(Server::https(
                listener,
                settings,
                Limits::default(),
            ))),
            Some(pem),
        );
    }
    assert!(!secure);
    (
        Service::Plain(Box::new(Server::http1(listener, Limits::default()))),
        None,
    )
}

fn login(secure: bool) {
    let mut reddit = Reddit::new(Start {
        users: vec![NewUser {
            name: "ann".into(),
            password: Some("a kite in May".into()),
            ..NewUser::default()
        }],
        ..Start::default()
    })
    .unwrap();
    let mut device = Loopback::new(Medium::Ip);
    let (mut net, peer, handle) = network(&mut device);
    let (mut server, roots) = service(handle, secure);
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let port = listener.local_addr().unwrap().port();
    let curl = std::thread::spawn(move || login_and_follow(port, roots));
    let mut host = None;
    let clock = Instant::now();
    let mut calls = 0u8;
    while !curl.is_finished() {
        if host.is_none() {
            match listener.accept() {
                Ok((socket, _)) => {
                    socket.set_nonblocking(true).unwrap();
                    host = Some(socket);
                }
                Err(e) if e.kind() == ErrorKind::WouldBlock => continue,
                Err(e) => panic!("{e}"),
            }
        }
        let now = Time(clock.elapsed().as_micros() as u64);
        net.poll(Tick::from_micros(now.0 as i64), &mut device);
        if !relay::relay(host.as_mut().unwrap(), &mut net, &peer).unwrap() {
            assert_eq!(calls, 2, "the connection ended before both requests");
            host = None;
            break;
        }
        let budget = NonZeroUsize::new(32).unwrap();
        let turn = match &mut server {
            Service::Plain(s) => s.drive(now, &mut net, &reddit, budget),
            #[cfg(feature = "rustls")]
            Service::Secure(s) => s.drive(now, &mut net, &reddit, budget),
        }
        .unwrap();
        if let Turn::Request(ready) = turn {
            assert_eq!(
                ready.origin().scheme == fictionet_web::Scheme::Https,
                secure
            );
            assert_eq!(ready.origin().host, HOST);
            calls += 1;
            ready.answer(
                &mut reddit,
                Visit {
                    user: None,
                    unix_seconds: 1_798_000_000,
                    random: [calls; 32],
                },
            );
        }
    }
    if host.is_some() {
        net.close(peer).unwrap();
    }
    match server {
        Service::Plain(s) => s.abort(&mut net),
        #[cfg(feature = "rustls")]
        Service::Secure(s) => s.abort(&mut net),
    }
    check_login(curl.join().unwrap(), calls, secure);
}

fn check_login(reply: std::process::Output, calls: u8, secure: bool) {
    assert!(
        reply.status.success(),
        "{}",
        String::from_utf8_lossy(&reply.stderr)
    );
    let page = String::from_utf8(reply.stdout).unwrap();
    assert_eq!(calls, 2);
    assert!(page.starts_with("HTTP/1.1 303 "));
    assert!(page.contains("Location: /message/inbox\r\n"));
    assert!(page.contains("Set-Cookie: reddit_session="));
    assert!(page.contains("Set-Cookie: reddit_username=ann;"));
    assert!(page.contains("HTTP/1.1 200 "));
    assert!(page.contains("Log Out"));
    for line in page
        .lines()
        .filter(|line| line.starts_with("Set-Cookie: reddit_"))
    {
        assert_eq!(line.contains("; Secure;"), secure);
    }
}

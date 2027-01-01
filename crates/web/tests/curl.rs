//! A real browser-style form submission and redirect. The bridge moves raw
//! bytes between curl's loopback socket and a client TCP stream in the Net.
#![cfg(target_os = "linux")]

use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::num::NonZeroUsize;
use std::process::Command;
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

#[test]
fn curl_logs_in_then_reads_the_inbox() {
    // Start this test binary again in its own user and network namespaces.
    // If either setup step fails there must be no listener and no curl.
    let namespace = std::fs::read_link("/proc/self/ns/net").unwrap();
    let Some(parent) = std::env::var_os("FICTIONET_CURL_PARENT_NET") else {
        let status = Command::new("unshare")
            .args(["-Urn", "--"])
            .arg(std::env::current_exe().unwrap())
            .arg("--nocapture")
            .env("FICTIONET_CURL_PARENT_NET", namespace)
            .status()
            .unwrap();
        assert!(status.success(), "isolated curl test failed: {status}");
        return;
    };
    assert_ne!(namespace.as_os_str(), parent);
    let devices = std::fs::read_to_string("/proc/net/dev").unwrap();
    let names: Vec<_> = devices
        .lines()
        .filter_map(|s| s.split_once(':'))
        .map(|(name, _)| name.trim())
        .collect();
    assert_eq!(names, ["lo"]);
    assert!(
        Command::new("ip")
            .args(["link", "set", "lo", "up"])
            .status()
            .unwrap()
            .success()
    );
    login();
}

fn network(device: &mut Loopback) -> (OwnedNet, fictionet_net::TcpStream, Server<Reddit>) {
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
    let server = Server::http1(listener, Limits::default());
    let peer = net
        .connect(
            (address, 80),
            LocalPort::Any,
            TcpBuffers::new(),
            TcpOptions::new(),
        )
        .unwrap();
    (net, peer, server)
}

fn bridge(host: &mut TcpStream, net: &mut OwnedNet, peer: &fictionet_net::TcpStream) {
    let mut tcp = net.tcp_mut(peer);
    let status = tcp.status().unwrap();
    if status.can_send {
        match host.read(tcp.reserve().unwrap()) {
            Ok(0) => tcp.shutdown().unwrap(),
            Ok(n) => tcp.commit(n).unwrap(),
            Err(e) => assert_eq!(e.kind(), ErrorKind::WouldBlock),
        }
    }
    if status.can_recv {
        match host.write(tcp.peek(usize::MAX).unwrap()) {
            Ok(n) => tcp.consume(n).unwrap(),
            Err(e) => assert_eq!(e.kind(), ErrorKind::WouldBlock),
        }
    }
}

fn login_and_follow(url: &str) -> std::process::Output {
    Command::new("curl")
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
        .arg(url)
        .output()
        .unwrap()
}

fn login() {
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
    let (mut net, peer, mut server) = network(&mut device);
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}/post/login", listener.local_addr().unwrap());
    let curl = std::thread::spawn(move || login_and_follow(&url));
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
        bridge(host.as_mut().unwrap(), &mut net, &peer);
        if let Turn::Request(ready) = server
            .drive(now, &mut net, &reddit, NonZeroUsize::new(32).unwrap())
            .unwrap()
        {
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
    net.close(peer).unwrap();
    server.abort(&mut net);
    let reply = curl.join().unwrap();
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
}

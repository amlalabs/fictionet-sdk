//! The port-zero probes, the initiated traffic and a run again from its
//! logged seed, through `start_raw`: the
//! honeypot behind whole Ethernet frames, as a NIC hands them over. Two
//! in-memory attachments stand for two cards on one link, joined by a task
//! that copies frames between their wires.

use std::net::{Ipv4Addr, SocketAddr};
use std::time::Duration;

use fictionet::stdlib::network::ConnectionExt;
use fictionet::stdlib::network::ethernet::frame::{self, Frame, Mac};
use fictionet::stdlib::network::ethernet::host::{Config, Host, Ipv4Config, Received};
use fictionet::stdlib::protocols::arp;
use fictionet::{Cx, End, Packet, Seed};
use fictionet_host::raw::{EthernetFrame, RawAttachment, RawWire};
use fictionet_test_support::sandbox::machine;
use fictionet_test_support::world::{seeded_world, world};
use honeypot_world::options::Options;
use honeypot_world::record::{Lifecycle, Record};
use honeypot_world::{Clock, start_raw};

#[path = "common/capture.rs"]
mod capture;
#[path = "common/initiated.rs"]
mod initiated;
#[path = "common/port_zero.rs"]
mod port_zero;

use capture::{Evidence, Written, config, packet_at, packets};
use port_zero::Probe;

const CLIENT_MAC: Mac = [0x02, 0, 0, 0, 0, 2];
const SERVER_MAC: Mac = [0x02, 0, 0, 0, 0, 1];

/// Copies every frame each wire's world sends onto the other wire.
async fn link(fcx: Cx, mut a: RawWire, mut b: RawWire) -> fictionet::Result {
    loop {
        let (frame, from_a) = tokio::select! {
            frame = a.recv(&fcx) => (frame?, true),
            frame = b.recv(&fcx) => (frame?, false),
        };
        let Some(frame) = frame else {
            return Ok(());
        };
        let to = if from_a { &b } else { &a };
        to.send(&fcx, frame).await?;
    }
}

/// The prober's network card: an Ethernet host at `address` that resolves
/// `gateway` first, then carries the packets of `end` in frames.
async fn card(
    fcx: Cx,
    mut raw: RawAttachment,
    mut end: End,
    address: Ipv4Addr,
    gateway: Ipv4Addr,
) -> fictionet::Result {
    let mut host = Host::new(
        Config {
            mac: raw.mac_address(),
            mtu: 1500,
            ipv4: Some(Ipv4Config {
                addresses: vec![address],
                gateway,
            }),
            ipv6: None,
        },
        fcx.now(),
    )?;
    while host.ipv4_gateway().is_none() {
        while let Some(frame) = host.transmit(fcx.now()) {
            raw.send(&fcx, EthernetFrame(frame)).await?;
        }
        let frame = raw.recv(&fcx).await?;
        host.receive(fcx.now(), &frame.0);
    }
    loop {
        tokio::select! {
            packet = fcx.recv(&mut end) => {
                let frame = host.send(fcx.now(), &packet?).expect("the gateway is resolved");
                raw.send(&fcx, EthernetFrame(frame)).await?;
            }
            frame = raw.recv(&fcx) => {
                if let Received::World(packet) = host.receive(fcx.now(), &frame?.0) {
                    end.send(Packet::new(packet.to_vec()));
                }
            }
        }
        while let Some(frame) = host.transmit(fcx.now()) {
            raw.send(&fcx, EthernetFrame(frame)).await?;
        }
    }
}

/// Checks the server's frames: each `ethernet_capture` line points at its
/// frame in the Ethernet capture, the ARP exchanges went both ways, each
/// probe arrived in an inbound IPv4 frame, in order, and no frame was lost
/// or dropped.
fn check_frames(written: &Written, probes: &[Vec<u8>]) {
    let capture = written.ethernet();
    let mut arp = Vec::new();
    let mut inbound_ipv4 = Vec::new();
    let lines: Vec<_> = written
        .events()
        .into_iter()
        .filter(|event| event["event"] == "ethernet_capture")
        .collect();
    assert_eq!(lines.len(), packets(&capture).len(), "a line per frame");
    for line in &lines {
        assert_eq!(line["lost"], 0);
        assert_eq!(line["rx_queue_dropped"], 0);
        assert_eq!(line["tx_queue_dropped"], 0);
        assert_eq!(line["capture"]["available"], true);
        let bytes = packet_at(
            &capture,
            line["capture"]["offset"].as_u64().unwrap() as usize,
        );
        assert_eq!(line["length"], bytes.len());
        let frame = Frame::parse(&bytes).expect("an Ethernet frame");
        let inbound = line["direction"] == "in";
        assert_eq!(line["capture"]["direction"], line["direction"]);
        match frame.ethertype {
            frame::ARP => {
                let packet = arp::Packet::receive(frame.payload).expect("an ARP packet");
                arp.push((inbound, packet.operation, packet.target_ip));
            }
            frame::IPV4 if inbound => inbound_ipv4.push(frame.payload.to_vec()),
            _ => {}
        }
    }
    for exchange in [
        (true, arp::Operation::Request, port_zero::PEER),
        (false, arp::Operation::Reply, port_zero::CLIENT),
        (false, arp::Operation::Request, port_zero::CLIENT),
        (true, arp::Operation::Reply, port_zero::PEER),
    ] {
        assert!(arp.contains(&exchange), "{exchange:?} in {arp:?}");
    }
    let mut payloads = inbound_ipv4.iter();
    for probe in probes {
        assert!(
            payloads.any(|payload| payload.starts_with(probe)),
            "each probe arrives in a frame, in order"
        );
    }
}

#[test]
fn port_zero_probes_through_ethernet() {
    world(Duration::from_secs(30), |fcx| async move {
        let (client_raw, client_wire) = RawAttachment::in_memory(CLIENT_MAC);
        let (server_raw, server_wire) = RawAttachment::in_memory(SERVER_MAC);
        let queues = [server_raw.receive_stats(), server_raw.transmit_stats()];
        fcx.spawn(move |fcx| link(fcx, client_wire, server_wire));
        let evidence = Evidence::new();
        let server = start_raw(
            &fcx,
            &config(port_zero::PEER, port_zero::CLIENT),
            Clock::starting_now(),
            evidence.sink(),
            server_raw,
        )?;
        let (end, relay) = fictionet::pair();
        fcx.spawn(move |fcx| card(fcx, client_raw, relay, port_zero::CLIENT, port_zero::PEER));
        let mut probe = Probe::new(&server, end).await?;
        probe.run(&fcx).await?;
        let written = evidence.finish();
        probe.check(&written);
        check_frames(&written, &probe.sent);
        assert!(queues.iter().all(|queue| queue.queue_dropped() == 0));
        Ok(())
    });
}

#[test]
fn initiated_traffic_through_ethernet() {
    world(Duration::from_secs(30), |fcx| async move {
        let (client_raw, client_wire) = RawAttachment::in_memory(CLIENT_MAC);
        let (server_raw, server_wire) = RawAttachment::in_memory(SERVER_MAC);
        fcx.spawn(move |fcx| link(fcx, client_wire, server_wire));
        let (client_evidence, remote_evidence) = (Evidence::new(), Evidence::new());
        let client = start_raw(
            &fcx,
            &config(initiated::CLIENT, initiated::PEER),
            Clock::starting_now(),
            client_evidence.sink(),
            client_raw,
        )?;
        let remote = start_raw(
            &fcx,
            &config(initiated::PEER, initiated::CLIENT),
            Clock::starting_now(),
            remote_evidence.sink(),
            server_raw,
        )?;
        initiated::exchanges(&fcx, &client, &remote).await?;
        initiated::check(&client_evidence.finish());
        remote_evidence.finish();
        Ok(())
    });
}

#[test]
fn company_addresses_share_gateway_and_reply_from_destination() {
    use fictionet::stdlib::network::ip;
    use honeypot_world::{Port, Service};

    world(Duration::from_secs(30), |fcx| async move {
        let mut config = config(port_zero::PEER, port_zero::CLIENT);
        let mut addresses = vec![config.address];
        for (port, name) in [(8081, "mcp"), (8082, "a2a"), (8083, "mcp")] {
            let service = Service::named(name).unwrap();
            addresses.push(service.trap().unwrap().host().address);
            config.ports.push(Port {
                number: port,
                service,
            });
        }
        let (raw, mut wire) = RawAttachment::in_memory(SERVER_MAC);
        let evidence = Evidence::new();
        let _server = start_raw(&fcx, &config, Clock::starting_now(), evidence.sink(), raw)?;
        let bytes = wire.recv(&fcx).await?.unwrap();
        let first = Frame::parse(&bytes.0).unwrap();
        let request = arp::Packet::receive(first.payload).unwrap();
        assert_eq!(request.operation, arp::Operation::Request);
        assert_eq!(
            (request.sender_ip, request.target_ip),
            (config.address, config.gateway)
        );
        wire.send(
            &fcx,
            EthernetFrame(frame::frame(
                SERVER_MAC,
                CLIENT_MAC,
                frame::ARP,
                &request.reply(CLIENT_MAC).encode(),
            )),
        )
        .await?;
        let mut gateway_requests = 1;
        for address in addresses {
            let request = arp::Packet {
                operation: arp::Operation::Request,
                sender_mac: CLIENT_MAC,
                sender_ip: config.gateway,
                target_mac: [0; 6],
                target_ip: address,
            };
            wire.send(
                &fcx,
                EthernetFrame(frame::frame(
                    frame::BROADCAST,
                    CLIENT_MAC,
                    frame::ARP,
                    &request.encode(),
                )),
            )
            .await?;
            loop {
                let bytes = wire.recv(&fcx).await?.unwrap();
                let frame = Frame::parse(&bytes.0).unwrap();
                assert_eq!(frame.src, SERVER_MAC);
                let arp = arp::Packet::receive(frame.payload).unwrap();
                if arp.operation == arp::Operation::Request {
                    assert_eq!(arp.target_ip, config.gateway);
                    gateway_requests += 1;
                    let answer = arp.reply(CLIENT_MAC);
                    wire.send(
                        &fcx,
                        EthernetFrame(frame::frame(
                            SERVER_MAC,
                            CLIENT_MAC,
                            frame::ARP,
                            &answer.encode(),
                        )),
                    )
                    .await?;
                } else {
                    assert_eq!((arp.sender_ip, arp.target_ip), (address, config.gateway));
                    break;
                }
            }
            let mut echo = vec![8, 0, 0, 0, 0, 1, 0, 1];
            let checksum = ip::checksum(&echo);
            echo[2..4].copy_from_slice(&checksum.to_be_bytes());
            let packet = ip::packet(config.gateway.into(), address.into(), 1, &echo);
            wire.send(
                &fcx,
                EthernetFrame(frame::frame(SERVER_MAC, CLIENT_MAC, frame::IPV4, &packet)),
            )
            .await?;
            let bytes = wire.recv(&fcx).await?.unwrap();
            let frame = Frame::parse(&bytes.0).unwrap();
            assert_eq!((frame.src, frame.dst), (SERVER_MAC, CLIENT_MAC));
            let header = ip::Header::parse_whole(frame.payload).unwrap();
            assert_eq!(
                (header.src, header.dst),
                (address.into(), config.gateway.into())
            );
            assert_eq!(header.protocol, ip::protocol::ICMP);
            let reply = header.payload(frame.payload);
            assert_eq!(ip::checksum(reply), 0);
        }
        assert_eq!(gateway_requests, 1);
        evidence.finish();
        Ok(())
    });
}

/// The server's address and its gateway, the prober, for the seeded runs.
const SEEDED_SERVER: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 10);
const SEEDED_PROBER: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 1);

/// Runs the honeypot from `seed` as the executable runs it, with an
/// in-memory card in place of AF_XDP: the configuration record naming the
/// seed goes into the log first, then the world serves. A prober on the
/// link opens two SSH connections, sends its version line on each and
/// keeps what the server sends up to the end of its first KEXINIT, whose
/// cookie and padding the world draws from its seed. Returns those bytes
/// and the log.
fn seeded_visit(seed: Seed) -> (Vec<Vec<u8>>, Written) {
    let options = Options::parse(
        [
            "--interface",
            "ens6",
            "--address",
            "198.51.100.10",
            "--gateway",
            "198.51.100.1",
        ]
        .map(String::from),
    )
    .unwrap();
    let evidence = Evidence::new();
    evidence.lifecycle(Lifecycle::Configuration(Box::new(
        options.configuration(seed),
    )));
    let sink = evidence.sink();
    let config = options.args.config.clone();
    let received = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let kept = received.clone();
    seeded_world(seed, Duration::from_secs(30), move |fcx| async move {
        let (client_raw, client_wire) = RawAttachment::in_memory(CLIENT_MAC);
        let (server_raw, server_wire) = RawAttachment::in_memory(SERVER_MAC);
        fcx.spawn(move |fcx| link(fcx, client_wire, server_wire));
        let _server = start_raw(
            &fcx,
            &config,
            Clock::at_unix_secs(1_794_000_000),
            sink,
            server_raw,
        )?;
        let (end, relay) = fictionet::pair();
        fcx.spawn(move |fcx| card(fcx, client_raw, relay, SEEDED_PROBER, SEEDED_SERVER));
        let prober = machine(&fcx, end, SEEDED_PROBER);
        for _ in 0..2 {
            let mut conn = fcx.run(prober
                .tcp
                .connect(&fcx, SocketAddr::new(SEEDED_SERVER.into(), 22)))
                .await?;
            fcx.until_cancelled(conn.write_all(b"SSH-2.0-OpenSSH_9.6\r\n"))
                .await?;
            let mut bytes = Vec::new();
            let mut buf = [0; 4096];
            loop {
                let n = fcx.until_cancelled(conn.read(&mut buf)).await?;
                assert!(n > 0, "the server closed before its KEXINIT");
                bytes.extend_from_slice(&buf[..n]);
                let Some(line) = bytes.windows(2).position(|w| w == b"\r\n") else {
                    continue;
                };
                let packet = &bytes[line + 2..];
                if packet.len() >= 4 {
                    let length = u32::from_be_bytes(packet[..4].try_into().unwrap()) as usize;
                    if packet.len() >= 4 + length {
                        bytes.truncate(line + 2 + 4 + length);
                        break;
                    }
                }
            }
            kept.lock().unwrap().push(bytes);
        }
        Ok(())
    });
    let received = received.lock().unwrap().clone();
    (received, evidence.finish())
}

/// The seed a log's configuration record names.
fn logged_seed(written: &Written) -> Seed {
    let mut seeds = written
        .lines()
        .into_iter()
        .filter_map(|line| match line.event.record {
            Record::Lifecycle(Lifecycle::Configuration(configuration)) => configuration.world_seed,
            _ => None,
        });
    let seed = seeds.next().expect("the configuration names the seed");
    assert!(seeds.next().is_none(), "one configuration record");
    seed
}

/// A run's seed reads back from its log, and the world run again from it
/// draws what it drew before: the same KEXINIT cookies and padding on each
/// connection. A run from another seed draws differently.
#[test]
fn the_logged_seed_runs_the_world_again() {
    let (first, written) = seeded_visit(Seed::random());
    let seed = logged_seed(&written);
    let (again, rewritten) = seeded_visit(seed);
    assert_eq!(logged_seed(&rewritten), seed);
    assert_eq!(first.len(), 2);
    assert_ne!(first[0], first[1], "each connection draws its own");
    assert_eq!(again, first);
    let other = Seed(seed.0.map(|byte| byte ^ 0xff));
    let (elsewhere, _) = seeded_visit(other);
    assert_eq!(elsewhere.len(), 2);
    for (theirs, ours) in elsewhere.iter().zip(&first) {
        assert_ne!(theirs, ours);
    }
}

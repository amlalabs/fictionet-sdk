use super::*;
use fictionet::Packet;
use fictionet::stdlib::network::DatagramSocketExt;
use fictionet::stdlib::network::ip::{self, protocol};
use fictionet::{block_on, pair, run};

#[test]
fn stopping_releases_native_applications_before_their_first_poll() {
    use fictionet::RunBoxed;
    use fictionet::stdlib::layer::{Datagrams, Env, EventOf, Layer, Top};
    use std::convert::Infallible;
    use std::sync::atomic::{AtomicBool, Ordering};
    #[derive(fictionet_buf::Audit)]
    struct Application(#[audit(skip)] Arc<Mutex<Shared>>, Arc<AtomicBool>);
    impl Drop for Application {
        fn drop(&mut self) {
            assert!(self.0.try_lock().is_some());
            self.1.store(true, Ordering::SeqCst);
        }
    }
    impl Layer for Application {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: EventOf<Self::Lower>,
        ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(
            &mut self,
            _: &mut Env<'_, Self::Report>,
        ) -> Option<layer::CommandOf<Self::Lower>> {
            None
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(1),
        |cx| async move {
            let (_raw, side) = pair();
            let (endpoint, driver) = prepare_endpoint(&cx, side, "10.0.0.1".parse()?);
            let released = Arc::new(AtomicBool::new(false));
            let socket = endpoint.bind(53)?;
            let application = Application(socket.shared.clone(), released.clone());
            let _attached = socket.attach(RunBoxed::new(application), Budget::unlimited());
            assert!(!released.load(Ordering::SeqCst));
            drop(driver);
            assert!(released.load(Ordering::SeqCst));
            cx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn shutdown_wakes_readers_in_port_order() {
    struct WakeLog(u16, Arc<Mutex<Vec<u16>>>);
    impl std::task::Wake for WakeLog {
        fn wake(self: Arc<Self>) {
            self.1.lock().push(self.0);
        }
    }
    let log = Arc::new(Mutex::new(Vec::new()));
    let inside = log.clone();
    let sockets = Arc::new(Mutex::new(Vec::new()));
    let keep = sockets.clone();
    block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (_raw, side) = pair();
        let ep = endpoint(&fcx, side, "10.0.0.1".parse().unwrap());
        for port in [9000, 53, 443, 22, 8080] {
            let socket = ep.bind(port)?;
            socket.shared.lock().reader =
                Some(Waker::from(Arc::new(WakeLog(port, inside.clone()))));
            keep.lock().push(socket);
        }
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
    assert_eq!(*log.lock(), [22, 53, 443, 8080, 9000]);
}

/// A UDP datagram from 10.0.0.2 to port 53 of 10.0.0.1, with a good
/// checksum.
fn datagram(data: &[u8]) -> Packet {
    let (src, dst): (IpAddr, IpAddr) = ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
    let mut u = [
        &[0, 9, 0, 53][..],
        &((8 + data.len()) as u16).to_be_bytes(),
        &[0, 0],
        data,
    ]
    .concat();
    let sum = ip::transport_checksum(src, dst, protocol::UDP, &u);
    u[6..8].copy_from_slice(&sum.to_be_bytes());
    ip::packet(src, dst, protocol::UDP, &u)
}

#[test]
fn closed_port_observations_follow_validation_and_release_the_lock() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(1),
        |fcx| async move {
            let (mut raw, side) = pair();
            let endpoint = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let observed_machine = endpoint.machine.downgrade();
            let observed = Arc::new(std::sync::atomic::AtomicUsize::new(0));
            let count = observed.clone();
            endpoint.on_refused(Arc::new(move |_, _| {
                assert!(
                    !observed_machine
                        .upgrade()
                        .unwrap()
                        .is_reserved(Protocol::Udp, 53)
                );
                count.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }));
            let valid = datagram(b"query");
            let mut invalid = valid.clone();
            *invalid
                .make_mut(&fictionet::Budget::unlimited())
                .unwrap()
                .last_mut()
                .unwrap() ^= 1;
            raw.send(invalid);
            raw.send(valid);
            fcx.recv(&mut raw).await?;
            assert_eq!(observed.load(std::sync::atomic::Ordering::Relaxed), 1);
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

/// A socket's queue is bounded by bytes, not by datagrams: before, it
/// held 1,024 of any size, 64 MiB of the largest.
#[test]
fn a_socket_holds_at_most_its_queue_in_bytes() {
    let result = block_on(run(fictionet::Seed::random(), |fcx| async move {
        let (mut raw, side) = pair();
        let mut socket = endpoint(&fcx, side, "10.0.0.1".parse().unwrap()).bind(53)?;
        let big = vec![7; 60_000];
        for _ in 0..40 {
            raw.send(datagram(&big));
        }
        fcx.sleep(fictionet::time::ms(10)).await?;
        let fits = QUEUE / (big.len() + DATAGRAM_COST);
        for _ in 0..fits {
            assert_eq!(fcx.until_cancelled(socket.recv()).await?.0.len(), big.len());
        }
        // The rest were dropped, and the room is there again.
        raw.send(datagram(b"after"));
        assert_eq!(fcx.until_cancelled(socket.recv()).await?.0, b"after");
        Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
    }));
    assert_eq!(result.unwrap_err().to_string(), "done");
}

fn addressed(from: SocketAddr, to: SocketAddr, bytes: &[u8]) -> Packet {
    let mut udp = vec![0; super::super::encoded_len(from.ip(), to.ip(), bytes.len()).unwrap()];
    super::super::encode(from, to, bytes, &mut udp).unwrap();
    ip::packet(from.ip(), to.ip(), protocol::UDP, &udp)
}

#[test]
fn a_bound_socket_gets_each_datagram_whole_with_its_peer() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(53)?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            for payload in [&b""[..], b"query", &[0; 1400]] {
                raw.send(addressed(peer, socket.local_addr(), payload));
                assert_eq!(
                    fcx.until_cancelled(socket.recv()).await?,
                    (payload.to_vec(), peer)
                );
            }
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn malformed_and_foreign_host_packets_reach_no_socket() {
    use fictionet::stdlib::layer::{Chunk, Datagram};
    use fictionet::stdlib::network::packet::{Ingress, NetworkInput, Scope, Scopes};
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(53)?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let mut bad = addressed(peer, socket.local_addr(), b"observed").to_vec();
            bad[10] ^= 1;
            raw.send(Packet::new(bad));
            let input = NetworkInput::new(Scope::ROOT);
            let tunnel = Scopes::default().tunnel();
            for (scope, payload) in [(tunnel, &b"tunnel"[..]), (Scope::ROOT, b"mine")] {
                let labelled = Datagram::new(
                    Chunk::unpaid(addressed(peer, socket.local_addr(), payload).to_vec()),
                    Ingress {
                        scope,
                        ..Ingress::default()
                    },
                );
                if let Ok(packet) = input.accept(labelled) {
                    raw.send(packet);
                }
            }
            assert_eq!(
                fcx.until_cancelled(socket.recv()).await?,
                (b"mine".to_vec(), peer)
            );
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn a_closed_port_is_answered_and_reported_and_port_zero_can_be_silent() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let addr: IpAddr = "10.0.0.1".parse()?;
            let ep = endpoint(&fcx, side, addr);
            let observed = Arc::new(Mutex::new(Vec::new()));
            let report = observed.clone();
            ep.on_refused(Arc::new(move |peer, local| {
                report.lock().push((peer, local))
            }));
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            for port in [9, 0] {
                let local = SocketAddr::new(addr, port);
                let sent = addressed(peer, local, b"hello");
                raw.send(sent.clone());
                let answer = fcx.recv(&mut raw).await?;
                let header = ip::Header::parse_whole(&answer).unwrap();
                assert_eq!(
                    (header.src, header.dst, header.protocol),
                    (addr, peer.ip(), protocol::ICMP)
                );
                let icmp = &answer[header.payload];
                assert_eq!(&icmp[..2], &[3, 3]);
                assert_eq!(&icmp[8..], &sent[..]);
                assert_eq!(observed.lock().pop(), Some((peer, local)));
            }
            ep.settings(super::super::Settings {
                port_zero: super::super::PortZero::Silent,
            });
            raw.send(addressed(peer, SocketAddr::new(addr, 0), b"silent"));
            let sent = addressed(peer, SocketAddr::new(addr, 9), b"answered");
            raw.send(sent.clone());
            let answer = fcx.recv(&mut raw).await?;
            let header = ip::Header::parse_whole(&answer).unwrap();
            assert_eq!(&answer[header.payload.start + 8..], &sent[..]);
            assert_eq!(
                *observed.lock(),
                [
                    (peer, SocketAddr::new(addr, 0)),
                    (peer, SocketAddr::new(addr, 9))
                ]
            );
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn bad_checksums_bad_lengths_and_other_addresses_are_dropped() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            for (host, peer, other) in [
                ("10.0.0.1", "10.0.0.2:1234", "10.0.0.3:53"),
                ("fd00::1", "[fd00::2]:1234", "[fd00::3]:53"),
            ] {
                let (mut raw, side) = pair();
                let ep = endpoint(&fcx, side, host.parse()?);
                let mut socket = ep.bind(53)?;
                let peer: SocketAddr = peer.parse()?;
                let valid = addressed(peer, socket.local_addr(), b"query");
                let offset = ip::Header::parse_whole(&valid).unwrap().payload.start;
                let mut bad_sum = valid.to_vec();
                *bad_sum.last_mut().unwrap() ^= 1;
                let mut short = valid.to_vec();
                short[offset + 4..offset + 6].copy_from_slice(&7u16.to_be_bytes());
                let mut long = valid.to_vec();
                long[offset + 4..offset + 6].copy_from_slice(&100u16.to_be_bytes());
                for bytes in [bad_sum, short, long] {
                    raw.send(Packet::new(bytes));
                }
                raw.send(addressed(peer, other.parse()?, b"elsewhere"));
                if peer.is_ipv6() {
                    let mut zero = valid.to_vec();
                    zero[offset + 6..offset + 8].fill(0);
                    raw.send(Packet::new(zero));
                }
                raw.send(addressed(peer, socket.local_addr(), b"marker"));
                assert_eq!(
                    fcx.until_cancelled(socket.recv()).await?,
                    (b"marker".to_vec(), peer)
                );
            }
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn a_joined_group_reaches_its_port_and_goes_unanswered_elsewhere() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(5353)?;
            let peer: SocketAddr = "10.0.0.2:5353".parse()?;
            let group: IpAddr = "239.1.2.3".parse()?;
            raw.send(addressed(peer, SocketAddr::new(group, 5353), b"before"));
            raw.send(addressed(peer, socket.local_addr(), b"marker"));
            assert_eq!(
                fcx.until_cancelled(socket.recv()).await?,
                (b"marker".to_vec(), peer)
            );
            ep.join(group)?;
            assert!(ep.join("10.0.0.9".parse()?).is_err());
            assert!(ep.join("ff02::fb".parse()?).is_err());
            raw.send(addressed(peer, SocketAddr::new(group, 5353), b"member"));
            assert_eq!(
                fcx.until_cancelled(socket.recv()).await?,
                (b"member".to_vec(), peer)
            );
            raw.send(addressed(peer, SocketAddr::new(group, 9), b"nobody bound"));
            let local = SocketAddr::new(socket.local_addr().ip(), 9);
            let marker = addressed(peer, local, b"unicast");
            raw.send(marker.clone());
            let answer = fcx.recv(&mut raw).await?;
            let header = ip::Header::parse_whole(&answer).unwrap();
            assert_eq!(&answer[header.payload.start + 8..], &marker[..]);
            ep.leave(group);
            raw.send(addressed(peer, SocketAddr::new(group, 5353), b"after"));
            raw.send(addressed(peer, socket.local_addr(), b"last"));
            assert_eq!(
                fcx.until_cancelled(socket.recv()).await?,
                (b"last".to_vec(), peer)
            );
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn binding_zero_takes_free_ephemeral_ports_and_a_taken_port_fails() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (_raw, side) = pair();
            let (ep, _prepared) = prepare_endpoint(&fcx, side, "10.0.0.1".parse()?);
            let first = ep.bind(0)?;
            let second = ep.bind(0)?;
            for socket in [&first, &second] {
                assert!(socket.local_addr().port() >= 49152);
                assert!(ep.is_bound(socket.local_addr().port()));
            }
            assert_ne!(first.local_addr(), second.local_addr());
            assert!(!ep.is_bound(0));
            let socket = ep.bind(53)?;
            assert!(ep.bind(53).is_err());
            drop(socket);
            assert!(!ep.is_bound(53));
            let again = ep.bind(53)?;
            assert_eq!(again.local_addr().port(), 53);
            drop(again);
            assert!(!ep.is_bound(53));
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn a_socket_sends_each_datagram_whole_in_one_packet_from_its_port() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(5353)?;
            let peer: SocketAddr = "10.0.0.2:40000".parse()?;
            let mut ids = Vec::new();
            for payload in [&b""[..], b"answer"] {
                socket.send_to(payload, peer);
                let packet = fcx.recv(&mut raw).await?;
                let header = ip::Header::parse_whole(&packet).unwrap();
                assert_eq!(
                    (header.src, header.dst, header.protocol),
                    (socket.local_addr().ip(), peer.ip(), protocol::UDP)
                );
                assert!(header.fragment.is_none());
                let udp = super::super::Datagram::parse(&packet[header.payload]).unwrap();
                assert!(udp.checksum_ok(header.src, header.dst));
                assert_eq!((udp.source_port(), udp.destination_port()), (5353, 40000));
                assert_eq!(udp.payload(), payload);
                ids.push(u16::from_be_bytes([packet[4], packet[5]]));
            }
            assert_eq!(ids[1], ids[0].wrapping_add(1));
            socket.send_to(&[0; 70_000], peer);
            socket.send_to(b"v6", "[fd00::2]:40000".parse()?);
            socket.send_to(b"last", peer);
            let packet = fcx.recv(&mut raw).await?;
            let header = ip::Header::parse_whole(&packet).unwrap();
            assert_eq!(
                super::super::Datagram::parse(&packet[header.payload])
                    .unwrap()
                    .payload(),
                b"last"
            );
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn each_socket_ends_after_the_datagrams_it_holds() {
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(53)?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            for payload in [b"one", b"two"] {
                raw.send(addressed(peer, socket.local_addr(), payload));
            }
            drop(raw);
            for payload in [b"one", b"two"] {
                assert_eq!(
                    fcx.until_cancelled(socket.recv()).await?,
                    (payload.to_vec(), peer)
                );
            }
            assert_eq!(
                fcx.until_cancelled(socket.recv()).await,
                Err(RecvError::Closed)
            );
            let mut later = ep.bind(54)?;
            assert_eq!(
                fcx.until_cancelled(later.recv()).await,
                Err(RecvError::Closed)
            );
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn a_socket_drops_sends_beyond_its_window_until_completion() {
    use fictionet::stdlib::layer::{DatagramEvent, Driver};
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (_raw, side) = pair();
            let (ep, _prepared) = prepare_endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut socket = ep.bind(53)?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            for n in 0..SEND_WINDOW {
                socket.send_to(&[n as u8], peer);
            }
            socket.send_to(b"overrun", peer);
            {
                let mut shared = socket.shared.lock();
                assert_eq!(shared.outstanding, SEND_WINDOW);
                for n in 0..SEND_WINDOW {
                    let (datagram, _) = shared.output.pop_front().unwrap();
                    assert_eq!(datagram.payload(), &[n as u8]);
                }
                assert!(shared.output.pop_front().is_none());
            }
            socket.send_to(b"still waiting", peer);
            assert!(socket.shared.lock().output.is_empty());
            let budget = socket.shared.lock().budget.clone();
            let mut driver = Driver::new(
                Bridge {
                    shared: socket.shared.clone(),
                },
                fcx.stream(fictionet::Label::Named("udp window")),
                budget,
                fcx.now(),
            );
            assert!(matches!(
                driver.deliver(DatagramEvent::Sent(1)),
                Ok(Admit::Taken)
            ));
            driver.run().unwrap();
            socket.send_to(b"after completion", peer);
            let (datagram, _) = socket.shared.lock().output.pop_front().unwrap();
            assert_eq!(datagram.payload(), b"after completion");
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

#[test]
fn an_application_on_each_socket_answers_through_ip_and_udp() {
    use fictionet::stdlib::layer::{DatagramCommand, DatagramEvent};
    #[derive(Audit)]
    struct Echo(std::collections::VecDeque<DatagramCommand<SocketAddr>>);
    impl Layer for Echo {
        type Lower = Datagrams<SocketAddr>;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;
        fn on_event(
            &mut self,
            _: &mut layer::Env<'_, Infallible>,
            event: DatagramEvent<SocketAddr>,
        ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
            match event {
                DatagramEvent::Datagram(datagram) => {
                    self.0.push_back(DatagramCommand::Send(datagram))
                }
                DatagramEvent::Ended => self.0.push_back(DatagramCommand::End),
                DatagramEvent::Sent(_) => {}
            }
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut layer::Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }
        fn take_command(
            &mut self,
            _: &mut layer::Env<'_, Infallible>,
        ) -> Option<DatagramCommand<SocketAddr>> {
            self.0.pop_front()
        }
        fn take_event(
            &mut self,
            _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }
    block_on(fictionet::lab(
        fictionet::Seed::from_u64(3),
        |fcx| async move {
            let (mut raw, side) = pair();
            let ep = endpoint(&fcx, side, "10.0.0.1".parse()?);
            let mut addresses = Vec::new();
            for port in [7, 0] {
                let socket = ep.bind(port)?;
                addresses.push(socket.local_addr());
                let attached = socket.attach(
                    RunBoxed::new(Echo(Default::default())),
                    Budget::new(1 << 20),
                );
                fcx.spawn_step(move |_| attached);
            }
            for local in addresses {
                for (peer, payload) in [
                    ("10.0.0.2:1000", &b""[..]),
                    ("10.0.0.3:2000", b"ping"),
                    ("10.0.0.2:1000", b"again"),
                ] {
                    let peer: SocketAddr = peer.parse()?;
                    raw.send(addressed(peer, local, payload));
                    let answer = fcx.recv(&mut raw).await?;
                    let header = ip::Header::parse_whole(&answer).unwrap();
                    assert_eq!((header.src, header.dst), (local.ip(), peer.ip()));
                    let udp = super::super::Datagram::parse(&answer[header.payload]).unwrap();
                    assert_eq!(
                        (udp.source_port(), udp.destination_port()),
                        (local.port(), peer.port())
                    );
                    assert_eq!(udp.payload(), payload);
                }
            }
            fcx.cancel();
            Ok(())
        },
    ))
    .unwrap();
}

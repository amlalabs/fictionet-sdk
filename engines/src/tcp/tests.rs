use super::*;
use alloc::collections::VecDeque;
use core::net::{Ipv4Addr, Ipv6Addr};
use fictionet_core::FromIter;
use smoltcp::socket::tcp::Socket;

struct Wire(VecDeque<Segment<Vec<u8>>>);
impl Source<Segment<Vec<u8>>> for Wire {
    fn next(&mut self) -> Option<Segment<Vec<u8>>> {
        self.0.pop_front()
    }
}

struct Seeds(u64);
impl Source<u64> for Seeds {
    fn next(&mut self) -> Option<u64> {
        self.0 = self.0.wrapping_add(1);
        Some(self.0)
    }
}

fn limits() -> Limits {
    Limits {
        half_open: 4,
        connections: 8,
        pending_timeout: Duration::from_micros(3_000_000),
        mtu: 1500,
    }
}

fn endpoints(v6: bool) -> (Endpoint, Endpoint) {
    if v6 {
        (
            Endpoint::new(Ipv6Addr::LOCALHOST.into(), 80),
            Endpoint::new(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 2).into(), 49152),
        )
    } else {
        (
            Endpoint::new(Ipv4Addr::new(192, 0, 2, 1).into(), 80),
            Endpoint::new(Ipv4Addr::new(192, 0, 2, 2).into(), 49152),
        )
    }
}

fn peer(
    local: Endpoint,
    remote: Endpoint,
    capacity: usize,
) -> Result<(Socket<'static>, Context), &'static str> {
    let mut cx = Context::new(
        Config {
            ip_addr: local.ip().into(),
            random_seed: 71,
        },
        1500,
        instant(Time(0)),
    )
    .ok_or("context")?;
    let mut socket = Socket::new(
        SocketBuffer::new(vec![0; capacity]),
        SocketBuffer::new(vec![0; capacity]),
    );
    socket
        .connect(&mut cx, remote, local)
        .map_err(|_| "connect")?;
    Ok((socket, cx))
}

fn dispatch(socket: &mut Socket<'static>, cx: &mut Context) -> Option<Segment<Vec<u8>>> {
    let mut out = None;
    let _ = socket.dispatch(cx, |_, (ip, tcp)| {
        out = encode(ip, tcp);
        if out.is_some() { Ok(()) } else { Err(()) }
    });
    out
}

fn deliver(
    socket: &mut Socket<'static>,
    cx: &mut Context,
    segment: &Segment<Vec<u8>>,
) -> Result<Option<Segment<Vec<u8>>>, &'static str> {
    let (ip, _, _) = decode(Time(0), segment).ok_or("decode")?;
    let bytes = segment
        .bytes
        .as_ref()
        .get(ip.header_len()..ip.buffer_len())
        .ok_or("tcp range")?;
    let packet = TcpPacket::new_checked(bytes).map_err(|_| "packet")?;
    let tcp = TcpRepr::parse(&packet, &ip.src_addr(), &ip.dst_addr()).map_err(|_| "tcp")?;
    Ok(socket
        .process(cx, &ip, &tcp, packet.options())
        .and_then(|(ip, tcp)| encode(ip, tcp)))
}

fn network(tcp: &mut Tcp<Vec<u8>, Seeds>, now: Time, segment: Segment<Vec<u8>>) {
    tcp.step(now, &mut FromIter([segment].into_iter()));
}

fn command(tcp: &mut Tcp<Vec<u8>, Seeds>, now: Time, command: Command<Vec<u8>>) {
    tcp.step(now, &mut FromIter([command].into_iter()));
}

fn tick(tcp: &mut Tcp<Vec<u8>, Seeds>, now: Time) {
    <Tcp<Vec<u8>, Seeds> as SM<Segment<Vec<u8>>>>::step(
        tcp,
        now,
        &mut FromIter(core::iter::empty()),
    );
}

fn event(tcp: &mut Tcp<Vec<u8>, Seeds>) -> Option<Event<Vec<u8>>> {
    tcp.next()
}
fn segment(tcp: &mut Tcp<Vec<u8>, Seeds>) -> Option<Segment<Vec<u8>>> {
    tcp.next()
}

fn duplicate(segment: &Segment<Vec<u8>>) -> Segment<Vec<u8>> {
    Segment {
        bytes: Piece::new(segment.bytes.as_ref().to_vec()),
    }
}

#[test]
fn reassembly_pressure_drops_the_arrival_and_preserves_older_ranges() -> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(local.ip(), Seeds(12), limits()).ok_or("engine")?;
    let (mut peer, mut cx) = peer(remote, local, 64)?;
    let conn = establish(&mut tcp, &mut peer, &mut cx)?;
    command(
        &mut tcp,
        Time(0),
        Command::Read {
            conn,
            more: usize::MAX,
        },
    );
    let input: Vec<u8> = (0u8..10).collect();
    peer.send_slice(&input).map_err(|_| "send")?;
    let original = dispatch(&mut peer, &mut cx).ok_or("data")?;
    let (_, header, _) = decode(Time(0), &original).ok_or("header")?;
    let send = |offset: usize, tcp: &mut Tcp<Vec<u8>, Seeds>| -> Result<(), &'static str> {
        let sequence = header
            .sequence
            .wrapping_add(u32::try_from(offset).map_err(|_| "offset")?);
        let mut bytes = Vec::new();
        etherparse::PacketBuilder::ipv4([192, 0, 2, 2], [192, 0, 2, 1], 64)
            .tcp(remote.port(), local.port(), sequence, header.window)
            .ack(header.acknowledgment)
            .write(
                &mut bytes,
                input.get(offset..offset.saturating_add(1)).ok_or("range")?,
            )
            .map_err(|_| "packet")?;
        network(
            tcp,
            Time(0),
            Segment {
                bytes: Piece::new(bytes),
            },
        );
        while segment(tcp).is_some() {}
        Ok(())
    };
    for offset in (1..input.len()).step_by(2) {
        send(offset, &mut tcp)?;
    }
    let mut received = Vec::new();
    for offset in (0..input.len()).step_by(2) {
        send(offset, &mut tcp)?;
        while let Some(ev) = event(&mut tcp) {
            if let Event::Data { bytes, .. } = ev {
                received.extend_from_slice(bytes.as_ref());
            }
        }
    }
    assert!(received.len() < input.len() && input.starts_with(&received));
    assert!(received.len() > input.len().saturating_sub(2));
    for offset in received.len()..input.len() {
        send(offset, &mut tcp)?;
        while let Some(ev) = event(&mut tcp) {
            if let Event::Data { bytes, .. } = ev {
                received.extend_from_slice(bytes.as_ref());
            }
        }
    }
    assert!(received == input);
    Ok(())
}

fn establish(
    tcp: &mut Tcp<Vec<u8>, Seeds>,
    peer: &mut Socket<'static>,
    cx: &mut Context,
) -> Result<Conn, &'static str> {
    network(tcp, Time(0), dispatch(peer, cx).ok_or("syn")?);
    let Event::Request { conn, .. } = event(tcp).ok_or("request")? else {
        return Err("request kind");
    };
    command(
        tcp,
        Time(0),
        Command::Accept {
            conn,
            settings: Settings {
                send_buffer: 32,
                receive_buffer: 32,
                ..Settings::default()
            },
        },
    );
    let peer_local: Endpoint = peer.local_endpoint().ok_or("peer endpoint")?.into();
    let mut reply = None;
    while let Some(packet) = segment(tcp) {
        let (ip, header, _) = decode(Time(0), &packet).ok_or("reply decode")?;
        if Endpoint::new(ip.dst_addr().into(), header.destination) == peer_local {
            reply = Some(packet);
        }
    }
    let reply = reply.ok_or("syn ack")?;
    let ack = deliver(peer, cx, &reply)?
        .or_else(|| dispatch(peer, cx))
        .ok_or("ack")?;
    network(tcp, Time(0), ack);
    assert!(matches!(event(tcp), Some(Event::Established { conn: id, .. }) if id == conn));
    Ok(conn)
}

#[test]
fn credit_bounds_writes_and_a_fault_resets_only_its_connection() -> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(local.ip(), Seeds(8), limits()).ok_or("engine")?;
    let (mut first_peer, mut first_cx) = peer(remote, local, 64)?;
    let first = establish(&mut tcp, &mut first_peer, &mut first_cx)?;
    let Event::Writable {
        more: first_credit, ..
    } = event(&mut tcp).ok_or("credit")?
    else {
        return Err("credit kind");
    };
    command(
        &mut tcp,
        Time(0),
        Command::Write {
            conn: first,
            bytes: vec![71; first_credit],
        },
    );
    assert!(event(&mut tcp).is_none());
    let other = Endpoint::new(remote.ip(), remote.port().saturating_add(1));
    let (mut second_peer, mut second_cx) = peer(other, local, 64)?;
    let second = establish(&mut tcp, &mut second_peer, &mut second_cx)?;
    let Event::Writable { conn, more } = event(&mut tcp).ok_or("credit")? else {
        return Err("credit kind");
    };
    assert!(conn == second && more > 0 && first_credit > 0);
    command(
        &mut tcp,
        Time(0),
        Command::Write {
            conn: second,
            bytes: vec![19; more],
        },
    );
    assert!(event(&mut tcp).is_none());
    for slot in tcp.slots.values() {
        if let Flow::Live(live) = &slot.flow {
            assert!(
                live.socket.send_queue().saturating_add(live.credit.write)
                    <= live.socket.send_capacity()
            );
        }
    }
    command(
        &mut tcp,
        Time(0),
        Command::Write {
            conn: first,
            bytes: vec![83],
        },
    );
    assert!(matches!(event(&mut tcp), Some(Event::Reset { conn, .. }) if conn == first));
    while let Some(packet) = segment(&mut tcp) {
        let (_, header, _) = decode(Time(0), &packet).ok_or("outgoing")?;
        if header.destination == other.port() {
            deliver(&mut second_peer, &mut second_cx, &packet)?;
        }
    }
    assert!(second_peer.can_recv() && second_peer.state() == State::Established);
    let count = tcp.slots.len();
    command(
        &mut tcp,
        Time(0),
        Command::Read {
            conn: first,
            more: usize::MAX,
        },
    );
    command(
        &mut tcp,
        Time(0),
        Command::Accept {
            conn: first,
            settings: Settings::default(),
        },
    );
    assert!(tcp.slots.len() == count && event(&mut tcp).is_none());
    Ok(())
}

#[test]
fn unread_data_stays_in_the_socket_until_credit_and_fin_follows_the_last_byte()
-> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(local.ip(), Seeds(9), limits()).ok_or("engine")?;
    let (mut peer, mut cx) = peer(remote, local, 64)?;
    let conn = establish(&mut tcp, &mut peer, &mut cx)?;
    let input: Vec<u8> = (0u8..23).collect();
    peer.send_slice(&input).map_err(|_| "send")?;
    peer.close();
    network(
        &mut tcp,
        Time(0),
        dispatch(&mut peer, &mut cx).ok_or("data fin")?,
    );
    while let Some(ev) = event(&mut tcp) {
        assert!(!matches!(ev, Event::Data { .. } | Event::End { .. }));
    }
    let mut received = Vec::new();
    for _ in 0..input.len() {
        command(&mut tcp, Time(0), Command::Read { conn, more: 1 });
        if let Some(Event::Data { bytes, .. }) = event(&mut tcp) {
            assert!(bytes.len() <= 1);
            received.extend_from_slice(bytes.as_ref());
        }
    }
    assert!(received == input);
    assert!(matches!(event(&mut tcp), Some(Event::End { conn: id }) if id == conn));
    assert!(event(&mut tcp).is_none());
    command(&mut tcp, Time(0), Command::Close { conn });
    let mut closed = false;
    for turn in 0u64..64 {
        let now = Time(turn.saturating_mul(10_000));
        cx.set_now(instant(now));
        tick(&mut tcp, now);
        while let Some(packet) = segment(&mut tcp) {
            if let Some(reply) = deliver(&mut peer, &mut cx, &packet)? {
                network(&mut tcp, now, reply);
            }
        }
        if let Some(packet) = dispatch(&mut peer, &mut cx) {
            network(&mut tcp, now, packet);
        }
        while let Some(ev) = event(&mut tcp) {
            match ev {
                Event::Closed { conn: id } => {
                    assert!(!closed && id == conn);
                    closed = true;
                }
                _ => return Err("event after end"),
            }
        }
    }
    assert!(closed && tcp.slots.is_empty());
    Ok(())
}

#[test]
fn the_immediate_reply_slot_stops_network_pulls_but_control_commands_are_consumed()
-> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(local.ip(), Seeds(10), limits()).ok_or("engine")?;
    let mut bytes = Vec::new();
    etherparse::PacketBuilder::ipv4([192, 0, 2, 2], [192, 0, 2, 1], 64)
        .tcp(remote.port(), local.port(), 17, 64)
        .ack(91)
        .write(&mut bytes, &[])
        .map_err(|_| "packet build")?;
    let packet = Segment {
        bytes: Piece::new(bytes),
    };
    let mut incoming = FromIter([duplicate(&packet), duplicate(&packet)].into_iter());
    tcp.step(Time(0), &mut incoming);
    assert!(tcp.reply.is_some());
    let waiting = incoming.0.len();
    tcp.step(Time(1), &mut incoming);
    assert!(incoming.0.len() == waiting && waiting > 0);
    let mut commands = FromIter([Command::Reset { conn: Conn(0) }].into_iter());
    tcp.step(Time(1), &mut commands);
    assert!(commands.0.len() == 0 && tcp.reply.is_some());
    assert!(segment(&mut tcp).is_some());
    tcp.step(Time(2), &mut incoming);
    assert!(incoming.0.len() < waiting && segment(&mut tcp).is_some());
    Ok(())
}

#[test]
fn active_open_uses_the_same_credit_interface_and_names_do_not_wrap() -> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(
        local.ip(),
        Seeds(11),
        Limits {
            half_open: 0,
            connections: 0,
            ..limits()
        },
    )
    .ok_or("engine")?;
    tcp.next_name = Some(u64::MAX);
    let mut peer = Socket::new(
        SocketBuffer::new(vec![0; 64]),
        SocketBuffer::new(vec![0; 64]),
    );
    let mut cx = Context::new(
        Config {
            ip_addr: remote.ip().into(),
            random_seed: 2,
        },
        1500,
        instant(Time(0)),
    )
    .ok_or("context")?;
    peer.listen(remote).map_err(|_| "listen")?;
    command(
        &mut tcp,
        Time(0),
        Command::Open {
            local,
            remote,
            settings: Settings::default(),
        },
    );
    deliver(&mut peer, &mut cx, &segment(&mut tcp).ok_or("syn")?)?;
    network(
        &mut tcp,
        Time(0),
        dispatch(&mut peer, &mut cx).ok_or("syn ack")?,
    );
    let Event::Established { conn, .. } = event(&mut tcp).ok_or("established")? else {
        return Err("kind");
    };
    assert!(tcp.next_name.is_none());
    let count = tcp.slots.len();
    command(
        &mut tcp,
        Time(0),
        Command::Open {
            local,
            remote: Endpoint::new(remote.ip(), 81),
            settings: Settings::default(),
        },
    );
    assert!(tcp.slots.len() == count);
    command(&mut tcp, Time(u64::MAX), Command::Reset { conn });
    assert!(matches!(event(&mut tcp), Some(Event::Reset { conn: id, .. }) if id == conn));
    Ok(())
}

#[test]
fn pending_requests_are_bounded_expire_and_never_reuse_a_name() -> Result<(), &'static str> {
    let (local, remote) = endpoints(false);
    let mut tcp = Tcp::new(
        local.ip(),
        Seeds(0),
        Limits {
            half_open: 1,
            ..limits()
        },
    )
    .ok_or("engine")?;
    let (mut peer, mut cx) = peer(remote, local, 32)?;
    let syn = dispatch(&mut peer, &mut cx).ok_or("syn")?;
    network(&mut tcp, Time(0), duplicate(&syn));
    let Event::Request {
        conn: first,
        syn: request,
    } = event(&mut tcp).ok_or("request")?
    else {
        return Err("request kind");
    };
    assert!(request.local == local && request.remote == remote);
    let (ip, header, ttl) = decode(Time(0), &syn).ok_or("syn decode")?;
    let wire = syn.bytes.as_ref().get(ip.header_len()..).ok_or("syn tcp")?;
    assert!(header.window == request.header.window && request.ttl == ttl);
    let summary = TcpPacket::new_checked(wire)
        .map_err(|_| "syn packet")?
        .options_summary()
        .map_err(|_| "syn options")?;
    assert!(request.mss == summary.max_segment_size);
    assert!(header.options.of(wire) == request.options.get(..request.options_len));
    assert!(tcp.half_open() > 0 && tcp.completed_handshakes() == 0);
    let other = Endpoint::new(remote.ip(), remote.port().saturating_add(1));
    let (mut second, mut cx2) = self::peer(other, local, 32)?;
    let other_syn = dispatch(&mut second, &mut cx2).ok_or("second syn")?;
    let before = tcp.dropped();
    network(&mut tcp, Time(1), other_syn);
    assert!(tcp.dropped() > before && event(&mut tcp).is_none());
    tick(&mut tcp, Time(limits().pending_timeout.total_micros()));
    assert!(matches!(event(&mut tcp), Some(Event::Reset { conn, .. }) if conn == first));
    assert!(tcp.half_open() == 0);
    command(
        &mut tcp,
        Time(4_000_000),
        Command::Accept {
            conn: first,
            settings: Settings::default(),
        },
    );
    assert!(segment(&mut tcp).is_none());
    network(&mut tcp, Time(4_000_000), syn);
    assert!(matches!(event(&mut tcp), Some(Event::Request { conn, .. }) if conn > first));
    Ok(())
}

#[test]
fn only_finished_handshakes_count_and_rejection_uses_a_reset() -> Result<(), &'static str> {
    for reject in [false, true] {
        let (local, remote) = endpoints(false);
        let mut tcp = Tcp::new(local.ip(), Seeds(1), limits()).ok_or("engine")?;
        let (mut peer, mut cx) = peer(remote, local, 64)?;
        network(
            &mut tcp,
            Time(0),
            dispatch(&mut peer, &mut cx).ok_or("syn")?,
        );
        let Event::Request { conn, .. } = event(&mut tcp).ok_or("request")? else {
            return Err("kind");
        };
        assert!(tcp.completed_handshakes() == 0);
        if reject {
            command(&mut tcp, Time(1), Command::Reject { conn });
        } else {
            command(
                &mut tcp,
                Time(1),
                Command::Accept {
                    conn,
                    settings: Settings::default(),
                },
            );
        }
        assert!(tcp.completed_handshakes() == 0);
        let reply = segment(&mut tcp).ok_or("reply")?;
        let immediate = deliver(&mut peer, &mut cx, &reply)?;
        if reject {
            assert!(peer.state() == State::Closed);
            assert!(matches!(event(&mut tcp), Some(Event::Reset { .. })));
            assert!(tcp.completed_handshakes() == 0);
        } else {
            assert!(peer.state() == State::Established);
            let ack = immediate
                .or_else(|| dispatch(&mut peer, &mut cx))
                .ok_or("ack")?;
            network(&mut tcp, Time(2), duplicate(&ack));
            assert!(tcp.completed_handshakes() > 0);
            let count = tcp.completed_handshakes();
            network(&mut tcp, Time(3), ack);
            assert!(tcp.completed_handshakes() == count && tcp.half_open() == 0);
            assert!(matches!(event(&mut tcp), Some(Event::Established { .. })));
        }
    }
    Ok(())
}

#[test]
fn streams_preserve_bytes_once_in_order_under_loss_reorder_and_duplication()
-> Result<(), &'static str> {
    for v6 in [false, true] {
        for damaged in [false, true] {
            let (local, remote) = endpoints(v6);
            let mut tcp = Tcp::new(local.ip(), Seeds(2), limits()).ok_or("engine")?;
            let (mut peer, mut cx) = peer(remote, local, 8192)?;
            let input: Vec<u8> = (0u32..4093).map(|n| n.wrapping_mul(71) as u8).collect();
            let outgoing: Vec<u8> = input.iter().rev().copied().collect();
            let mut received = Vec::new();
            let mut peer_received = Vec::new();
            let mut peer_written = 0usize;
            let mut written = 0usize;
            let mut conn = None;
            let mut credit = 0usize;
            let mut held = None;
            let mut deliveries = 0usize;
            let mut dropped = false;
            let mut ended = false;
            let mut incoming = Wire(VecDeque::new());
            for turn in 0u64..2500 {
                let now = Time(turn.saturating_mul(10_000));
                cx.set_now(instant(now));
                tick(&mut tcp, now);
                if peer.state() == State::Established && peer_written < input.len() {
                    let end = peer_written.saturating_add(211).min(input.len());
                    let bytes = input.get(peer_written..end).ok_or("peer write range")?;
                    let n = peer.send_slice(bytes).map_err(|_| "peer write")?;
                    peer_written = peer_written.saturating_add(n);
                }
                if let Some(packet) = dispatch(&mut peer, &mut cx) {
                    let (_, h, _) = decode(Time(0), &packet).ok_or("peer output")?;
                    let is_data = packet.bytes.len()
                        > decode(Time(0), &packet)
                            .ok_or("header")?
                            .0
                            .header_len()
                            .saturating_add(h.options.end);
                    if damaged && is_data && !dropped {
                        dropped = true;
                    } else if damaged && is_data && held.is_none() {
                        held = Some(packet);
                    } else {
                        incoming.0.push_back(duplicate(&packet));
                        incoming.0.push_back(packet);
                        if let Some(packet) = held.take() {
                            incoming.0.push_back(packet);
                        }
                        deliveries = deliveries.saturating_add(1);
                    }
                }
                if turn % 7 == 0
                    && let Some(packet) = held.take()
                {
                    incoming.0.push_back(packet);
                }
                tcp.step(now, &mut incoming);
                while let Some(packet) = segment(&mut tcp) {
                    let copy = duplicate(&packet);
                    if let Some(reply) = deliver(&mut peer, &mut cx, &packet)? {
                        incoming.0.push_back(reply);
                    }
                    if damaged && let Some(reply) = deliver(&mut peer, &mut cx, &copy)? {
                        incoming.0.push_back(reply);
                    }
                }
                while let Some(ev) = event(&mut tcp) {
                    match ev {
                        Event::Request { conn: id, .. } => command(
                            &mut tcp,
                            now,
                            Command::Accept {
                                conn: id,
                                settings: Settings {
                                    receive_buffer: 512,
                                    send_buffer: 512,
                                    mss: 128,
                                    ..Settings::default()
                                },
                            },
                        ),
                        Event::Established { conn: id, .. } => {
                            conn = Some(id);
                            command(
                                &mut tcp,
                                now,
                                Command::Read {
                                    conn: id,
                                    more: usize::MAX,
                                },
                            );
                        }
                        Event::Writable { more, .. } => {
                            credit = credit.saturating_add(more);
                        }
                        Event::Data { bytes, .. } => {
                            received.extend_from_slice(bytes.as_ref());
                        }
                        Event::End { .. } => {
                            ended = true;
                        }
                        Event::Reset { .. } => return Err("unexpected reset"),
                        Event::Closed { .. } => {}
                    }
                }
                if let Some(conn) = conn
                    && credit > 0
                    && written < outgoing.len()
                {
                    let count = credit.min(outgoing.len().saturating_sub(written));
                    let end = written.saturating_add(count);
                    let bytes = outgoing.get(written..end).ok_or("write range")?.to_vec();
                    command(&mut tcp, now, Command::Write { conn, bytes });
                    credit = credit.saturating_sub(count);
                    written = end;
                }
                if peer.can_recv() {
                    let mut bytes = [0; 137];
                    let n = peer.recv_slice(&mut bytes).map_err(|_| "peer read")?;
                    peer_received.extend_from_slice(bytes.get(..n).ok_or("peer read range")?);
                }
                if received.len() == input.len() && peer_received.len() == outgoing.len() && !ended
                {
                    peer.close();
                }
            }
            assert!(
                received == input && peer_received == outgoing,
                "v6 {v6} damaged {damaged} received {} peer received {} peer written {peer_written} written {written} peer {:?}",
                received.len(),
                peer_received.len(),
                peer.state()
            );
            assert!(ended && deliveries > 0 && (!damaged || dropped));
            assert!(tcp.completed_handshakes() > 0);
        }
    }
    Ok(())
}

#[test]
fn an_open_that_cannot_start_is_reset_under_its_own_name() -> Result<(), &'static str> {
    for v6 in [false, true] {
        let (local, remote) = endpoints(v6);
        let mut tcp = Tcp::new(local.ip(), Seeds(3), limits()).ok_or("engine")?;
        let open = |local, remote| Command::Open {
            local,
            remote,
            settings: Settings::default(),
        };
        command(&mut tcp, Time(0), open(local, remote));
        assert!(segment(&mut tcp).is_some());
        // The same pair again, and a local address that is not the engine's.
        let elsewhere = Endpoint::new(remote.ip(), local.port());
        command(&mut tcp, Time(0), open(local, remote));
        command(&mut tcp, Time(0), open(elsewhere, remote));
        let mut resets = Vec::new();
        while let Some(event) = event(&mut tcp) {
            let Event::Reset {
                conn,
                local,
                remote,
            } = event
            else {
                return Err("only the refused opens report");
            };
            resets.push((conn, local, remote));
        }
        let [(one, first), (two, second)] = resets
            .iter()
            .map(|(conn, local, remote)| (*conn, (*local, *remote)))
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| "one reset per refused open")?;
        assert!(one != two);
        assert!([first, second].contains(&(local, remote)));
        assert!([first, second].contains(&(elsewhere, remote)));
        // The first open goes on, alone, under its pair.
        assert!(tcp.slots.len() == 1);
        assert!(
            tcp.pairs
                .get(&(local, remote))
                .is_some_and(|conn| tcp.slots.contains_key(conn))
        );
    }
    Ok(())
}

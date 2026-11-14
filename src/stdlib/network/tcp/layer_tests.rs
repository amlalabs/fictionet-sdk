//! Packet and stream regressions against the production TCP layer.
use super::super::{BUFFER, MIN_BUFFER, Options, TCP};
use super::*;
use crate::stdlib::layer::{Chunk, Observations, Timetable};
use crate::stdlib::network::ip::{set_header_checksum, transport_checksum};
use crate::stdlib::network::{Port, Protocol};
use crate::{Cx, Seed, block_on, lab};
use std::net::{IpAddr, SocketAddr};

struct Fixture {
    world: crate::stdlib::layer::LayerWorld,
    tcp: TcpLayer,
    entropy: Stream,
    budget: Budget,
    timers: Timetable<()>,
    observations: Observations<()>,
}
impl Fixture {
    fn listen(local: SocketAddr, remote: SocketAddr, options: Options) -> Self {
        Self::listen_in(local, remote, options, Budget::unlimited())
    }
    fn listen_in(local: SocketAddr, remote: SocketAddr, options: Options, budget: Budget) -> Self {
        let mut entropy = Stream::new(Seed::from_u64(1));
        let flow = Flow {
            port: Port {
                machine: crate::stdlib::network::NetState::<()>::default().add_machine(),
                protocol: Protocol::Tcp,
                number: local.port(),
            },
            local: local.ip(),
            remote,
        };
        Self {
            world: crate::stdlib::layer::LayerWorld::new(usize::MAX),
            tcp: TcpLayer::listen(flow, options, &mut entropy, Instant::ZERO, budget.clone())
                .unwrap(),
            entropy,
            budget,
            timers: Timetable::new(),
            observations: Observations::new(0),
        }
    }
    fn connect(
        local: SocketAddr,
        remote: SocketAddr,
        options: Options,
        now: smoltcp::time::Instant,
    ) -> Self {
        let mut fixture = Self::listen(local, remote, options.clone());
        let flow = fixture.tcp.flow;
        fixture.tcp = TcpLayer::connect(
            flow,
            options,
            &mut fixture.entropy,
            unsmol(now),
            fixture.budget.clone(),
        )
        .unwrap();
        fixture
    }
    fn call<R>(
        &mut self,
        now: smoltcp::time::Instant,
        body: impl FnOnce(&mut TcpLayer, &mut Env<'_, ()>) -> R,
    ) -> R {
        self.world.enter(unsmol(now), |room| {
            let mut env = Env::new(
                unsmol(now),
                &mut self.entropy,
                &self.budget,
                &mut self.observations,
                &mut self.timers,
                room,
            );
            body(&mut self.tcp, &mut env)
        })
    }
    fn receive(&mut self, now: smoltcp::time::Instant, packet: Packet) {
        let Ok(packet) = CheckedIpPacket::from_packet(packet) else {
            return;
        };
        assert!(matches!(
            self.call(now, |tcp, env| tcp
                .on_event(env, PacketEvent::Packet(packet)))
                .unwrap(),
            Admit::Taken
        ));
    }
    fn sent(&mut self, now: smoltcp::time::Instant) -> Vec<Packet> {
        self.call(now, |tcp, env| {
            tcp.advance(env).unwrap();
        });
        let mut sent = Vec::new();
        while let Some(PacketCommand::Send(packet)) =
            self.call(now, |tcp, env| tcp.take_command(env))
        {
            sent.push(packet);
        }
        assert!(
            self.call(now, |tcp, env| tcp.take_work(env)).is_none(),
            "a direct connection needs no listener or shared machine state"
        );
        sent
    }

    fn take_event(&mut self) -> Option<StreamEvent> {
        self.call(smol(self.tcp.cx_time()), |tcp, env| tcp.take_event(env))
    }
}
fn smol_now(cx: &Cx) -> smoltcp::time::Instant {
    smol(cx.now())
}
fn egress(st: &mut Fixture, now: smoltcp::time::Instant) -> Vec<Vec<u8>> {
    st.sent(now).into_iter().map(Packet::into_vec).collect()
}
fn established(
    st: &mut Fixture,
    now: smoltcp::time::Instant,
    local: SocketAddr,
    peer: SocketAddr,
) -> u32 {
    st.receive(now, segment(peer, local, 100, 0, 2));
    let packets = egress(st, now);
    let t = Header::parse_whole(&packets[0])
        .unwrap()
        .payload(&packets[0]);
    let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
    st.receive(now, segment(peer, local, 101, ack, 16));
    assert_eq!(st.tcp.socket.state(), State::Established);
    ack
}
trait Bytes {
    fn send_slice(&mut self, data: &[u8]) -> Result<usize, stcp::SendError>;
    fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, stcp::RecvError>;
}
impl Bytes for stcp::Socket<Answered> {
    fn send_slice(&mut self, data: &[u8]) -> Result<usize, stcp::SendError> {
        let n = data.len().min(self.send_capacity() - self.send_queue());
        self.push(Chunk::unpaid(data[..n].to_vec()))
            .map(|()| n)
            .map_err(|(error, _)| error)
    }
    fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, stcp::RecvError> {
        let mut n = 0;
        while n < data.len() && self.can_recv() {
            let Some(chunk) = self.pop(data.len() - n)? else {
                break;
            };
            data[n..n + chunk.len()].copy_from_slice(&chunk);
            n += chunk.len();
        }
        if n == 0 {
            self.pop(0)?;
        }
        Ok(n)
    }
}
use crate::stdlib::network::ip::{checksum, protocol::ICMP};
use State as TcpState;
fn fix_lengths(packet: &mut [u8], tcp_at: usize, src: IpAddr, dst: IpAddr) {
    let len = packet.len();
    if src.is_ipv4() {
        packet[2..4].copy_from_slice(&(len as u16).to_be_bytes());
        let ihl = (packet[0] & 15) as usize * 4;
        set_header_checksum(&mut packet[..ihl]);
    } else {
        packet[4..6].copy_from_slice(&((len - 40) as u16).to_be_bytes());
    }
    packet[tcp_at + 16..tcp_at + 18].copy_from_slice(&[0, 0]);
    let sum = transport_checksum(src, dst, TCP, &packet[tcp_at..]);
    packet[tcp_at + 16..tcp_at + 18].copy_from_slice(&sum.to_be_bytes());
}

fn pattern(n: usize, salt: u8) -> Vec<u8> {
    (0..n)
        .map(|i| (i as u8).wrapping_mul(31).wrapping_add(salt))
        .collect()
}

fn segment(src: SocketAddr, dst: SocketAddr, seq: u32, ack: u32, flags: u8) -> Packet {
    data_segment(src, dst, seq, ack, flags, &[])
}

fn data_segment(
    src: SocketAddr,
    dst: SocketAddr,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
) -> Packet {
    let mut t = vec![0u8; 20];
    t.extend_from_slice(payload);
    t[0..2].copy_from_slice(&src.port().to_be_bytes());
    t[2..4].copy_from_slice(&dst.port().to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.to_be_bytes());
    t[12] = 5 << 4;
    t[13] = flags;
    t[14..16].copy_from_slice(&65535u16.to_be_bytes());
    let sum = transport_checksum(src.ip(), dst.ip(), TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    fictionet::stdlib::network::ip::packet(src.ip(), dst.ip(), TCP, &t)
}

#[test]
fn far_future_ack_does_not_free_send_buffer() {
    ack_window_boundary(7);
}

#[test]
fn wraparound_window_boundary() {
    ack_window_boundary(u32::MAX - MIN_BUFFER as u32 / 2);
}

fn ack_window_boundary(irs: u32) {
    for reopened in [false, true] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let mut st = Fixture::listen(local, peer, Options::default().buffer(MIN_BUFFER));

            let now = smol_now(&fcx);

            st.receive(
                now,
                Packet::new(segment(peer, local, irs, 0, 0x02).into_vec()),
            );
            let syn_ack = egress(&mut st, now).remove(0);
            let t = Header::parse_whole(&syn_ack).unwrap().payload(&syn_ack);
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let rcv_nxt = irs.wrapping_add(1);
            let edge = rcv_nxt.wrapping_add(u16::from_be_bytes([t[14], t[15]]) as u32);
            assert_eq!(edge, rcv_nxt.wrapping_add(MIN_BUFFER as u32));
            st.receive(
                now,
                Packet::new(segment(peer, local, rcv_nxt, start, 0x10).into_vec()),
            );

            assert_eq!(st.tcp.socket.state(), TcpState::Established);
            assert_eq!(
                st.tcp.socket.send_slice(&vec![0x5a; MIN_BUFFER]).unwrap(),
                MIN_BUFFER
            );
            let sent = egress(&mut st, now);
            assert!(sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                t.len() - ((t[12] >> 4) as usize) * 4 >= 4
            }));
            if reopened {
                let mut p = segment(peer, local, rcv_nxt, start, 0x10).into_vec();
                p[34..36].copy_from_slice(&0u16.to_be_bytes());
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                st.receive(now, Packet::new(p));
                egress(&mut st, now);
            }
            for seq in [rcv_nxt.wrapping_add(10_000_000), edge.wrapping_add(1), edge] {
                let p = segment(peer, local, seq, start.wrapping_add(4), 0x10).into_vec();
                st.receive(now, Packet::new(p));
                let accepted = seq == edge;
                assert_eq!(
                    st.tcp.socket.send_queue(),
                    MIN_BUFFER - if accepted { 4 } else { 0 },
                    "seq={seq}, edge={edge}, reopened={reopened}"
                );
                if !accepted && reopened {
                    assert!(
                        egress(&mut st, now).iter().all(|p| {
                            let t = Header::parse_whole(p).unwrap().payload(p);
                            t.len() == ((t[12] >> 4) as usize) * 4
                        }),
                        "an out-of-window ACK must not reopen the send window"
                    );
                }
            }
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn legitimate_rounded_window_recovery() {
    for irs in [7u32, u32::MAX - BUFFER as u32 / 2] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let mut st = Fixture::listen(local, peer, Options::default());

            let now = smol_now(&fcx);

            let mut syn = segment(peer, local, irs, 0, 0x02).into_vec();
            syn[32] = 6 << 4;
            syn.extend_from_slice(&[1, 3, 3, 7]);
            fix_lengths(&mut syn, 20, peer.ip(), local.ip());
            st.receive(now, Packet::new(syn));
            let syn_ack = egress(&mut st, now).remove(0);
            let t = Header::parse_whole(&syn_ack).unwrap().payload(&syn_ack);
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let origin = irs.wrapping_add(1);

            assert_eq!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .window_scale,
                Some(3)
            );
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add(u16::from_be_bytes([t[14], t[15]]) as u32),
                origin.wrapping_add(65535)
            );
            st.receive(
                now,
                Packet::new(segment(peer, local, origin, start, 0x10).into_vec()),
            );
            st.tcp.socket.set_ack_delay(None);
            assert_eq!(st.tcp.socket.send_slice(b"abcdefgh").unwrap(), 8);
            let sent = egress(&mut st, now);
            assert!(sent.iter().any(|p| {
                let t = Header::parse_whole(p).unwrap().payload(p);
                &t[((t[12] >> 4) as usize) * 4..] == b"abcdefgh"
            }));
            let edge = origin.wrapping_add(BUFFER as u32);
            let t = Header::parse_whole(&sent[0]).unwrap().payload(&sent[0]);
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add((u16::from_be_bytes([t[14], t[15]]) as u32) << 3),
                edge
            );
            let expected = pattern(BUFFER, 7);
            let incoming = |begin: usize, end: usize, ack: u32| {
                let mut p =
                    segment(peer, local, origin.wrapping_add(begin as u32), ack, 0x10).into_vec();
                p.extend_from_slice(&expected[begin..end]);
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                p
            };
            // Fill to the advertised edge out of order, leaving two
            // bytes missing. Then advance the ACK by just one byte.
            for begin in (2..BUFFER).step_by(1024) {
                st.receive(
                    now,
                    Packet::new(incoming(begin, (begin + 1024).min(BUFFER), start)),
                );
                egress(&mut st, now);
            }
            assert_eq!(st.tcp.socket.recv_queue(), 0);
            st.receive(now, Packet::new(incoming(0, 1, start)));
            let sent = egress(&mut st, now);
            let t = Header::parse_whole(sent.last().unwrap())
                .unwrap()
                .payload(sent.last().unwrap());
            let ack = u32::from_be_bytes(t[8..12].try_into().unwrap());
            let win = (u16::from_be_bytes([t[14], t[15]]) as u32) << 3;
            assert_eq!(ack, origin.wrapping_add(1));
            assert_eq!(ack.wrapping_add(win), edge.wrapping_sub(7));
            assert_eq!(st.tcp.socket.recv_queue(), 1);
            // The peer is at the old edge. An ACK outside our send
            // range must still be rejected even at that sequence.
            st.receive(
                now,
                Packet::new(segment(peer, local, edge, start.wrapping_add(9), 0x10).into_vec()),
            );
            assert_eq!(st.tcp.socket.send_queue(), 8);
            st.receive(
                now,
                Packet::new(segment(peer, local, edge, start.wrapping_add(4), 0x10).into_vec()),
            );
            assert_eq!(
                st.tcp.socket.send_queue(),
                4,
                "the rounded window must not strand ACKs"
            );
            st.receive(now, Packet::new(incoming(1, 2, start.wrapping_add(4))));
            assert_eq!(
                st.tcp.socket.recv_queue(),
                BUFFER,
                "the hole's retransmission must be accepted"
            );
            let mut got = vec![0; BUFFER];
            assert_eq!(st.tcp.socket.recv_slice(&mut got).unwrap(), BUFFER);
            assert_eq!(got, expected);
            let sent = egress(&mut st, now);
            let t = Header::parse_whole(sent.last().unwrap())
                .unwrap()
                .payload(sent.last().unwrap());
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap())
                    .wrapping_add((u16::from_be_bytes([t[14], t[15]]) as u32) << 3),
                edge.wrapping_add(BUFFER as u32)
            );
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn sack_acks_preserve_zero_window_changes() {
    for (old, win) in [(123u16, 0u16), (0, 123), (123, 456)] {
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let local: SocketAddr = "10.0.0.1:80".parse()?;
            let peer: SocketAddr = "10.0.0.2:1234".parse()?;
            let mut st = Fixture::listen(local, peer, Options::default());

            let now = smol_now(&fcx);

            let mut syn = segment(peer, local, 7, 0, 2).into_vec();
            syn[32] = 6 << 4;
            syn.extend_from_slice(&[4, 2, 0, 0]);
            fix_lengths(&mut syn, 20, peer.ip(), local.ip());
            st.receive(now, Packet::new(syn));
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .sack_permitted
            );
            let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            st.receive(
                now,
                Packet::new(segment(peer, local, 8, start, 16).into_vec()),
            );

            let ack = |window: u16, sack: bool| {
                let mut p = segment(peer, local, 8, start, 16).into_vec();
                p[34..36].copy_from_slice(&window.to_be_bytes());
                if sack {
                    p[32] = 8 << 4;
                    p.extend_from_slice(&[5, 10]);
                    p.extend_from_slice(&start.wrapping_add(4).to_be_bytes());
                    p.extend_from_slice(&start.wrapping_add(5).to_be_bytes());
                    p.extend_from_slice(&[0, 0]);
                }
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
                p
            };
            st.receive(now, Packet::new(ack(old, false)));
            assert_eq!(st.tcp.socket.send_slice(b"abcdefgh").unwrap(), 8);
            let packets = egress(&mut st, now);
            assert_eq!(packets.len(), usize::from(old != 0));
            if old != 0 {
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(&t[((t[12] >> 4) as usize) * 4..], b"abcdefgh");
            }
            for i in 0..3 {
                // Changing nonzero windows still count toward fast retransmit.
                st.receive(
                    now,
                    Packet::new(ack(if win == 456 { win - i } else { win }, true)),
                );
                let packets = egress(&mut st, now);
                let sends = old == 0 && i == 0 || old != 0 && win != 0 && i == 2;
                assert_eq!(packets.len(), usize::from(sends));
                for p in packets {
                    let t = Header::parse_whole(&p).unwrap().payload(&p);
                    assert_eq!(u32::from_be_bytes(t[4..8].try_into().unwrap()), start);
                    assert_eq!(&t[((t[12] >> 4) as usize) * 4..], b"abcdefgh");
                    assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                }
            }
            assert_eq!(st.tcp.socket.send_queue(), 8);
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn payload_at_buffer_end_preserves_data_and_defers_fin() {
    for (local, peer) in [
        ("10.0.0.1:80", "10.0.0.2:1234"),
        ("[fd00::1]:80", "[fd00::2]:1234"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        for (offset, keep) in [(-10i32, 10usize), (0, 0), (10, 0), (-20, 20)] {
            block_on(lab(Seed::from_u64(1), |fcx| async move {
                let mut st = Fixture::listen(local, peer, Options::default().buffer(MIN_BUFFER));

                let now = smol_now(&fcx);

                let irs = u32::MAX - MIN_BUFFER as u32;
                let origin = irs.wrapping_add(1);
                st.receive(now, Packet::new(segment(peer, local, irs, 0, 2).into_vec()));
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                st.receive(
                    now,
                    Packet::new(segment(peer, local, origin, start, 16).into_vec()),
                );

                st.tcp.socket.set_ack_delay(None);
                let expected = pattern(MIN_BUFFER + 49, 7);
                let incoming = |begin: usize, end: usize, fin: bool| {
                    let mut p = segment(
                        peer,
                        local,
                        origin.wrapping_add(begin as u32),
                        start,
                        16 | u8::from(fin),
                    )
                    .to_vec();
                    let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                    p.extend_from_slice(&expected[begin..end]);
                    fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                    p
                };
                st.receive(now, Packet::new(incoming(0, 19, false)));
                egress(&mut st, now);
                let mut prefix = [0; 19];
                assert_eq!(st.tcp.socket.recv_slice(&mut prefix).unwrap(), 19);
                assert_eq!(prefix, expected[..19]);
                // A duplicate elicits the window opened by the read.
                st.receive(now, Packet::new(incoming(0, 19, false)));
                egress(&mut st, now);
                let edge = 19 + MIN_BUFFER;
                let begin = edge.checked_add_signed(offset as isize).unwrap();
                let p = incoming(begin, begin + 20, true);
                let mut bad = p.clone();
                let tcp_at = Header::parse_whole(&bad).unwrap().payload.start;
                bad[tcp_at + 16] ^= 1;
                st.receive(now, Packet::new(bad));
                assert!(egress(&mut st, now).is_empty());
                assert_eq!(st.tcp.socket.recv_queue(), 0);
                assert!(!st.tcp.socket.has_pending_recv());
                assert!(!(st.tcp.socket.state() == State::CloseWait));
                st.receive(now, Packet::new(p));
                assert_eq!(st.tcp.socket.recv_queue(), 0);
                assert_eq!(st.tcp.socket.has_pending_recv(), keep != 0);
                assert_eq!(st.tcp.socket.state(), TcpState::Established);
                assert!(!(st.tcp.socket.state() == State::CloseWait));
                let packets = egress(&mut st, now);
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(
                    u32::from_be_bytes(t[8..12].try_into().unwrap()),
                    origin.wrapping_add(19)
                );
                assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                let gap_end = edge - keep;
                for at in (19..gap_end).step_by(1024) {
                    st.receive(
                        now,
                        Packet::new(incoming(at, (at + 1024).min(gap_end), false)),
                    );
                    egress(&mut st, now);
                }
                let mut got = vec![0; MIN_BUFFER];
                assert_eq!(st.tcp.socket.recv_slice(&mut got).unwrap(), MIN_BUFFER);
                assert_eq!(got, expected[19..edge]);
                assert!(!(st.tcp.socket.state() == State::CloseWait));
                egress(&mut st, now);
                // The discarded tail and FIN fit after the application reads.
                st.receive(now, Packet::new(incoming(edge, begin + 20, true)));
                let packets = egress(&mut st, now);
                assert_eq!(packets.len(), 1);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(
                    u32::from_be_bytes(t[8..12].try_into().unwrap()),
                    origin.wrapping_add((begin + 21) as u32)
                );
                assert_eq!(transport_checksum(local.ip(), peer.ip(), TCP, t), 0);
                let mut tail = [0; 30];
                if begin + 20 != edge {
                    let len = st.tcp.socket.recv_slice(&mut tail).unwrap();
                    assert_eq!(len, begin + 20 - edge);
                    assert_eq!(&tail[..len], &expected[edge..begin + 20]);
                }
                assert_eq!(
                    st.tcp.socket.recv_slice(&mut tail),
                    Err(stcp::RecvError::Finished)
                );
                assert!((st.tcp.socket.state() == State::CloseWait));
                drop(st);
                fcx.cancel();
                Ok(())
            }))
            .unwrap();
        }
    }
}

#[test]
fn bytes_after_the_peers_fin_are_not_read() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let local: SocketAddr = "10.0.0.1:80".parse()?;
        let peer: SocketAddr = "10.0.0.2:1234".parse()?;
        let mut st = Fixture::listen(local, peer, Options::default());

        let now = smol_now(&fcx);

        let ack = established(&mut st, now, local, peer);
        st.receive(
            now,
            Packet::new(segment(peer, local, 101, ack, 0x11).into_vec()),
        );
        assert_eq!(st.tcp.socket.state(), TcpState::CloseWait);
        egress(&mut st, now);
        let mut buf = [0; 8];
        assert_eq!(
            st.tcp.socket.recv_slice(&mut buf),
            Err(stcp::RecvError::Finished)
        );
        // The peer sends more after its FIN, next in sequence.
        let mut late = segment(peer, local, 102, ack, 0x18).into_vec();
        late.extend_from_slice(b"late");
        fix_lengths(&mut late, 20, peer.ip(), local.ip());
        st.receive(now, Packet::new(late));
        assert_eq!(
            st.tcp.socket.recv_queue(),
            0,
            "bytes after the FIN entered the stream"
        );
        assert_eq!(
            st.tcp.socket.recv_slice(&mut buf),
            Err(stcp::RecvError::Finished)
        );
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn icmp_requires_the_current_syn_and_a_valid_quote() {
    use fictionet::stdlib::network::{icmp, ip};

    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let local: SocketAddr = "10.0.0.1:49152".parse().unwrap();
        let peer: SocketAddr = "10.0.0.2:80".parse().unwrap();

        let mut previous = None;
        for (attempt, options) in [false, true].into_iter().enumerate() {
            // The second attempt comes a millisecond later. Its initial
            // sequence number then differs from the first's, which on
            // the same endpoints at the same instant it would not
            // (RFC 6528).
            let now = smol_now(&fcx) + smoltcp::time::Duration::from_millis(attempt as u64);
            let mut st = Fixture::connect(local, peer, Options::default().buffer(MIN_BUFFER), now);

            let syn = egress(&mut st, now).remove(0);
            if let Some(old) = previous.take() {
                // The same local port and peer now belong to a new attempt.
                st.receive(now, old);
                assert_eq!(st.tcp.socket.state(), TcpState::SynSent);
            }
            let fragmentation_needed =
                icmp::error(&syn, "10.0.0.254".parse().unwrap(), 3, 4, 1400).unwrap();
            st.receive(now, Packet::new(fragmentation_needed.to_vec()));
            assert_eq!(
                st.tcp.socket.state(),
                TcpState::SynSent,
                "fragmentation needed"
            );
            let error = icmp::host_unreachable(&syn, "10.0.0.254".parse().unwrap())
                .unwrap()
                .to_vec();
            for fault in [
                "outer_ip",
                "icmp_checksum",
                "type",
                "code",
                "destination",
                "version",
                "quoted_ip",
                "protocol",
                "fragment",
                "local_ip",
                "remote_ip",
                "local_port",
                "remote_port",
                "sequence",
                "flags",
                "tcp_checksum",
                "length",
            ] {
                let mut p = error.clone();
                match fault {
                    "outer_ip" => p[10] ^= 1,
                    "icmp_checksum" => p[22] ^= 1,
                    "type" => p[20] = 11,
                    "code" => p[21] = 16,
                    "destination" => p[19] ^= 1,
                    "version" => p[28] = 0x65,
                    "quoted_ip" => p[38] ^= 1,
                    "protocol" => p[37] = 17,
                    "fragment" => p[35] = 1,
                    "local_ip" => p[43] ^= 1,
                    "remote_ip" => p[47] ^= 1,
                    "local_port" => p[49] ^= 1,
                    "remote_port" => p[51] ^= 1,
                    "sequence" => p[55] ^= 1,
                    "flags" => p[61] = 0x10,
                    "tcp_checksum" => p[64] ^= 1,
                    "length" => p[31] = 28,
                    _ => unreachable!(),
                }
                if matches!(
                    fault,
                    "local_ip" | "remote_ip" | "local_port" | "remote_port" | "sequence"
                ) {
                    // The minimum quote has no TCP checksum to mask a tuple mismatch.
                    p.truncate(56);
                    p[2..4].copy_from_slice(&56u16.to_be_bytes());
                }
                // Keep unrelated checksums valid so each rejection is tested.
                if !matches!(
                    fault,
                    "outer_ip" | "icmp_checksum" | "quoted_ip" | "version"
                ) {
                    ip::set_header_checksum(&mut p[28..48]);
                    ip::set_header_checksum(&mut p[..20]);
                }
                if fault != "icmp_checksum" {
                    p[22..24].fill(0);
                    let sum = checksum(&p[20..]);
                    p[22..24].copy_from_slice(&sum.to_be_bytes());
                }
                st.receive(now, Packet::new(p));
                assert_eq!(st.tcp.socket.state(), TcpState::SynSent, "{fault}");
            }
            // A truncated quote must contain all eight identity bytes.
            for len in 0..28 {
                let mut message = vec![3, 1, 0, 0, 0, 0, 0, 0];
                message.extend_from_slice(&syn[..len]);
                let sum = checksum(&message);
                message[2..4].copy_from_slice(&sum.to_be_bytes());
                let p = ip::packet(peer.ip(), local.ip(), ICMP, &message);
                st.receive(now, Packet::new(p.to_vec()));
                assert_eq!(
                    st.tcp.socket.state(),
                    TcpState::SynSent,
                    "quote length {len}"
                );
            }
            // Also accept the minimum quote with IPv4 options.
            let mut valid = error.clone();
            if options {
                valid.splice(48..48, [1; 4]);
                valid[28] = 0x46;
                let total = u16::from_be_bytes([valid[30], valid[31]]) + 4;
                valid[30..32].copy_from_slice(&total.to_be_bytes());
                ip::set_header_checksum(&mut valid[28..52]);
                valid.truncate(60);
                valid[2..4].copy_from_slice(&60u16.to_be_bytes());
                ip::set_header_checksum(&mut valid[..20]);
                valid[22..24].fill(0);
                let sum = checksum(&valid[20..]);
                valid[22..24].copy_from_slice(&sum.to_be_bytes());
            }
            st.receive(now, Packet::new(valid));
            assert_eq!(st.tcp.socket.state(), TcpState::Closed);
            assert_eq!(st.tcp.failure.unwrap(), ConnError::Unreachable(1));
            previous = Some(Packet::new(error));
        }

        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn rejected_syn_acks_leave_handshake_bookkeeping_unchanged() {
    rejected_syn_acks(false);
}

#[test]
fn unsolicited_syn_acks_leave_established_bookkeeping_unchanged() {
    rejected_syn_acks(true);
}

fn rejected_syn_acks(established: bool) {
    for (local, peer) in [
        ("10.0.0.1:1234", "10.0.0.2:80"),
        ("[fd00::1]:1234", "[fd00::2]:80"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        block_on(lab(Seed::from_u64(1), |fcx| async move {
            let now = smol_now(&fcx);

            let mut st = Fixture::connect(local, peer, Options::default().buffer(MIN_BUFFER), now);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
            let irs = u32::MAX - 3;
            if established {
                st.receive(
                    now,
                    Packet::new(segment(peer, local, irs, ack, 0x12).into_vec()),
                );
                egress(&mut st, now);
                assert_eq!(st.tcp.socket.state(), TcpState::Established);
            }
            let before = st.tcp.socket.state();
            for fault in [
                "empty_checksum",
                "checksum",
                "ack",
                "offset",
                "options",
                "flags",
                "ip",
                "none",
            ] {
                // A valid SYN-ACK can establish, and RST can close the socket.
                if matches!(fault, "none" | "flags") && !established
                    || fault == "ip" && local.is_ipv6()
                {
                    continue;
                }
                // This origin would put the receive edge at the first real byte.
                let seq = irs.wrapping_sub(MIN_BUFFER as u32);
                let mut p = segment(peer, local, seq, ack, 0x12).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                if !matches!(fault, "empty_checksum" | "none") {
                    p.extend_from_slice(b"ignored");
                }
                match fault {
                    "ack" => p[tcp_at + 8..tcp_at + 12]
                        .copy_from_slice(&ack.wrapping_add(1).to_be_bytes()),
                    "offset" => p[tcp_at + 12] = 4 << 4,
                    "options" => {
                        p[tcp_at + 12] = 6 << 4;
                        p[tcp_at + 20..tcp_at + 24].copy_from_slice(&[2, 1, 0, 0]);
                    }
                    "flags" => p[tcp_at + 13] |= 4,
                    _ => {}
                }
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                if matches!(fault, "empty_checksum" | "checksum") {
                    p[tcp_at + 16] ^= 1;
                } else if fault == "ip" {
                    p[10] ^= 1;
                }
                st.receive(now, Packet::new(p));
                assert_eq!(st.tcp.socket.state(), before, "{fault}");
                assert_eq!(st.tcp.socket.recv_queue(), 0, "{fault}");
                assert!(!st.tcp.socket.has_pending_recv(), "{fault}");
                egress(&mut st, now);
            }
            if !established {
                st.receive(
                    now,
                    Packet::new(segment(peer, local, irs, ack, 0x12).into_vec()),
                );
                egress(&mut st, now);
            }
            assert_eq!(st.tcp.socket.state(), TcpState::Established);
            // Out-of-order data crosses zero. Releasing quiet pages must
            // preserve it until the gap fills.
            let expected = b"abcdefgh";
            for begin in [4usize, 0] {
                let seq = irs.wrapping_add(1).wrapping_add(begin as u32);
                let mut p = segment(peer, local, seq, ack, 0x10).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                p.extend_from_slice(&expected[begin..begin + 4]);
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                st.receive(now, Packet::new(p));
                egress(&mut st, now);
            }
            let mut got = [0; 8];
            assert_eq!(st.tcp.socket.recv_slice(&mut got).unwrap(), expected.len());
            assert_eq!(&got, expected);
            if !established {
                let local = SocketAddr::new(local.ip(), local.port() + 1);
                let mut st =
                    Fixture::connect(local, peer, Options::default().buffer(MIN_BUFFER), now);
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                let ack = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                let seq = irs.wrapping_sub(MIN_BUFFER as u32);
                let mut p = segment(peer, local, seq, ack, 0x16).into_vec();
                let tcp_at = Header::parse_whole(&p).unwrap().payload.start;
                p.extend_from_slice(b"ignored");
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());
                // RFC 9293 section 3.10.7.3 accepts RST with an acceptable ACK in SYN-SENT.
                st.receive(now, Packet::new(p));
                assert_eq!(st.tcp.socket.state(), TcpState::Closed);
                assert_eq!(st.tcp.failure.unwrap(), ConnError::Reset);
                assert_eq!(st.tcp.socket.recv_queue(), 0, "flags");
                assert!(!st.tcp.socket.has_pending_recv(), "flags");
                assert!(egress(&mut st, now).is_empty());
            }
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn simultaneous_open_records_the_accepted_syn_origin() {
    block_on(lab(Seed::from_u64(1), |fcx| async move {
        let local: SocketAddr = "10.0.0.1:1234".parse()?;
        let peer: SocketAddr = "10.0.0.2:80".parse()?;
        let now = smol_now(&fcx);

        let mut st = Fixture::connect(local, peer, Options::default().buffer(MIN_BUFFER), now);
        egress(&mut st, now);
        st.receive(
            now,
            Packet::new(segment(peer, local, u32::MAX, 0, 0x02).into_vec()),
        );
        assert_eq!(st.tcp.socket.state(), TcpState::SynReceived);
        let packets = egress(&mut st, now);
        let t = Header::parse_whole(&packets[0])
            .unwrap()
            .payload(&packets[0]);
        assert_eq!(t[13], 0x12);
        assert_eq!(u32::from_be_bytes(t[8..12].try_into().unwrap()), 0);
        drop(st);
        fcx.cancel();
        Ok(())
    }))
    .unwrap();
}

#[test]
fn client_advertised_window_uses_negotiated_scale() {
    for scaled in [false, true] {
        block_on(lab(Seed::from_u64(1), move |fcx| async move {
            let local: SocketAddr = "10.0.0.1:1234".parse()?;
            let peer: SocketAddr = "10.0.0.2:80".parse()?;
            let now = smol_now(&fcx);

            let mut st = Fixture::connect(local, peer, Options::default().buffer(BUFFER), now);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(
                TcpPacket::new_unchecked(t)
                    .options_summary()
                    .unwrap()
                    .window_scale,
                Some(3)
            );
            assert_eq!(t[13] & 16, 0, "a SYN has no ACK");
            let start = st.tcp.initial.unwrap().wrapping_add(1);
            let mut p = segment(peer, local, 7, start, 0x12).into_vec();
            if scaled {
                p[32] = 6 << 4;
                p.extend_from_slice(&[1, 3, 3, 7]);
                fix_lengths(&mut p, 20, peer.ip(), local.ip());
            }
            st.receive(now, Packet::new(p));
            assert_eq!(st.tcp.socket.state(), TcpState::Established);
            let packets = egress(&mut st, now);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            let shift = if scaled { 3 } else { 0 };
            let win = (u16::from_be_bytes([t[14], t[15]]) as u32) << shift;
            assert_eq!(win, if scaled { BUFFER as u32 } else { 65535 });
            assert_eq!(
                u32::from_be_bytes(t[8..12].try_into().unwrap()).wrapping_add(win),
                8 + win
            );
            drop(st);
            fcx.cancel();
            Ok(())
        }))
        .unwrap();
    }
}

#[test]
fn scaled_syn_ack_data_crossing_buffer_end() {
    scaled_syn_ack_buffer_end(false);
}

#[test]
fn scaled_syn_ack_data_past_buffer_end() {
    scaled_syn_ack_buffer_end(true);
}

fn scaled_syn_ack_buffer_end(read_as_received: bool) {
    for (local, peer) in [
        ("10.0.0.1:80", "10.0.0.2:1234"),
        ("[fd00::1]:80", "[fd00::2]:1234"),
    ] {
        let local: SocketAddr = local.parse().unwrap();
        let peer: SocketAddr = peer.parse().unwrap();
        let result = block_on(lab(Seed::from_u64(1), move |_fcx| async move {
            let mut st = Fixture::listen(local, peer, Options::default());

            let now = smoltcp::time::Instant::from_millis(100);
            let tcp_at = if local.is_ipv4() { 20 } else { 40 };
            // Cross sequence number zero while filling the buffer.
            let irs = u32::MAX - 131072;
            let start = {
                let mut syn = segment(peer, local, irs, 0, 0x02).into_vec();
                syn[tcp_at + 12] = 6 << 4;
                syn.extend_from_slice(&[1, 3, 3, 7]);
                fix_lengths(&mut syn, tcp_at, peer.ip(), local.ip());

                st.receive(now, Packet::new(syn));
                let packets = egress(&mut st, now);
                let t = Header::parse_whole(&packets[0])
                    .unwrap()
                    .payload(&packets[0]);
                assert_eq!(t[13], 0x12);
                let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
                st.receive(
                    now,
                    Packet::new(segment(peer, local, irs.wrapping_add(1), start, 0x10).into_vec()),
                );

                egress(&mut st, now);
                start
            };

            let capacity = { st.tcp.socket.recv_capacity() };
            assert_eq!(capacity, 256 * 1024);
            // Vary the pattern across buffer laps so overwritten bytes differ.
            let expected: Vec<u8> = (0..(capacity + 4096).div_ceil(997))
                .flat_map(|i| pattern(997, i as u8))
                .collect();
            let incoming = |st: &mut Fixture, begin: usize, end: usize| {
                let seq = irs.wrapping_add(1).wrapping_add(begin as u32);
                let mut p = segment(peer, local, seq, start, 0x10).into_vec();
                p.extend_from_slice(&expected[begin..end]);
                fix_lengths(&mut p, tcp_at, peer.ip(), local.ip());

                st.receive(now, Packet::new(p));
                egress(st, now);
            };
            let ahead = if read_as_received {
                capacity + 37
            } else {
                capacity - 37
            };
            incoming(&mut st, ahead, ahead + 100);
            let mut got = vec![0; expected.len()];
            let mut read = 0;
            let first_end = if read_as_received {
                expected.len()
            } else {
                ahead
            };
            for begin in (0..first_end).step_by(1024) {
                let end = (begin + 1024).min(first_end);
                incoming(&mut st, begin, end);
                if read_as_received {
                    while read < end {
                        let n = st.tcp.socket.recv_slice(&mut got[read..end]).unwrap();
                        assert!(n > 0);
                        read += n;
                    }
                    assert_eq!(
                        got[..end],
                        expected[..end],
                        "stream differs at offset {begin}"
                    );
                }
            }
            if !read_as_received {
                while read < capacity {
                    let n = st.tcp.socket.recv_slice(&mut got[read..capacity]).unwrap();
                    assert!(n > 0);
                    read += n;
                }
                assert_eq!(got[..capacity], expected[..capacity]);
                // Resend the trimmed tail once application reads make room.
                egress(&mut st, now);
                incoming(&mut st, capacity, expected.len());
                while read < expected.len() {
                    let n = st.tcp.socket.recv_slice(&mut got[read..]).unwrap();
                    assert!(n > 0);
                    read += n;
                }
            }
            assert_eq!(got, expected);
            Err::<(), fictionet::Error>(fictionet::Error::msg("done"))
        }));
        assert_eq!(result.unwrap_err().to_string(), "done");
    }
}

fn connected() -> (Fixture, SocketAddr, SocketAddr, smoltcp::time::Instant, u32) {
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(0);
    let mut fixture = Fixture::listen(local, peer, Options::default());
    let ack = established(&mut fixture, now, local, peer);
    egress(&mut fixture, now);
    (fixture, local, peer, now, ack)
}

#[test]
fn a_write_with_headroom_is_sent_in_place() {
    let (mut st, _, _, now, _) = connected();
    let payload = vec![9; 400];
    let mut chunk = Chunk::block(&st.budget, stcp::HEADROOM, stcp::HEADROOM + 400).unwrap();
    chunk.extend_within(&payload).unwrap();
    assert!(matches!(
        st.call(now, |tcp, env| tcp
            .on_command(env, StreamCommand::Write(chunk)))
            .unwrap(),
        Admit::Taken
    ));
    let sent = st.sent(now);
    let data: Vec<_> = sent.iter().filter(|packet| packet.len() > 400).collect();
    assert_eq!(data.len(), 1);
    assert_eq!(data[0].chunk().capacity(), stcp::HEADROOM + 400, "no copy");
    assert!(data[0].checksums().transport);
    assert!(data[0].ends_with(&payload));
    let later = now + smoltcp::time::Duration::from_secs(5);
    let again = st.sent(later);
    let resent: Vec<_> = again.iter().filter(|packet| packet.len() > 400).collect();
    assert_eq!(resent.len(), 1);
    assert!(
        !resent[0].chunk().shares(data[0].chunk()),
        "copied while shared"
    );
    assert_ne!(resent[0].chunk().capacity(), stcp::HEADROOM + 400);
    assert!(resent[0].ends_with(&payload));
    assert!(
        data[0].ends_with(&payload),
        "the original packet is unchanged"
    );
}

#[test]
fn paid_receive_chunks_are_delivered_without_copying_or_charging_the_reader() {
    let (mut st, local, peer, now, ack) = connected();
    let payload = vec![7; super::super::MTU / 2];
    let bytes = data_segment(peer, local, 101, ack, 16, &payload);
    let original = Chunk::copy_of(&st.budget, &bytes).unwrap();
    st.receive(now, Packet::from_chunk(original.clone()));
    assert_eq!(st.tcp.socket.recv_queue(), payload.len());
    let reader = Budget::new(64);
    let _full = reader.charge(64).unwrap();
    let StreamEvent::Data(chunk) = st.take_event().unwrap() else {
        panic!("received bytes")
    };
    assert_eq!(&chunk[..], &payload[..]);
    assert!(
        chunk.shares(&original),
        "native transport retains the input backing"
    );
    assert_eq!(reader.used(), 64);
    drop((chunk, original));
    assert_eq!(st.tcp.socket.held(), 0);
}

#[test]
fn unread_bytes_outlive_time_wait() {
    let (mut st, local, peer, now, ack) = connected();
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::End))
            .unwrap(),
        Admit::Taken
    ));
    egress(&mut st, now);
    st.receive(
        now,
        data_segment(peer, local, 101, ack.wrapping_add(1), 0x19, b"last words"),
    );
    assert_eq!(st.tcp.socket.state(), State::TimeWait);
    assert_eq!(st.tcp.socket.recv_queue(), 10);
    egress(&mut st, now);
    egress(&mut st, now + smoltcp::time::Duration::from_secs(241));
    assert_eq!(st.tcp.socket.state(), State::Closed);
    let StreamEvent::Data(bytes) = st.take_event().unwrap() else {
        panic!("unread bytes survive transport retirement")
    };
    assert_eq!(&bytes[..], b"last words");
    assert!(matches!(st.take_event(), Some(StreamEvent::Ended)));
}

#[test]
fn reset_waits_for_its_packet_when_output_is_full() {
    let (mut st, local, peer, now, ack) = connected();
    let packet = segment(local, peer, ack, 101, 16);
    let ip = IpRepr::parse(&packet).unwrap();
    let tcp = TcpPacket::new_unchecked(&packet[ip.header_len()..]);
    let repr = TcpRepr::parse(&tcp, &ip.src_addr(), &ip.dst_addr()).unwrap();
    for _ in 0..super::super::EGRESS_PACKETS {
        assert!(st.tcp.output.reserve_reply());
        st.tcp
            .output
            .emit_with(ip.clone(), repr, None, &mut || None, None)
            .unwrap();
    }
    st.tcp.output.ready_sent(|_| {});
    assert!(st.tcp.output.full());
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::Reset))
            .unwrap(),
        Admit::Taken
    ));
    assert!(!st.tcp.is_terminal(), "the unsent reset still has an owner");
    assert!(matches!(st.take_event(), Some(StreamEvent::Reset)));
    let queued = st.sent(now);
    assert_eq!(queued.len(), super::super::EGRESS_PACKETS);
    assert!(!st.tcp.is_terminal());
    let packets = st.sent(now);
    assert_eq!(packets.len(), 1);
    let tcp = Header::parse_whole(&packets[0])
        .unwrap()
        .payload(&packets[0]);
    assert_eq!(tcp[13] & 4, 4);
    assert!(st.tcp.is_terminal());
}

#[test]
fn timer_after_reset_does_not_arm_or_retain_another_connection() {
    let (mut st, _, _, now, _) = connected();
    st.tcp.keep_alive(Some(Duration::from_secs(1)));
    egress(&mut st, now);
    let due = st.timers.next().expect("keepalive timer");
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::Reset))
            .unwrap(),
        Admit::Taken
    ));
    egress(&mut st, now);
    let _ = st.take_event();
    assert!(st.tcp.is_terminal());
    st.call(smol(due), |tcp, env| tcp.on_timer(env, ()))
        .unwrap();
    assert!(st.tcp.is_terminal());
    assert!(st.timers.next().is_none());
    assert!(egress(&mut st, smol(due)).is_empty());
}

#[test]
fn a_reserved_ack_leaves_while_the_data_budget_is_full() {
    let budget = Budget::new(64 * 1024);
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(0);
    let mut st = Fixture::listen_in(local, peer, Options::default(), budget.clone());
    let ack = established(&mut st, now, local, peer);
    st.tcp.socket.set_ack_delay(None);
    egress(&mut st, now);
    let payload = vec![7; 512];
    let bytes = data_segment(peer, local, 101, ack, 16, &payload);
    let packet = Packet::from_chunk(Chunk::copy_of(&budget, &bytes).unwrap());
    let held = budget.charge(budget.limit() - budget.used()).unwrap();
    st.receive(now, packet);
    let packets = st.sent(now);
    assert_eq!(packets.len(), 1);
    let tcp = Header::parse_whole(&packets[0])
        .unwrap()
        .payload(&packets[0]);
    assert_eq!(tcp[13], 16);
    assert_eq!(u32::from_be_bytes(tcp[8..12].try_into().unwrap()), 613);
    assert!(packets[0].checksums().transport);
    assert!(packets[0].chunk().charged() >= packets[0].len());
    assert_eq!(st.tcp.socket.recv_queue(), payload.len());
    assert!(budget.used() <= budget.limit());
    drop((packets, held, st));
    assert_eq!(budget.used(), 0);
}

#[test]
fn a_pending_ack_passes_data_waiting_for_packet_memory() {
    let budget = Budget::new(64 * 1024);
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(0);
    let mut st = Fixture::listen_in(local, peer, Options::default(), budget.clone());
    let ack = established(&mut st, now, local, peer);
    st.tcp.socket.set_ack_delay(None);
    egress(&mut st, now);
    let write = Chunk::copy_of(&budget, &[5; 400]).unwrap();
    let input = Packet::from_chunk(
        Chunk::copy_of(&budget, &data_segment(peer, local, 101, ack, 16, &[7; 512])).unwrap(),
    );
    let full = budget.charge(budget.limit() - budget.used()).unwrap();
    assert!(matches!(
        st.call(now, |tcp, env| tcp
            .on_command(env, StreamCommand::Write(write)))
            .unwrap(),
        Admit::Taken
    ));
    assert!(st.sent(now).is_empty(), "data waits for packet storage");
    st.receive(now, input);
    let packets = st.sent(now);
    assert_eq!(packets.len(), 1);
    let tcp = Header::parse_whole(&packets[0])
        .unwrap()
        .payload(&packets[0]);
    assert_eq!(tcp.len(), usize::from(tcp[12] >> 4) * 4);
    assert_eq!(u32::from_be_bytes(tcp[8..12].try_into().unwrap()), 613);
    assert_eq!(st.tcp.socket.send_queue(), 400);
    drop((full, packets));
    let sent = st.sent(now);
    assert!(sent.iter().any(|packet| packet.ends_with(&[5; 400])));
    drop((sent, st));
    assert_eq!(budget.used(), 0);
}

#[test]
fn insufficient_output_storage_is_refused_before_the_socket_changes() {
    let budget = Budget::new(stcp::PLACES + 1);
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let mut st = Fixture::listen_in(local, peer, Options::default(), budget.clone());
    let packet = CheckedIpPacket::from_packet(segment(peer, local, 100, 0, 2)).unwrap();
    assert!(matches!(
        st.call(smoltcp::time::Instant::from_millis(0), |tcp, env| tcp
            .on_event(env, PacketEvent::Packet(packet)))
            .unwrap(),
        Admit::Blocked(_)
    ));
    assert_eq!(st.tcp.socket.state(), State::Listen);
    assert_eq!(budget.used(), stcp::PLACES);
    assert_eq!(st.tcp.socket.held(), 0);
    drop(st);
    assert_eq!(budget.used(), 0);
}

#[test]
fn a_window_update_after_shutdown_retransmits_refused_data() {
    window_reopens(b"abcdefghijkl");
}
#[test]
fn a_window_update_retransmits_the_last_unacked_bytes() {
    window_reopens(b"abcdefgh");
}
fn window_reopens(data: &[u8]) {
    let local = "10.0.0.1:80".parse().unwrap();
    let peer = "10.0.0.2:1234".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(100);
    let mut st = Fixture::listen(local, peer, Options::default());
    let incoming = |seq, ack, flags, window: u16| {
        let mut p = segment(peer, local, seq, ack, flags).into_vec();
        p[34..36].copy_from_slice(&window.to_be_bytes());
        fix_lengths(&mut p, 20, peer.ip(), local.ip());
        Packet::new(p)
    };
    st.receive(now, incoming(7, 0, 2, 8));
    let packets = egress(&mut st, now);
    let t = Header::parse_whole(&packets[0])
        .unwrap()
        .payload(&packets[0]);
    assert_eq!(t[13], 0x12);
    let start = u32::from_be_bytes(t[4..8].try_into().unwrap()).wrapping_add(1);
    st.receive(now, incoming(8, start, 0x11, 8));
    egress(&mut st, now);
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(
            env,
            StreamCommand::Write(Chunk::unpaid(data.to_vec()))
        ))
        .unwrap(),
        Admit::Taken
    ));
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::End))
            .unwrap(),
        Admit::Taken
    ));
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(
            env,
            StreamCommand::Write(Chunk::unpaid(b"late".to_vec()))
        ))
        .unwrap(),
        Admit::Closed(_)
    ));
    let sent = egress(&mut st, now);
    assert!(sent.iter().any(|p| {
        let t = Header::parse_whole(p).unwrap().payload(p);
        t[usize::from(t[12] >> 4) * 4..] == data[..8]
    }));
    st.receive(now, incoming(9, start.wrapping_add(4), 16, 0));
    assert_eq!(st.tcp.socket.send_queue(), data.len() - 4);
    egress(&mut st, now);
    st.receive(now, incoming(9, start.wrapping_add(4), 16, 32768));
    let sent = egress(&mut st, now);
    assert!(
        sent.iter().any(|p| {
            let t = Header::parse_whole(p).unwrap().payload(p);
            u32::from_be_bytes(t[4..8].try_into().unwrap()) == start.wrapping_add(4)
                && t[usize::from(t[12] >> 4) * 4..].starts_with(b"efgh")
        }),
        "refused bytes must be retransmitted when the window opens"
    );
    assert!(
        sent.iter()
            .all(|p| Header::parse_whole(p).unwrap().payload(p)[13] & 1 == 0)
    );
    let end = start.wrapping_add(data.len() as u32);
    st.receive(now, incoming(9, end, 16, 32768));
    let sent = egress(&mut st, now);
    assert!(
        sent.iter().any(|p| {
            let t = Header::parse_whole(p).unwrap().payload(p);
            t[13] & 1 != 0 && u32::from_be_bytes(t[4..8].try_into().unwrap()) == end
        }),
        "all data was acknowledged so FIN must follow"
    );
    st.receive(now, incoming(9, end.wrapping_add(1), 16, 32768));
    assert_eq!(st.tcp.socket.state(), State::Closed);
}

#[test]
fn a_rejected_ack_does_not_free_send_buffer() {
    let (mut st, local, peer, now, start) = connected();
    assert_eq!(st.tcp.socket.send_slice(b"abcdefgh").unwrap(), 8);
    egress(&mut st, now);
    for (seq, corrupt) in [(102, true), (100, false)] {
        let mut p = segment(peer, local, seq, start.wrapping_add(4), 16).into_vec();
        if corrupt {
            p[36] ^= 1;
        }
        st.receive(now, Packet::new(p));
        assert_eq!(st.tcp.socket.send_queue(), 8);
        assert_eq!(st.tcp.socket.recv_queue(), 0);
        let packets = egress(&mut st, now);
        if corrupt {
            assert!(packets.is_empty());
        } else {
            assert_eq!(packets.len(), 1);
            let t = Header::parse_whole(&packets[0])
                .unwrap()
                .payload(&packets[0]);
            assert_eq!(u32::from_be_bytes(t[8..12].try_into().unwrap()), 101);
        }
    }
    st.receive(now, segment(peer, local, 101, start.wrapping_add(4), 16));
    assert_eq!(st.tcp.socket.send_queue(), 4);
}

#[test]
fn out_of_window_rst_and_fin_keep_the_connection_open() {
    let (mut st, local, peer, now, ack) = connected();
    for flags in [4, 17] {
        st.receive(now, segment(peer, local, 10000000, ack, flags));
        assert_eq!(st.tcp.socket.state(), State::Established);
        assert_eq!(st.tcp.socket.recv_queue(), 0);
        assert!(!st.tcp.socket.has_pending_recv());
        egress(&mut st, now);
    }
    assert!(st.tcp.failure.is_none());
}

#[test]
fn only_a_verified_mark_skips_the_sum() {
    let (mut st, local, peer, now, ack) = connected();
    let mut packet = data_segment(peer, local, 101, ack, 16, b"verified bytes").into_vec();
    packet[36] ^= 1;
    st.receive(now, Packet::new(packet.clone()));
    assert_eq!(st.tcp.socket.recv_queue(), 0);
    let packet = Packet::verified(
        Chunk::unpaid(packet),
        crate::Checksums {
            ip_header: true,
            transport: true,
        },
    );
    st.receive(now, packet);
    assert_eq!(st.tcp.socket.recv_queue(), 14);
    let StreamEvent::Data(data) = st.take_event().unwrap() else {
        panic!("verified transport mark bypasses checksum")
    };
    assert_eq!(&data[..], b"verified bytes");
}

fn exchange(server: &mut Fixture, client: &mut Fixture, now: &mut smoltcp::time::Instant) {
    let horizon = *now + smoltcp::time::Duration::from_millis(100);
    for _ in 0..1000 {
        let to_server = client.sent(*now);
        let to_client = server.sent(*now);
        let quiet = to_server.is_empty() && to_client.is_empty();
        for packet in to_server {
            server.receive(*now, packet);
        }
        for packet in to_client {
            client.receive(*now, packet);
        }
        if quiet {
            let next = [server.timers.next(), client.timers.next()]
                .into_iter()
                .flatten()
                .map(smol)
                .filter(|at| *at > *now)
                .min();
            match next {
                Some(at) if at <= horizon => *now = at,
                _ => return,
            }
        }
    }
    panic!("a bounded exchange failed to settle");
}
fn pair_layers() -> (Fixture, Fixture, smoltcp::time::Instant) {
    let local = "10.0.0.1:80".parse().unwrap();
    let remote = "10.0.0.2:1234".parse().unwrap();
    let mut now = smoltcp::time::Instant::from_millis(0);
    let mut server = Fixture::listen(local, remote, Options::default().buffer(MIN_BUFFER));
    let mut client = Fixture::connect(remote, local, Options::default().buffer(MIN_BUFFER), now);
    exchange(&mut server, &mut client, &mut now);
    assert_eq!(server.tcp.state(), State::Established);
    assert_eq!(client.tcp.state(), State::Established);
    (server, client, now)
}
fn events(st: &mut Fixture) -> Vec<StreamEvent> {
    let mut seen = Vec::new();
    while let Some(event) = st.take_event() {
        seen.push(event);
    }
    seen
}
fn bytes(events: &[StreamEvent]) -> Vec<u8> {
    events
        .iter()
        .flat_map(|event| match event {
            StreamEvent::Data(bytes) => &bytes[..],
            _ => &[][..],
        })
        .copied()
        .collect()
}
#[test]
fn two_layers_carry_a_stream_each_way_with_no_runtime() {
    let (mut server, mut client, mut now) = pair_layers();
    let request = pattern(3000, 1);
    assert!(matches!(
        client
            .call(now, |tcp, env| tcp.on_command(
                env,
                StreamCommand::Write(Chunk::unpaid(request.clone()))
            ))
            .unwrap(),
        Admit::Taken
    ));
    assert!(
        events(&mut client)
            .iter()
            .any(|event| matches!(event, StreamEvent::Written(3000)))
    );
    assert!(matches!(
        client
            .call(now, |tcp, env| tcp.on_command(env, StreamCommand::End))
            .unwrap(),
        Admit::Taken
    ));
    exchange(&mut server, &mut client, &mut now);
    let received = events(&mut server);
    assert_eq!(bytes(&received), request);
    let end = received
        .iter()
        .position(|event| matches!(event, StreamEvent::Ended))
        .unwrap();
    let last = received
        .iter()
        .rposition(|event| matches!(event, StreamEvent::Data(_)))
        .unwrap();
    assert!(last < end, "EOF follows all received bytes");
    let reply = pattern(500, 2);
    assert!(matches!(
        server
            .call(now, |tcp, env| tcp.on_command(
                env,
                StreamCommand::Write(Chunk::unpaid(reply.clone()))
            ))
            .unwrap(),
        Admit::Taken
    ));
    exchange(&mut server, &mut client, &mut now);
    assert_eq!(bytes(&events(&mut client)), reply);
}
#[test]
fn a_lost_segment_is_sent_again_when_its_deadline_comes() {
    let (mut server, mut client, mut now) = pair_layers();
    let message = pattern(1200, 9);
    assert!(matches!(
        client
            .call(now, |tcp, env| tcp.on_command(
                env,
                StreamCommand::Write(Chunk::unpaid(message.clone()))
            ))
            .unwrap(),
        Admit::Taken
    ));
    let lost = client.sent(now);
    assert!(!lost.is_empty());
    assert!(bytes(&events(&mut server)).is_empty());
    now = smol(
        client
            .timers
            .next()
            .expect("unacknowledged bytes arm retransmission"),
    );
    exchange(&mut server, &mut client, &mut now);
    assert_eq!(bytes(&events(&mut server)), message);
    exchange(&mut server, &mut client, &mut now);
    assert_eq!(client.tcp.socket.send_queue(), 0);
}
#[test]
fn a_write_past_the_send_capacity_hands_back_the_tail() {
    let (mut server, mut client, mut now) = pair_layers();
    let size = client.tcp.socket.send_capacity();
    let message = pattern(size + 1, 8);
    let Admit::Partial(tail) = client
        .call(now, |tcp, env| {
            tcp.on_command(env, StreamCommand::Write(Chunk::unpaid(message.clone())))
        })
        .unwrap()
    else {
        panic!("bounded socket accepts only its capacity")
    };
    assert!(matches!(&tail,StreamCommand::Write(chunk) if chunk.len()==1));
    assert!(matches!(
        client
            .call(now, |tcp, env| tcp.on_command(env, tail))
            .unwrap(),
        Admit::Blocked(_)
    ));
    assert!(
        events(&mut client)
            .iter()
            .any(|event| matches!(event,StreamEvent::Written(n) if *n==size as u64))
    );
    exchange(&mut server, &mut client, &mut now);
    assert_eq!(bytes(&events(&mut server)), message[..size]);
}

#[test]
fn closing_in_syn_received_waits_for_the_fin_to_be_acknowledged() {
    let local = "10.0.0.1:49152".parse().unwrap();
    let peer = "10.0.0.2:80".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(0);
    let mut st = Fixture::connect(local, peer, Options::default().buffer(MIN_BUFFER), now);
    let first = egress(&mut st, now);
    let tcp = Header::parse_whole(&first[0]).unwrap().payload(&first[0]);
    let iss = u32::from_be_bytes(tcp[4..8].try_into().unwrap());
    st.receive(now, segment(peer, local, 7, 0, 2));
    assert_eq!(st.tcp.socket.state(), State::SynReceived);
    egress(&mut st, now);
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::End))
            .unwrap(),
        Admit::Taken
    ));
    assert_eq!(st.tcp.socket.state(), State::FinWait1);
    assert!(
        egress(&mut st, now)
            .iter()
            .all(|packet| Header::parse_whole(packet).unwrap().payload(packet)[13] & 1 == 0)
    );
    st.receive(now, segment(peer, local, 8, iss.wrapping_add(1), 16));
    assert_eq!(
        st.tcp.socket.state(),
        State::FinWait1,
        "only the SYN was acknowledged"
    );
    assert!(
        egress(&mut st, now).iter().any(|packet| {
            let tcp = Header::parse_whole(packet).unwrap().payload(packet);
            tcp[13] & 1 != 0
                && u32::from_be_bytes(tcp[4..8].try_into().unwrap()) == iss.wrapping_add(1)
        }),
        "the FIN follows the SYN"
    );
}

#[test]
fn retransmitted_fins_restart_time_wait_without_an_orphan_timeout() {
    let (mut st, local, peer, now, ack) = connected();
    assert!(matches!(
        st.call(now, |tcp, env| tcp.on_command(env, StreamCommand::End))
            .unwrap(),
        Admit::Taken
    ));
    egress(&mut st, now);
    st.receive(now, segment(peer, local, 101, ack.wrapping_add(1), 0x11));
    assert_eq!(st.tcp.socket.state(), State::TimeWait);
    egress(&mut st, now);
    for seconds in [239, 478, 717, 956, 1195, 1434, 1673] {
        let retry = now + smoltcp::time::Duration::from_secs(seconds);
        st.receive(retry, segment(peer, local, 101, ack.wrapping_add(1), 0x11));
        let sent = egress(&mut st, retry);
        assert_eq!(sent.len(), 1);
        let tcp = Header::parse_whole(&sent[0]).unwrap().payload(&sent[0]);
        assert_eq!(tcp[13], 0x10);
        assert_eq!(u32::from_be_bytes(tcp[8..12].try_into().unwrap()), 102);
        assert_eq!(st.tcp.socket.state(), State::TimeWait);
    }
    assert!(egress(&mut st, now + smoltcp::time::Duration::from_secs(1912)).is_empty());
    assert_eq!(st.tcp.socket.state(), State::TimeWait);
    assert!(egress(&mut st, now + smoltcp::time::Duration::from_secs(1913)).is_empty());
    assert_eq!(st.tcp.socket.state(), State::Closed);
}

#[test]
fn a_new_connection_without_an_mss_option_uses_the_default() {
    let local = "10.0.0.1:80".parse().unwrap();
    let first = "10.0.0.2:1000".parse().unwrap();
    let second = "10.0.0.3:2000".parse().unwrap();
    let now = smoltcp::time::Instant::from_millis(0);
    let mut old = Fixture::listen(local, first, Options::default().buffer(MIN_BUFFER));
    let mut syn = segment(first, local, 100, 0, 2).into_vec();
    syn[32] = 6 << 4;
    syn.extend_from_slice(&[2, 4, 0x05, 0xb4]);
    fix_lengths(&mut syn, 20, first.ip(), local.ip());
    old.receive(now, Packet::new(syn));
    egress(&mut old, now);
    old.receive(now, segment(first, local, 101, 0, 4));
    assert_eq!(old.tcp.socket.state(), State::Closed);
    let mut new = Fixture::listen(local, second, Options::default().buffer(MIN_BUFFER));
    established(&mut new, now, local, second);
    assert!(matches!(
        new.call(now, |tcp, env| tcp.on_command(
            env,
            StreamCommand::Write(Chunk::unpaid(vec![0x5a; 2000]))
        ))
        .unwrap(),
        Admit::Taken
    ));
    let largest = egress(&mut new, now)
        .iter()
        .map(|packet| {
            let tcp = Header::parse_whole(packet).unwrap().payload(packet);
            tcp.len() - usize::from(tcp[12] >> 4) * 4
        })
        .max()
        .unwrap();
    assert!(largest > 0);
    assert!(
        largest <= 536,
        "sent a {largest}-byte segment to a peer that offered no MSS"
    );
}

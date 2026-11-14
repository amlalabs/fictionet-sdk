//! Packet and stream regressions against the production TCP layer.
use super::super::{BUFFER, MIN_BUFFER, Options, TCP};
use super::*;
use crate::stdlib::layer::{Chunk, Observations, Timetable};
use crate::stdlib::network::ip::{set_header_checksum, transport_checksum};
use crate::stdlib::network::{Port, Protocol};
use crate::{Seed, lab};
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

#[test]
fn rejected_syn_acks_leave_handshake_bookkeeping_unchanged() {
    rejected_syn_acks(false);
}

#[test]
fn unsolicited_syn_acks_leave_established_bookkeeping_unchanged() {
    rejected_syn_acks(true);
}

#[test]
fn scaled_syn_ack_data_crossing_buffer_end() {
    scaled_syn_ack_buffer_end(false);
}

#[test]
fn scaled_syn_ack_data_past_buffer_end() {
    scaled_syn_ack_buffer_end(true);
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

#![allow(clippy::doc_markdown, clippy::cloned_ref_to_slice_refs)]
//! A test harness in the shape of smoltcp 0.14's socket tests (its
//! `socket::tcp::test` module): one socket in a set, segments sent to it
//! and taken from it as `Repr`s, smoltcp's `TcpRepr`. A segment goes into
//! the TCP layer as IP hands it up (`Takes::arrive`), and comes out as the
//! layer writes it for IP (`Layer::prepare`, `Layer::emit`), encoded and
//! decoded by `fictionet_proto_tcp::segment`.
//!
//! This end's ISS is the host's own (RFC 6528), not a value the tests
//! seat: the harness computes it the way the host does and moves this
//! end's sequence numbers by its distance from `LOCAL_SEQ`, so the tests
//! name them from `LOCAL_SEQ` as smoltcp's do.

use std::vec;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, LinkCast, Specific, Up, Upward,
};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{TcpReport, TcpRowReport};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, Summary, Timestamps};

use super::{Context, IpAddrs, Routes, SocketHandle, SocketSet};
use crate::socket::tcp::{Member, Socket, SocketBuffer};
use crate::time::Instant;
use crate::wire::{IpAddress, IpCidr, IpEndpoint, IpListenEndpoint, Ipv4Address};

pub const LOCAL_PORT: u16 = 80;
pub const REMOTE_PORT: u16 = 49500;
pub const LOCAL_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
pub const REMOTE_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
pub const OTHER_ADDR: Ipv4Address = Ipv4Address::new(192, 168, 1, 3);
pub const LOCAL_END: IpEndpoint = IpEndpoint {
    addr: IpAddress::Ipv4(LOCAL_ADDR),
    port: LOCAL_PORT,
};
pub const REMOTE_END: IpEndpoint = IpEndpoint {
    addr: IpAddress::Ipv4(REMOTE_ADDR),
    port: REMOTE_PORT,
};
pub const LISTEN_END: IpListenEndpoint = IpListenEndpoint {
    addr: None,
    port: LOCAL_PORT,
};
/// This end's ISS, as smoltcp's tests have it.
pub const LOCAL_SEQ: u32 = 10000;
/// The peer's ISS, smoltcp's `TcpSeqNumber(-10001)`.
pub const REMOTE_SEQ: u32 = 0u32.wrapping_sub(10001);
pub const BASE_MSS: u16 = 1460;

/// A segment's control, as smoltcp's `TcpControl`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    None,
    Psh,
    Syn,
    Fin,
    Rst,
}

/// A segment, as smoltcp's `TcpRepr`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repr {
    pub src_port: u16,
    pub dst_port: u16,
    pub control: Control,
    pub seq_number: u32,
    pub ack_number: Option<u32>,
    pub window_len: u16,
    pub window_scale: Option<u8>,
    pub max_seg_size: Option<u16>,
    pub sack_permitted: bool,
    pub timestamp: Option<(u32, u32)>,
    pub payload: Vec<u8>,
}

/// What the peer sends.
pub const SEND_TEMPL: Repr = Repr {
    src_port: REMOTE_PORT,
    dst_port: LOCAL_PORT,
    control: Control::None,
    seq_number: 0,
    ack_number: Some(0),
    window_len: 256,
    window_scale: None,
    max_seg_size: None,
    sack_permitted: false,
    timestamp: None,
    payload: Vec::new(),
};

/// What this end sends.
pub const RECV_TEMPL: Repr = Repr {
    src_port: LOCAL_PORT,
    dst_port: REMOTE_PORT,
    control: Control::None,
    seq_number: 0,
    ack_number: Some(0),
    window_len: 64,
    window_scale: None,
    max_seg_size: None,
    sack_permitted: false,
    timestamp: None,
    payload: Vec::new(),
};

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const PSH: u8 = 0x08;
const ACK: u8 = 0x10;

impl Repr {
    /// The segment's octets over `network`.
    pub fn encode(&self, network: &Network) -> Vec<u8> {
        let mut flags = match self.control {
            Control::None => 0,
            Control::Psh => PSH,
            Control::Syn => SYN,
            Control::Fin => FIN,
            Control::Rst => RST,
        };
        if self.ack_number.is_some() {
            flags |= ACK;
        }
        let mut options = Summary::absent();
        options.mss = self.max_seg_size;
        options.window_scale = self.window_scale;
        options.sack_permitted = if self.sack_permitted {
            Permitted::Yes
        } else {
            Permitted::No
        };
        options.timestamps = self
            .timestamp
            .map(|(value, echo)| Timestamps { value, echo });
        let outgoing = Outgoing {
            source_port: self.src_port,
            destination_port: self.dst_port,
            sequence: self.seq_number,
            acknowledgment: self.ack_number.unwrap_or(0),
            flags,
            window: self.window_len,
            urgent: 0,
            options,
        };
        let header = segment::encode(network, &outgoing, &self.payload).expect("encodes");
        let mut octets = header.bytes[..usize::from(header.len)].to_vec();
        octets.extend_from_slice(&self.payload);
        octets
    }

    /// The segment in `octets`, over `network`.
    pub fn decode(network: &Network, octets: &[u8]) -> Self {
        let d = segment::decode(network, octets).expect("decodes");
        let f = d.fields;
        let control = if f.flags & SYN != 0 {
            Control::Syn
        } else if f.flags & FIN != 0 {
            Control::Fin
        } else if f.flags & RST != 0 {
            Control::Rst
        } else if f.flags & PSH != 0 {
            Control::Psh
        } else {
            Control::None
        };
        Self {
            src_port: f.source_port,
            dst_port: f.destination_port,
            control,
            seq_number: f.sequence,
            ack_number: if f.flags & ACK != 0 {
                Some(f.acknowledgment)
            } else {
                None
            },
            window_len: f.window,
            window_scale: d.options.window_scale,
            max_seg_size: d.options.mss,
            sack_permitted: matches!(d.options.sack_permitted, Permitted::Yes),
            timestamp: d.options.timestamps.map(|t| (t.value, t.echo)),
            payload: octets[4 * usize::from(f.data_offset)..].to_vec(),
        }
    }
}

/// One TCP socket in a set, with the interface's context. The set holds
/// no other TCP socket, so the set's member stays pointed at this one: it
/// is pointed when the socket is made, and again on every `DerefMut`.
pub struct TestSocket {
    pub set: SocketSet<'static>,
    pub handle: SocketHandle,
    pub cx: Context,
    /// How far this end's ISS is from `LOCAL_SEQ`, once a SYN of this end
    /// went: it moves this end's sequence numbers in both directions.
    iss_shift: Option<u32>,
    /// The hop limit the last segment pulled asked IP for.
    pub last_hop_limit: Option<u8>,
}

impl core::ops::Deref for TestSocket {
    type Target = Member<'static>;
    fn deref(&self) -> &Member<'static> {
        self.set.tcp_member()
    }
}

impl core::ops::DerefMut for TestSocket {
    fn deref_mut(&mut self) -> &mut Member<'static> {
        self.set.get_mut::<Socket<'static>>(self.handle)
    }
}

/// The addresses of a segment from the peer to this end.
pub const fn inbound() -> Network {
    Network::V4 {
        source: REMOTE_ADDR.to_bits(),
        destination: LOCAL_ADDR.to_bits(),
    }
}

/// The addresses of a segment from this end to the peer.
pub const fn outbound() -> Network {
    Network::V4 {
        source: LOCAL_ADDR.to_bits(),
        destination: REMOTE_ADDR.to_bits(),
    }
}

impl TestSocket {
    /// The milliseconds of `time`.
    fn at(&mut self, time: u64) -> u64 {
        self.cx.now = Instant::from_millis(i64::try_from(time).unwrap_or(i64::MAX));
        time
    }

    /// Takes `repr` from the peer at `time` (ms), as IP hands it up.
    #[track_caller]
    pub fn send(&mut self, time: u64, repr: &Repr) {
        let now = self.at(time);
        let mut repr = repr.clone();
        repr.ack_number = repr
            .ack_number
            .map(|a| a.wrapping_add(self.iss_shift.unwrap_or(0)));
        let mut packet = vec![0u8; 20];
        packet[0] = 0x45;
        packet[9] = fictionet_layer_tcp::PROTOCOL;
        packet[12..16].copy_from_slice(&REMOTE_ADDR.octets());
        packet[16..20].copy_from_slice(&LOCAL_ADDR.octets());
        packet.extend_from_slice(&repr.encode(&inbound()));
        let d = Datagram {
            packet: &packet[..],
            endpoints: DatagramEndpoints::V4 {
                source: REMOTE_ADDR.to_bits(),
                destination: LOCAL_ADDR.to_bits(),
            },
            traffic_class: 0,
            delivery: DatagramDelivery::Unicast,
            source_class: DatagramSource::Unicast,
            start: 20,
            end: u32::try_from(packet.len()).unwrap_or(u32::MAX),
            specific: Specific::Destination,
            link: LinkCast::Unicast,
            reply_allowed: true,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        };
        let protocol = fictionet_layer_tcp::PROTOCOL;
        let mtu = self.cx.device_ip_mtu;
        self.set.with_tcp(|t| {
            t.set_device_mtu(mtu);
            let _ = Takes::arrive(t, now, Up::Upward(Upward::Transport { protocol, d }));
        });
    }

    /// Puts the socket on a device whose IP MTU is `mtu`: the MSS this end
    /// offers and the most it sends are read from it (RFC 9293 section
    /// 3.7.1), as a smaller device than the wire's would set them.
    pub const fn set_device_mtu(&mut self, mtu: u32) {
        self.cx.device_ip_mtu = mtu;
    }

    /// This end's ISS for a first SYN sent at `now` (ms), as the host
    /// chooses it: "ISN = M + F(localip, localport, remoteip, remoteport,
    /// secretkey)" (RFC 6528 section 3), M the clock that ticks every 4
    /// microseconds (250 a millisecond), F core's `isn_hash` keyed by the
    /// interface's key.
    pub fn iss_at(&self, now: u64) -> u32 {
        let offset = fictionet_core::endpoints::isn_hash(
            &self.cx.tcp_key,
            &Address::V4(LOCAL_ADDR.octets()),
            LOCAL_PORT,
            &Address::V4(REMOTE_ADDR.octets()),
            REMOTE_PORT,
        );
        #[allow(clippy::cast_possible_truncation, reason = "M is taken modulo 2^32")]
        let m = (now as u32).wrapping_mul(250);
        offset.wrapping_add(m)
    }

    /// A time (ms) at which a first SYN gets an ISS of `target` or of
    /// `target - 1` (M moves the ISS in steps of 250, so it reaches every
    /// value of the parity of `F`).
    pub fn time_for_iss(&self, target: u32) -> u64 {
        let offset = self.iss_at(0);
        let want = if (target ^ offset) & 1 == 0 {
            target
        } else {
            target.wrapping_sub(1)
        };
        let half = want.wrapping_sub(offset) >> 1;
        // 250 t = 2 (125 t): t = half / 125 modulo 2^31.
        let mut inverse: u32 = 125;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u32.wrapping_sub(125u32.wrapping_mul(inverse)));
        }
        let t = u64::from(half.wrapping_mul(inverse) & 0x7fff_ffff);
        assert_eq!(self.iss_at(t), want, "the ISS at the time found");
        t
    }

    /// The offset this end adds to its clock for `TSval` on the connection
    /// between `LOCAL_END` and `REMOTE_END` (RFC 7323 section 7.1): the
    /// keyed function of the four-tuple, as the host computes it.
    pub fn ts_offset(&self) -> u32 {
        fictionet_core::endpoints::ts_offset_hash(
            &self.cx.tcp_key,
            &Address::V4(LOCAL_ADDR.octets()),
            LOCAL_PORT,
            &Address::V4(REMOTE_ADDR.octets()),
            REMOTE_PORT,
        )
    }

    /// The next report the host holds for the socket's connection
    /// (`Takes::pull`), if any.
    pub fn take_report(&mut self) -> Option<TcpReport> {
        let at = self.handle.0;
        let now = self.cx.now.total_millis().unsigned_abs();
        match self.set.with_tcp(|t| Takes::pull(t, now)) {
            Pulled::Up(Notice::Report(TcpRowReport { name, report })) => {
                assert_eq!(name.row, at, "a report of another row");
                Some(report)
            }
            _ => None,
        }
    }

    /// When the TCP layer next has work (smoltcp's `poll_at`): 0 for now,
    /// `u64::MAX` for never.
    pub fn wake(&self) -> u64 {
        self.set.with_tcp_ref(|t| Layer::wake(t))
    }

    /// Whether a row takes `repr` from `source` to `destination` at
    /// `time` (ms): the segment is handed up, and a segment no row takes
    /// is answered with a reset (RFC 9293 section 3.10.7.1); a row that
    /// takes it answers with no reset.
    pub fn accepts_between(
        &mut self,
        time: u64,
        repr: &Repr,
        source: Ipv4Address,
        destination: Ipv4Address,
    ) -> bool {
        let now = self.at(time);
        let mut repr = repr.clone();
        repr.ack_number = repr
            .ack_number
            .map(|a| a.wrapping_add(self.iss_shift.unwrap_or(0)));
        let to_us = Network::V4 {
            source: source.to_bits(),
            destination: destination.to_bits(),
        };
        let mut packet = vec![0u8; 20];
        packet[0] = 0x45;
        packet[9] = fictionet_layer_tcp::PROTOCOL;
        packet[12..16].copy_from_slice(&source.octets());
        packet[16..20].copy_from_slice(&destination.octets());
        packet.extend_from_slice(&repr.encode(&to_us));
        let d = Datagram {
            packet: &packet[..],
            endpoints: DatagramEndpoints::V4 {
                source: source.to_bits(),
                destination: destination.to_bits(),
            },
            traffic_class: 0,
            delivery: DatagramDelivery::Unicast,
            source_class: DatagramSource::Unicast,
            start: 20,
            end: u32::try_from(packet.len()).unwrap_or(u32::MAX),
            specific: Specific::Destination,
            link: LinkCast::Unicast,
            reply_allowed: true,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
        };
        let protocol = fictionet_layer_tcp::PROTOCOL;
        self.set.with_tcp(|t| {
            let _ = Takes::arrive(t, now, Up::Upward(Upward::Transport { protocol, d }));
        });
        let back = Network::V4 {
            source: destination.to_bits(),
            destination: source.to_bits(),
        };
        let mut reset = false;
        let mut out = vec![0u8; 2048];
        while let Some(len) = self.set.with_tcp(|t| {
            let header = Layer::prepare(t, now)?;
            Layer::emit(t, now, &mut out[..header.len]);
            Some((header.len, header.requested.destination))
        }) {
            let (len, to) = len;
            if to == Address::V4(source.octets()) {
                let answer = Repr::decode(&back, &out[..len]);
                reset |= answer.control == Control::Rst
                    && (answer.src_port, answer.dst_port) == (repr.dst_port, repr.src_port);
            }
        }
        !reset
    }

    /// Whether a row of the layer takes `repr` from the peer at `time`
    /// (ms) (smoltcp's `accepts`), as [`TestSocket::accepts_between`].
    pub fn accepts(&mut self, time: u64, repr: &Repr) -> bool {
        self.accepts_between(time, repr, REMOTE_ADDR, LOCAL_ADDR)
    }

    /// The next segment this end sends at `time` (ms), if any.
    #[track_caller]
    pub fn pull(&mut self, time: u64) -> Option<Repr> {
        let now = self.at(time);
        let mut out = vec![0u8; 2048];
        let (len, hop_limit) = self.set.with_tcp(|t| {
            let header = Layer::prepare(t, now)?;
            assert_eq!(
                (header.requested.source, header.requested.destination),
                (
                    Address::V4(LOCAL_ADDR.octets()),
                    Address::V4(REMOTE_ADDR.octets())
                ),
                "addresses"
            );
            Layer::emit(t, now, &mut out[..header.len]);
            Some((header.len, header.requested.hop_limit))
        })?;
        self.last_hop_limit = hop_limit;
        let mut repr = Repr::decode(&outbound(), &out[..len]);
        // A SYN of a new connection (not one at the ISS of the last) has
        // the ISS the host chooses at `now`.
        let shift = self.iss_shift.unwrap_or(0);
        if repr.control == Control::Syn
            && (self.iss_shift.is_none() || repr.seq_number != LOCAL_SEQ.wrapping_add(shift))
        {
            self.iss_shift = Some(self.iss_at(now).wrapping_sub(LOCAL_SEQ));
        }
        repr.seq_number = repr.seq_number.wrapping_sub(self.iss_shift.unwrap_or(0));
        Some(repr)
    }

    /// An active OPEN as smoltcp's `connect`.
    pub fn connect<T, U>(
        &mut self,
        remote: T,
        local: U,
    ) -> Result<(), crate::socket::tcp::ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
    {
        let handle = self.handle;
        let socket = self.set.get_mut::<Socket<'static>>(handle);
        socket.connect(&mut self.cx, remote, local)
    }
}

/// smoltcp's `recv!`: each segment in turn, then nothing more. PSH is
/// quashed, as smoltcp's tests do.
#[track_caller]
pub fn recv(s: &mut TestSocket, time: u64, expected: &[Repr]) {
    for (i, e) in expected.iter().enumerate() {
        let got = s.pull(time).map(|mut r| {
            if r.control == Control::Psh {
                r.control = Control::None;
            }
            r
        });
        assert_eq!(got.as_ref(), Some(e), "segment {i} at {time} ms");
    }
    recv_nothing(s, time);
}

/// smoltcp's `recv!` of one segment, exact (PSH kept), without checking
/// that nothing follows.
#[track_caller]
pub fn recv_exact(s: &mut TestSocket, time: u64, expected: &Repr) {
    assert_eq!(s.pull(time).as_ref(), Some(expected), "at {time} ms");
}

/// smoltcp's `recv_nothing!`.
#[track_caller]
pub fn recv_nothing(s: &mut TestSocket, time: u64) {
    let got = s.pull(time);
    assert_eq!(got, None, "nothing should go at {time} ms");
}

/// A context at time zero with this end's address.
pub fn context() -> Context {
    let mut addrs = IpAddrs::new();
    addrs
        .push(IpCidr::new(IpAddress::Ipv4(LOCAL_ADDR), 24))
        .expect("room");
    Context {
        now: Instant::from_millis(0),
        device_ip_mtu: 0,
        addrs,
        routes: Routes::default(),
        tcp_key: [0; 32],
        cookie_key: None,
        ports: fictionet_core::Stream::new([2; 32]),
        due: false,
    }
}

/// A closed socket on buffers of `tx_len` and `rx_len` octets, the delayed
/// ACK off, as smoltcp's `socket_with_buffer_sizes`.
pub fn socket_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    let rx = SocketBuffer::new(vec![0; rx_len]);
    let tx = SocketBuffer::new(vec![0; tx_len]);
    let mut socket = Socket::new(rx, tx);
    socket.set_ack_delay(None);
    let mut set = SocketSet::new(vec![]);
    let handle = set.add(socket);
    let cx = context();
    // The host takes the interface's key, as at an interface's first poll
    // (`Interface::sync_sockets_slow`), so the socket's row is seated and
    // its calls are the host's from the start.
    set.tcp_member_at(handle).key(cx.tcp_key, cx.cookie_key);
    TestSocket {
        set,
        handle,
        cx,
        iss_shift: None,
        last_hop_limit: None,
    }
}

/// A closed socket on 64-octet buffers.
pub fn socket() -> TestSocket {
    socket_with_buffer_sizes(64, 64)
}

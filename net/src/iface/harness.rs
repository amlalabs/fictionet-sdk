#![allow(clippy::doc_markdown, clippy::cloned_ref_to_slice_refs)]
//! A test harness in the shape of smoltcp 0.14's socket tests (its
//! `socket::tcp::test` module): one socket in a set, segments sent to it
//! and taken from it as `Repr`s, smoltcp's `TcpRepr`. A segment goes into
//! the TCP layer as IP hands it up (`Tcp::take`), and comes out as the
//! layer writes it for IP (`Tcp::pull`), encoded and decoded by
//! `fictionet_proto_tcp::segment`.

use std::vec;
use std::vec::Vec;

use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, Summary, Timestamps};

use super::{Context, IpAddrs, Routes, SocketHandle, SocketSet};
use crate::socket::tcp::{Socket, SocketBuffer};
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
    pub sack: Vec<segment::SackBlock>,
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
    sack: Vec::new(),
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
    sack: Vec::new(),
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
        options.sack_len = u8::try_from(self.sack.len()).expect("SACK block count");
        options
            .sack
            .get_mut(..self.sack.len())
            .expect("SACK blocks fit")
            .copy_from_slice(&self.sack);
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
            sack: d.options.sack[..usize::from(d.options.sack_len)].to_vec(),
            timestamp: d.options.timestamps.map(|t| (t.value, t.echo)),
            payload: octets[4 * usize::from(f.data_offset)..].to_vec(),
        }
    }
}

/// One TCP socket in a set, with the interface's context.
pub struct TestSocket {
    pub set: SocketSet<'static>,
    pub handle: SocketHandle,
    pub cx: Context,
}

impl core::ops::Deref for TestSocket {
    type Target = Socket<'static>;
    fn deref(&self) -> &Socket<'static> {
        self.set.get(self.handle)
    }
}

impl core::ops::DerefMut for TestSocket {
    fn deref_mut(&mut self) -> &mut Socket<'static> {
        self.set.get_mut(self.handle)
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
        let octets = repr.encode(&inbound());
        let _ = self
            .set
            .with_tcp(|t| t.take(&inbound(), &octets, fictionet_layer_tcp::Syns::Taken, now));
        // A SYN taken in LISTEN: this end's ISS fixed before the SYN,ACK
        // goes, as smoltcp's tests have it.
        let conn = &self.set.get::<Socket<'static>>(self.handle).conn;
        if conn.syn_unsent() {
            self.fix_iss();
        }
    }

    /// When the TCP layer next has work (smoltcp's `poll_at`): 0 for now,
    /// `u64::MAX` for never.
    pub fn wake(&self) -> u64 {
        self.set.with_tcp_ref(|t| t.earliest())
    }

    /// Whether a row takes a segment from `source` to `destination`.
    pub fn accepts_between(
        &self,
        repr: &Repr,
        source: Ipv4Address,
        destination: Ipv4Address,
    ) -> bool {
        let ends = fictionet_layer_tcp::Ends {
            network: Network::V4 {
                source: destination.to_bits(),
                destination: source.to_bits(),
            },
            local_port: repr.dst_port,
            remote_port: repr.src_port,
        };
        self.set.with_tcp_ref(|t| t.find(&ends).is_some())
    }

    /// Whether a row of the layer takes `repr` (smoltcp's `accepts`).
    pub fn accepts(&self, repr: &Repr) -> bool {
        let ends = fictionet_layer_tcp::Ends {
            network: outbound(),
            local_port: repr.dst_port,
            remote_port: repr.src_port,
        };
        self.set.with_tcp_ref(|t| t.find(&ends).is_some())
    }

    /// The next segment this end sends at `time` (ms), if any.
    #[track_caller]
    pub fn pull(&mut self, time: u64) -> Option<Repr> {
        let now = self.at(time);
        let mut out = vec![0u8; 2048];
        let (len, network) = self.set.with_tcp(|t| t.pull(&mut out, now))?;
        assert_eq!(network, outbound(), "addresses");
        Some(Repr::decode(&network, &out[..len]))
    }

    /// Fixes this end's ISS at `LOCAL_SEQ` after an active open, before
    /// the SYN goes (smoltcp's tests draw it as 10000).
    pub fn fix_iss(&mut self) {
        self.fix_iss_at(LOCAL_SEQ);
    }

    /// Fixes this end's ISS at `iss` after an active open, before the SYN
    /// goes.
    pub fn fix_iss_at(&mut self, iss: u32) {
        let conn = &mut self.set.get_mut::<Socket<'static>>(self.handle).conn;
        conn.seat_iss(iss);
    }

    /// An active OPEN as smoltcp's `connect`, with this end's ISS fixed.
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
        let r = socket.connect(&mut self.cx, remote, local);
        if r.is_ok() {
            self.fix_iss();
        }
        r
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
        cookie_key: [6; 32],
        ports: fictionet_core::Stream::new([2; 32]),
        due: false,
        #[cfg(feature = "socket-dns")]
        dns_stream: fictionet_core::Stream::new([5; 32]),
        #[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
        dhcp_stream: fictionet_core::Stream::new([4; 32]),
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
    TestSocket {
        set,
        handle,
        cx: context(),
    }
}

/// A closed socket on 64-octet buffers.
pub fn socket() -> TestSocket {
    socket_with_buffer_sizes(64, 64)
}

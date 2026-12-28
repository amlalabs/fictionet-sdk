//! Shared harness of the row tests:
//! two hosts A (port 10000) and B (port 80) joined by hand, segment
//! rewriting (ACK number, flags, text) with the checksum fixed, and
//! snapshots of one row's fields for before/after comparisons.
#![allow(clippy::pedantic, clippy::nursery)]

pub mod two_hosts;

use fictionet_core::layer::Rows;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpSetting,
};
use fictionet_layer_tcp::{
    Algorithm, Arenas, Bound, Config, Conn, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Sack,
    Stamps, State, Syns, Tcp, addresses_of, flight_runs_for, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

pub struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

pub type Host = Tcp<Heap>;

pub const A: u32 = 0x0a00_0001;
pub const B: u32 = 0x0a00_0002;
pub const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
pub const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};
pub const F_FIN: u8 = 0x01;
pub const F_SYN: u8 = 0x02;
pub const F_RST: u8 = 0x04;
pub const F_PSH: u8 = 0x08;
pub const F_ACK: u8 = 0x10;
pub const F_URG: u8 = 0x20;
pub const F_ECE: u8 = 0x40;
pub const F_CWR: u8 = 0x80;

pub fn made(bytes: usize, seed: u32) -> Host {
    made_with(1, bytes, seed, Some(flight_runs_for(bytes)))
}

/// A host whose rows keep no table of the packets in flight.
pub fn made_rows(connections: usize, bytes: usize, seed: u32) -> Host {
    made_with(connections, bytes, seed, None)
}

fn made_with(connections: usize, bytes: usize, seed: u32, flight_runs: Option<usize>) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            let rx = vec![0; need.receive_bytes];
            let tx = vec![0; need.send_bytes];
            let early = vec![Run::EMPTY; need.early];
            let sacked = vec![Run::EMPTY; need.runs];
            match flight_runs {
                Some(runs) => {
                    Conn::closed_with_flight(rx, tx, early, sacked, vec![Run::EMPTY; runs])
                }
                None => Conn::closed(rx, tx, early, sacked),
            }
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

/// Options of a pair: Timestamps, ECN, SACK (both ends offer or neither
/// does: SACK-permitted is struck from both SYNs on the wire when off), and
/// each end's congestion control.
#[derive(Clone, Copy, Debug)]
pub struct Opts {
    pub ts: bool,
    pub ecn: bool,
    pub sack: bool,
    pub cubic_a: bool,
    pub cubic_b: bool,
    pub bytes: usize,
}

impl Opts {
    pub const PLAIN: Self = Self {
        ts: false,
        ecn: false,
        sack: true,
        cubic_a: false,
        cubic_b: false,
        bytes: 65536,
    };

    /// Every combination of Timestamps, ECN and SACK, Reno and CUBIC on B.
    pub fn all() -> Vec<Self> {
        let mut v = Vec::new();
        for ts in [false, true] {
            for ecn in [false, true] {
                for sack in [false, true] {
                    for cubic_b in [false, true] {
                        v.push(Self {
                            ts,
                            ecn,
                            sack,
                            cubic_a: false,
                            cubic_b,
                            bytes: 65536,
                        });
                    }
                }
            }
        }
        v
    }
}

/// The TCP checksum of `seg` over the pseudo header of `net`, the checksum
/// field read as zero.
pub fn checksum(net: &Network, seg: &[u8]) -> u16 {
    let (s, d) = match *net {
        Network::V4 {
            source,
            destination,
        } => (source, destination),
        _ => panic!("v4 only"),
    };
    let mut sum: u32 = 0;
    for w in [
        s >> 16,
        s & 0xffff,
        d >> 16,
        d & 0xffff,
        6,
        seg.len() as u32,
    ] {
        sum += w;
    }
    for (i, pair) in seg.chunks(2).enumerate() {
        let (hi, lo) = if i == 8 {
            (0, 0)
        } else {
            (pair[0] as u32, pair.get(1).copied().unwrap_or(0) as u32)
        };
        sum += (hi << 8) | lo;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

pub fn fix(net: &Network, seg: &mut [u8]) {
    let sum = checksum(net, seg);
    seg[16..18].copy_from_slice(&sum.to_be_bytes());
}

pub fn word(seg: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([seg[at], seg[at + 1], seg[at + 2], seg[at + 3]])
}

pub fn seq_of(seg: &[u8]) -> u32 {
    word(seg, 4)
}

pub fn ack_of(seg: &[u8]) -> u32 {
    word(seg, 8)
}

pub fn flags_of(seg: &[u8]) -> u8 {
    seg[13]
}

pub fn header_len(seg: &[u8]) -> usize {
    (seg[12] >> 4) as usize * 4
}

pub fn text_len(seg: &[u8]) -> usize {
    seg.len() - header_len(seg)
}

/// `seg` with its ACK number set to `ack` (wire form).
pub fn with_ack(net: &Network, seg: &[u8], ack: u32) -> Vec<u8> {
    let mut s = seg.to_vec();
    s[8..12].copy_from_slice(&ack.to_be_bytes());
    fix(net, &mut s);
    s
}

/// `seg` with flags `set` added and `clear` removed.
pub fn with_flags(net: &Network, seg: &[u8], set: u8, clear: u8) -> Vec<u8> {
    let mut s = seg.to_vec();
    s[13] = (s[13] | set) & !clear;
    fix(net, &mut s);
    s
}

/// `seg`'s header with sequence number `seq`, flags as `seg` less FIN, and
/// `text` as its text.
pub fn text_at(net: &Network, seg: &[u8], seq: u32, text: &[u8]) -> Vec<u8> {
    let off = header_len(seg);
    let mut s = seg[..off].to_vec();
    s[4..8].copy_from_slice(&seq.to_be_bytes());
    s[13] &= !F_FIN;
    s.extend_from_slice(text);
    fix(net, &mut s);
    s
}

/// `seg`'s header alone (no text, no FIN), at its own sequence number.
pub fn bare(net: &Network, seg: &[u8]) -> Vec<u8> {
    text_at(net, seg, seq_of(seg), &[])
}

/// A SYN with SACK-permitted (kind 4) struck out: its two octets become
/// NOPs.
pub fn strip_sack_permitted(net: &Network, seg: &[u8]) -> Vec<u8> {
    let mut s = seg.to_vec();
    let end = header_len(&s);
    let mut i = 20;
    while i < end {
        match s[i] {
            0 => break,
            1 => i += 1,
            4 => {
                s[i] = 1;
                s[i + 1] = 1;
                i += 2;
            }
            _ => {
                let l = s[i + 1].max(2) as usize;
                i += l;
            }
        }
    }
    fix(net, &mut s);
    s
}

pub fn drain(h: &mut Host, now: u64) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, _)) = pull(h, &mut out, now) {
        got.push(out[..n].to_vec());
    }
    got
}

/// Moves segments both ways until neither host owes one; SYNs lose
/// SACK-permitted when `sack` is off.
pub fn settle_with(a: &mut Host, b: &mut Host, now: u64, sack: bool) {
    settle_on(a, b, now, sack, &A_TO_B, &B_TO_A);
}

/// `settle_with` with A's segments on `a_to_b` and B's on `b_to_a`.
pub fn settle_on(
    a: &mut Host,
    b: &mut Host,
    now: u64,
    sack: bool,
    a_to_b: &Network,
    b_to_a: &Network,
) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let mut moved = false;
        while let Some(w) = pull(a, &mut out, now) {
            let mut s = out[..w.0].to_vec();
            if !sack && flags_of(&s) & F_SYN != 0 {
                s = strip_sack_permitted(a_to_b, &s);
            }
            let _ = b.take(a_to_b, &s, Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = pull(b, &mut out, now) {
            let mut s = out[..w.0].to_vec();
            if !sack && flags_of(&s) & F_SYN != 0 {
                s = strip_sack_permitted(b_to_a, &s);
            }
            let _ = a.take(b_to_a, &s, Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
    panic!("no quiet point");
}

pub fn settle(a: &mut Host, b: &mut Host, now: u64) {
    settle_with(a, b, now, true);
}

/// A (active) and B (passive) ESTABLISHED with `o`'s options, at time 1.
pub fn pair(o: Opts, seed: u32) -> (Host, Host) {
    pair_on(o, seed, A_TO_B, B_TO_A)
}

/// `pair` with A's segments on `a_to_b` and B's on `b_to_a`.
pub fn pair_on(o: Opts, seed: u32, a_to_b: Network, b_to_a: Network) -> (Host, Host) {
    let mut a = made(o.bytes, seed);
    let mut b = made(o.bytes, seed.wrapping_mul(7).wrapping_add(900_000));
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(o.ts);
    b.rows[0].set_ecn(o.ecn);
    if o.cubic_b {
        b.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    let ends = Ends {
        network: a_to_b,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(o.ts);
    a.rows[0].set_ecn(o.ecn);
    if o.cubic_a {
        a.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    settle_on(&mut a, &mut b, 1, o.sack, &a_to_b, &b_to_a);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    for h in [&a, &b] {
        let g = &h.rows[0].incarnation.agreed;
        assert_eq!(
            matches!(g.stamps, Stamps::On),
            o.ts,
            "Timestamps agreed as asked"
        );
        assert_eq!(matches!(g.ecn, Ecn::On), o.ecn, "ECN agreed as asked");
        assert_eq!(matches!(g.sack, Sack::On), o.sack, "SACK agreed as asked");
    }
    if o.cubic_b {
        b.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    if o.cubic_a {
        a.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    a.rows[0].set_nagle(false);
    b.rows[0].set_nagle(false);
    (a, b)
}

/// The segment with the header `out` and the text `payload` on `net`.
pub fn bytes_of(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

/// A pure ACK from `from_b` side: a segment on `net` from the row of `h`
/// (its ports, RCV.NXT as SEQ) acknowledging `ack`, window `window`.
pub fn pure_ack(net: &Network, h: &Host, ack: u64, window: u16, flags: u8) -> Vec<u8> {
    let r = &h.rows[0].incarnation;
    let out = Outgoing {
        source_port: r.ends.local_port,
        destination_port: r.ends.remote_port,
        sequence: wire(r.send.next),
        acknowledgment: wire(ack),
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    };
    bytes_of(net, &out, &[])
}

/// What a test compares of one row.
#[derive(Clone, Copy)]
pub struct Snap {
    pub inc: fictionet_layer_tcp::Incarnation,
    pub reports: fictionet_layer_tcp::Reports,
    pub owes: bool,
    pub now: u64,
    pub early_len: usize,
    pub send_len: usize,
    pub sacked_len: usize,
    pub rto: u128,
    pub srtt: Option<u64>,
}

pub fn snap(h: &Host) -> Snap {
    snap_row(&h.rows[0])
}

pub fn snap_row(c: &Conn<Vec<u8>, Vec<Run>>) -> Snap {
    Snap {
        inc: c.incarnation,
        reports: c.reports,
        owes: c.owes,
        now: c.now,
        early_len: c.early.len,
        send_len: c.send_buffer.len,
        sacked_len: c.sacked.len,
        rto: c.incarnation.rtt.rto(),
        srtt: c.incarnation.rtt.smoothed_rtt(),
    }
}

/// The received octets a row holds, in order.
pub fn received<M: Memory>(h: &Tcp<M>) -> Vec<u8> {
    let Some(row) = h.rows.row(0) else {
        panic!("no row at 0");
    };
    let r = &row.recv_buffer;
    let storage = r.storage.as_ref();
    let cap = storage.len();
    (0..r.len).map(|i| storage[(r.start + i) % cap]).collect()
}

/// `f` run on `h` as on a device of IP MTU `mtu` (`Tcp::set_device_mtu`),
/// then `h` given back its own device MTU.
pub fn on_device<M: Memory, R>(h: &mut Tcp<M>, mtu: u32, f: impl FnOnce(&mut Tcp<M>) -> R) -> R {
    let own = h.device_mtu;
    h.set_device_mtu(mtu);
    let r = f(h);
    h.set_device_mtu(own);
    r
}

/// The OPENs the tests make, as host calls (`Tcp::host_call`), at the
/// clock `now` (a passive OPEN at the host's own clock).
pub trait Opens {
    /// An active OPEN of the row at `at` to `ends`.
    fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<TcpName, TcpError>;
    /// As [`Opens::connect`], the row opened on a device whose IP MTU `mtu`
    /// sets this end's MSS ([`on_device`]).
    fn connect_on_device(
        &mut self,
        at: usize,
        ends: Ends,
        now: u64,
        mtu: u32,
    ) -> Result<TcpName, TcpError>;
    /// A passive OPEN of the row at `at` on `port`, for connections to `bound`.
    fn listen(&mut self, at: usize, port: u16, bound: Bound) -> Result<TcpName, TcpError>;
}

impl<M: Memory> Opens for Tcp<M> {
    fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<TcpName, TcpError> {
        self.connect_on_device(at, ends, now, 0)
    }

    fn connect_on_device(
        &mut self,
        at: usize,
        ends: Ends,
        now: u64,
        mtu: u32,
    ) -> Result<TcpName, TcpError> {
        let (local_address, remote_address) = addresses_of(&ends.network);
        named(on_device(self, mtu, |h| {
            h.host_call(
                now,
                TcpHostCall::OpenActive {
                    row: at,
                    local_address,
                    local_port: ends.local_port,
                    remote_address,
                    remote_port: ends.remote_port,
                },
            )
        }))
    }

    fn listen(&mut self, at: usize, port: u16, bound: Bound) -> Result<TcpName, TcpError> {
        let bound = match bound {
            Bound::Any => TcpBound::Any,
            Bound::V4(a) => TcpBound::V4(a),
            Bound::V6(a) => TcpBound::V6(a),
        };
        let now = self.clock;
        named(self.host_call(
            now,
            TcpHostCall::OpenPassive {
                row: at,
                local_port: port,
                bound,
            },
        ))
    }
}

fn named(answer: TcpHostAnswer) -> Result<TcpName, TcpError> {
    match answer {
        TcpHostAnswer::Named(n) => Ok(n),
        TcpHostAnswer::Refused(e) => Err(e),
        a => panic!("an OPEN answered {a:?}"),
    }
}

/// SEND of `data` the way a caller makes it in place: writes it at the
/// start of the send room, then `Conn::send_written_urgent`. When the
/// room is smaller nothing is written and the SEND is refused.
pub trait SendData {
    /// Writes `data` into the send room and sends it, with the URGENT flag.
    fn send_data(
        &mut self,
        data: &[u8],
        urgent: bool,
    ) -> Result<(), fictionet_layer_tcp::CallError>;
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> SendData for Conn<B, E> {
    fn send_data(
        &mut self,
        data: &[u8],
        urgent: bool,
    ) -> Result<(), fictionet_layer_tcp::CallError> {
        let (first, second) = self.send_buffer.free_runs_mut().unwrap_or_default();
        if data.len() <= first.len() + second.len() {
            let a = first.len().min(data.len());
            first[..a].copy_from_slice(&data[..a]);
            second[..data.len() - a].copy_from_slice(&data[a..]);
        }
        self.send_written_urgent(data.len(), urgent)
    }
}

/// The next segment `host` owes at `now`, chosen and kept for `emit`
/// (`Layer::prepare`): its length and the addresses it goes with.
pub fn prepare<M: Memory>(host: &mut Tcp<M>, now: u64) -> Option<(usize, Network)> {
    let header = fictionet_core::layer::Layer::prepare(host, now)?;
    let network = match (header.requested.source, header.requested.destination) {
        (fictionet_core::Address::V4(s), fictionet_core::Address::V4(d)) => Network::V4 {
            source: u32::from_be_bytes(s),
            destination: u32::from_be_bytes(d),
        },
        (fictionet_core::Address::V6(s), fictionet_core::Address::V6(d)) => Network::V6 {
            source: u128::from_be_bytes(s),
            destination: u128::from_be_bytes(d),
        },
        _ => panic!("a SEND across families"),
    };
    Some((header.len, network))
}

/// The next segment `host` sends at `now`, written into the front of `out`
/// through the network side, as IP takes it (`Layer::prepare`, then
/// `Layer::emit`): its length and the addresses it goes with.
pub fn pull<M: Memory>(host: &mut Tcp<M>, out: &mut [u8], now: u64) -> Option<(usize, Network)> {
    let (len, network) = prepare(host, now)?;
    assert!(out.len() >= len, "a segment longer than the buffer");
    fictionet_core::layer::Layer::emit(host, now, &mut out[..len]);
    Some((len, network))
}

/// SEND of as much of `data` as the send room of the row at `row` holds,
/// the way a user makes it: written at the start of the room
/// (`Tcp::send_room`), then the `SendWritten` host call, made at the row's
/// own clock. Answers how many octets were sent, or the error the call was
/// refused with.
pub fn row_send<M: Memory>(
    host: &mut Tcp<M>,
    row: usize,
    data: &[u8],
) -> Result<usize, fictionet_layer_tcp::CallError> {
    let Some(conn) = host.rows.row(row) else {
        return Err(fictionet_layer_tcp::CallError::ConnectionDoesNotExist);
    };
    let (now, name) = (
        conn.now,
        TcpName {
            row,
            generation: conn.generation,
        },
    );
    let count = match host.send_room(name) {
        Some((first, second)) => {
            let a = first.len().min(data.len());
            first[..a].copy_from_slice(&data[..a]);
            let b = second.len().min(data.len() - a);
            second[..b].copy_from_slice(&data[a..a + b]);
            a + b
        }
        None => 0,
    };
    match host.host_call(
        now,
        TcpHostCall::SendWritten {
            name,
            count,
            urgent: false,
        },
    ) {
        TcpHostAnswer::Taken => Ok(count),
        TcpHostAnswer::Refused(e) => Err(call_error_of(e)),
        a => panic!("a SEND answered {a:?}"),
    }
}

/// The name of the connection the row at `row` holds now, and its clock.
fn row_name<M: Memory>(host: &Tcp<M>, row: usize) -> (u64, TcpName) {
    match host.rows.row(row) {
        Some(conn) => (
            conn.now,
            TcpName {
                row,
                generation: conn.generation,
            },
        ),
        None => panic!("no row at {row}"),
    }
}

/// SEND of `count` octets the user already wrote at the start of the send
/// room of the row at `row`: the `SendWritten` host call, at the row's own
/// clock.
pub fn row_send_written<M: Memory>(
    host: &mut Tcp<M>,
    row: usize,
    count: usize,
) -> Result<(), fictionet_layer_tcp::CallError> {
    let (now, name) = row_name(host, row);
    let urgent = false;
    match host.host_call(
        now,
        TcpHostCall::SendWritten {
            name,
            count,
            urgent,
        },
    ) {
        TcpHostAnswer::Taken => Ok(()),
        TcpHostAnswer::Refused(e) => Err(call_error_of(e)),
        a => panic!("a SEND answered {a:?}"),
    }
}

/// RECEIVE of `count` ready octets of the row at `row`, read in place: the
/// `ReceiveRead` host call, at the row's own clock. Every octet asked for
/// must be ready.
pub fn row_receive<M: Memory>(
    host: &mut Tcp<M>,
    row: usize,
    count: usize,
) -> Result<(), fictionet_layer_tcp::CallError> {
    let (now, name) = row_name(host, row);
    match host.host_call(now, TcpHostCall::ReceiveRead { name, count }) {
        TcpHostAnswer::Received(n) => {
            assert_eq!(n, count, "a RECEIVE of more than is ready");
            Ok(())
        }
        TcpHostAnswer::Refused(e) => Err(call_error_of(e)),
        a => panic!("a RECEIVE answered {a:?}"),
    }
}

/// The setting `setting` made on the connection the row at `row` holds: the
/// `Set` host call, at the row's own clock.
pub fn row_set<M: Memory>(host: &mut Tcp<M>, row: usize, setting: TcpSetting) {
    let (now, name) = row_name(host, row);
    let answer = host.host_call(now, TcpHostCall::Set { name, setting });
    assert_eq!(answer, TcpHostAnswer::Taken, "the setting {setting:?}");
}

/// The call error a host call's refusal names.
pub const fn call_error_of(e: TcpError) -> fictionet_layer_tcp::CallError {
    use fictionet_layer_tcp::CallError;
    match e {
        TcpError::ConnectionDoesNotExist => CallError::ConnectionDoesNotExist,
        TcpError::ConnectionClosing => CallError::ConnectionClosing,
        TcpError::ConnectionAlreadyExists => CallError::ConnectionAlreadyExists,
        TcpError::RemoteSocketUnspecified => CallError::RemoteSocketUnspecified,
        TcpError::InvalidRemote => CallError::InvalidRemote,
        TcpError::ConnectionIllegal => panic!("only an active OPEN can refuse the local port"),
        TcpError::InsufficientResources => CallError::InsufficientResources,
        TcpError::ConnectionReset => CallError::ConnectionReset,
        TcpError::ConnectionRefused => CallError::ConnectionRefused,
        TcpError::ConnectionTimedOut => CallError::ConnectionTimedOut,
        TcpError::PortInUse => CallError::PortInUse,
    }
}

/// Pulls every report the host owes the user, as a user does between its
/// calls; an OPEN on a row whose report is still owed is refused.
pub fn drain_reports<M: Memory>(h: &mut Tcp<M>) {
    while let fictionet_core::layer::Pulled::Up(_) = h.pull_report() {}
}

/// An ICMP error `message` about the segment the row at `row` sent with
/// sequence number `seq`, handed up the way IP hands it (`Takes::arrive` of
/// an `Upward::Error`) at the host's own clock: an ICMPv6 message for an
/// IPv6 row, quoting the row's addresses, ports and `seq` (the quoted IPv4
/// header's Total Length zero). What it did to the connection:
/// `Effect::Abort` when it closed the opening connection (back to CLOSED, or
/// LISTEN for a passive one), else `Effect::Kept`.
pub fn icmp_error<M: Memory>(
    host: &mut Tcp<M>,
    row: usize,
    message: fictionet_interface_datagrams::IcmpMessage,
    seq: u32,
) -> fictionet_layer_tcp::Effect {
    use fictionet_interface_datagrams::{Up, Upward};
    let Some(conn) = host.rows.row(row) else {
        panic!("no row at {row}");
    };
    let before = conn.incarnation.state;
    let ends = conn.incarnation.ends;
    let mut packet = vec![message.kind, message.code, 0, 0];
    packet.extend_from_slice(&message.rest);
    match ends.network {
        Network::V4 {
            source,
            destination,
        } => {
            let mut header = [0u8; 20];
            header[0] = 0x45;
            header[9] = 6;
            header[12..16].copy_from_slice(&source.to_be_bytes());
            header[16..20].copy_from_slice(&destination.to_be_bytes());
            packet.extend_from_slice(&header);
        }
        Network::V6 {
            source,
            destination,
        } => {
            let mut header = [0u8; 40];
            header[0] = 0x60;
            header[6] = 6;
            header[8..24].copy_from_slice(&source.to_be_bytes());
            header[24..40].copy_from_slice(&destination.to_be_bytes());
            packet.extend_from_slice(&header);
        }
    }
    let upper = packet.len() as u32;
    packet.extend_from_slice(&ends.local_port.to_be_bytes());
    packet.extend_from_slice(&ends.remote_port.to_be_bytes());
    packet.extend_from_slice(&seq.to_be_bytes());
    let e = quoted_error(&packet[..], 0, upper, packet.len() as u32, 6);
    let now = host.clock;
    let _ = fictionet_core::layer::Takes::arrive(
        host,
        now,
        Up::Upward(Upward::Error { protocol: 6, e }),
    );
    let after = host.rows.row(row).map(|c| c.incarnation.state);
    if after != Some(before) && matches!(after, Some(State::Closed | State::Listen)) {
        fictionet_layer_tcp::Effect::Abort
    } else {
        fictionet_layer_tcp::Effect::Kept
    }
}

/// Runs the timers due at `now` the way the network side runs them: the
/// host chooses the next segment it owes (`Layer::prepare`), ticking every
/// row it passes whose deadline has come, and keeps it for a later `emit`.
pub trait FireTimers {
    /// The host's timers due at `now`, fired.
    fn fire_timers(&mut self, now: u64);
}

impl<M: Memory> FireTimers for Tcp<M> {
    fn fire_timers(&mut self, now: u64) {
        let _ = prepare(self, now);
    }
}

/// Whether a row of `host` owed IP negative advice (RFC 9293 section 3.8.3
/// (b)), as the IP layer would take it: the first such row's advice is
/// taken (its mark cleared), so a later expiry owes fresh advice. The
/// network side hands no advice down (IP has no `ADVISE_DELIVPROB` input),
/// so the test reads and clears the row's mark itself.
pub fn take_advice<M: Memory>(host: &mut Tcp<M>) -> bool {
    let count = host.rows.count();
    for at in 0..count {
        if let Some(row) = host.rows.row_mut(at)
            && row.incarnation.retrans.negative_advice_owed
        {
            row.incarnation.retrans.negative_advice_owed = false;
            return true;
        }
    }
    host.advice_owed = false;
    false
}

pub fn endpoints(p: &[u8]) -> fictionet_interface_datagrams::DatagramEndpoints {
    use fictionet_interface_datagrams::DatagramEndpoints;
    if p[0] >> 4 == 6 {
        DatagramEndpoints::V6 {
            source: u128::from_be_bytes(p[8..24].try_into().unwrap()),
            destination: u128::from_be_bytes(p[24..40].try_into().unwrap()),
        }
    } else {
        DatagramEndpoints::V4 {
            source: u32::from_be_bytes(p[12..16].try_into().unwrap()),
            destination: u32::from_be_bytes(p[16..20].try_into().unwrap()),
        }
    }
}

pub fn quoted_error(
    packet: &[u8],
    start: u32,
    upper: u32,
    end: u32,
    protocol: u8,
) -> fictionet_interface_datagrams::Errored<&[u8]> {
    use fictionet_interface_datagrams::{Errored, IcmpMessage, Specific};
    let original = &packet[start as usize + 8..upper as usize];
    let quoted_endpoints = endpoints(original);
    Errored {
        packet,
        start,
        upper,
        end,
        protocol,
        control_endpoints: if start == 0 {
            quoted_endpoints
        } else {
            endpoints(packet)
        },
        quoted_endpoints,
        quoted_ip_len: if original[0] >> 4 == 6 {
            0
        } else {
            u16::from_be_bytes([original[2], original[3]])
        },
        quoted_header_len: original.len() as u16,
        icmp: IcmpMessage::read_fields(packet, start as usize),
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    }
}

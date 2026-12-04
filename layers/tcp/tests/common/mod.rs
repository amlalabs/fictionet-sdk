//! Shared harness of the row tests:
//! two hosts A (port 10000) and B (port 80) joined by hand, segment
//! rewriting (ACK number, flags, text) with the checksum fixed, and
//! snapshots of one row's fields for before/after comparisons.
#![allow(dead_code, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::{TcpBound, TcpError, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    Algorithm, Arenas, Bound, Config, Conn, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Sack,
    Stamps, State, Syns, Tcp, addresses_of, layout, runs_for, wire,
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
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.runs],
                vec![Run::EMPTY; need.runs],
            )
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
    while let Some((n, _)) = h.pull(&mut out, now) {
        got.push(out[..n].to_vec());
    }
    got
}

/// Moves segments both ways until neither host owes one; SYNs lose
/// SACK-permitted when `sack` is off.
pub fn settle_with(a: &mut Host, b: &mut Host, now: u64, sack: bool) {
    let mut out = vec![0u8; 70000];
    for _ in 0..10_000 {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let mut s = out[..w.0].to_vec();
            if !sack && flags_of(&s) & F_SYN != 0 {
                s = strip_sack_permitted(&A_TO_B, &s);
            }
            let _ = b.take(&A_TO_B, &s, Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let mut s = out[..w.0].to_vec();
            if !sack && flags_of(&s) & F_SYN != 0 {
                s = strip_sack_permitted(&B_TO_A, &s);
            }
            let _ = a.take(&B_TO_A, &s, Syns::Taken, now);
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
    let mut a = made(o.bytes, seed);
    let mut b = made(o.bytes, seed.wrapping_mul(7).wrapping_add(900_000));
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(o.ts);
    b.rows[0].set_ecn(o.ecn);
    if o.cubic_b {
        b.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(o.ts);
    a.rows[0].set_ecn(o.ecn);
    if o.cubic_a {
        a.rows[0].set_congestion_control(Algorithm::Cubic);
    }
    settle_with(&mut a, &mut b, 1, o.sack);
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
    let header = segment::encode(net, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// What a test compares of one row.
#[derive(Clone, Copy)]
pub struct Snap {
    pub inc: fictionet_layer_tcp::Incarnation,
    pub reports: fictionet_layer_tcp::Reports,
    pub owes: bool,
    pub now: u64,
    pub early_len: usize,
    pub early_dropped: u64,
    pub recv_len: usize,
    pub recv_start: usize,
    pub send_len: usize,
    pub sacked_len: usize,
    pub rto: u128,
    pub srtt: Option<u64>,
}

pub fn snap(h: &Host) -> Snap {
    let c = &h.rows[0];
    Snap {
        inc: c.incarnation,
        reports: c.reports,
        owes: c.owes,
        now: c.now,
        early_len: c.early.len,
        early_dropped: c.early.dropped,
        recv_len: c.recv_buffer.len,
        recv_start: c.recv_buffer.start,
        send_len: c.send_buffer.len,
        sacked_len: c.sacked.len,
        rto: c.incarnation.rtt.rto(),
        srtt: c.incarnation.rtt.smoothed_rtt(),
    }
}

/// The received octets a row holds, in order.
pub fn received(h: &Host) -> Vec<u8> {
    let r = &h.rows[0].recv_buffer;
    let cap = r.storage.len();
    (0..r.len).map(|i| r.storage[(r.start + i) % cap]).collect()
}

/// The OPENs the tests make, as host calls (`Tcp::host_call`), at the
/// clock `now` (a passive OPEN at the host's own clock).
pub trait Opens {
    /// An active OPEN of the row at `at` to `ends`.
    fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<TcpName, TcpError>;
    /// A passive OPEN of the row at `at` on `port`, for connections to `bound`.
    fn listen(&mut self, at: usize, port: u16, bound: Bound) -> Result<TcpName, TcpError>;
}

impl<M: Memory> Opens for Tcp<M> {
    fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<TcpName, TcpError> {
        let (local_address, remote_address) = addresses_of(&ends.network);
        named(self.host_call(
            now,
            TcpHostCall::OpenActive {
                row: at,
                local_address,
                local_port: ends.local_port,
                remote_address,
                remote_port: ends.remote_port,
            },
        ))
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

/// Pulls every report the host owes the user, as a user does between its
/// calls; an OPEN on a row whose report is still owed is refused.
pub fn drain_reports<M: Memory>(h: &mut Tcp<M>) {
    while let fictionet_core::layer::Pulled::Up(_) = h.pull_report() {}
}

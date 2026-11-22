#![no_std]
//! TCP as one layer of Fictionet's fused stack (RFC 9293, with RFC 7323's
//! window scaling and timestamps, RFC 6298's retransmission timer, RFC
//! 5681's congestion control and RFC 5961's checks).
//!
//! The layer is every connection of one host. A row holds one connection,
//! or waits in LISTEN on a port, or is CLOSED; the rows and their buffers
//! are the caller's memory, given once. A segment from IP is decoded once
//! where it lies (`fictionet_proto_tcp::segment::decode`, proved against
//! `rfc/tcp`), matched to its row, and the rules of section 3.10.7 run on
//! its fields and the row's. A pull writes one segment into the caller's
//! packet, its text copied from the send buffer and summed into the
//! checksum in one pass. The user's calls read and write the buffers in
//! place.

mod arrive;
mod assemble;
mod congestion;
mod conn;
mod icmp;
mod output;
mod ring;
mod seq;
mod user;

pub use arrive::{ACK, FIN, PSH, RST, Reply, SYN, Seg, URG, acceptable, has, seg_of};
pub use assemble::{Early, RUNS};
pub use congestion::{Congestion, Recovery};
pub use conn::{Agreed, Conn, Ends, Fin, MSL_MS, Nagle, Opened, Stamps, State, Timers};
pub use icmp::{Effect, MTU_MIN_V4, MTU_MIN_V6};
pub use output::{Built, Plan, Planned, shift_for};
pub use ring::Ring;
pub use seq::reached;
pub use seq::{CYCLE, FAR, lift_seq, wire};
pub use user::CallError;

use core::marker::PhantomData;

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::layer::{Arrival, Header, Layer, NoUnit};
use fictionet_interface_datagrams::{Datagram, Errored, IpSend, PortUnreachable, Up, Upward};
use fictionet_interface_streams::{Call, Notice};

/// What IP hands TCP: a datagram or an ICMP error, its octets beside it.
pub type FromIp = Up<Datagram<()>, Errored<()>>;

/// TCP's SEND to IP, the segment written in place behind IP's header.
pub type ToIp = IpSend<(), ()>;

/// What TCP tells the layer above of a stream (`interfaces/streams`): the
/// octets ready where they sit, its reports, a refused call. The rows'
/// calls carry it today; nothing goes up through the trait.
pub type ToUser = Notice<(), CallError>;

/// A call on a stream from the layer above (`interfaces/streams`, RFC 9293
/// 3.9.1): SEND and RECEIVE of octets written and read in place, CLOSE,
/// ABORT. The rows take them as calls today.
pub type FromUser = Call<()>;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

/// A reset the host owes for a segment no connection took.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Owed {
    /// The ends, as a segment this host sends reads them.
    pub ends: Ends,
    /// The reset's sequence number.
    pub seq: u32,
    /// Its acknowledgment number; zero without the ACK bit.
    pub ack: u32,
    /// Its control bits: RST, or RST and ACK.
    pub flags: u8,
}

/// How many resets the host holds for sending at once. One more is not
/// sent, as if lost (RFC 9293 section 3.10.7.1 makes no promise of
/// delivery).
pub const OWED_MAX: usize = 4;

/// What became of a segment from IP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arrived {
    /// Not a segment `rfc/tcp` decodes: dropped.
    Dropped,
    /// Taken by the row at this index.
    Row(usize),
    /// For no row: answered by the CLOSED rules.
    Closed,
}

/// The segment `prepare` chose: a reset the host owes, or a row's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prepared {
    /// None.
    Nothing,
    /// The first reset owed.
    Reset,
    /// The segment of the row at this index, built in the host's `built`.
    Row(usize),
}

/// The host: its rows, and the resets it owes.
pub struct Tcp<B, R> {
    /// The rows.
    pub rows: R,
    /// The rows' buffers' type.
    pub buffers: PhantomData<B>,
    /// The resets owed, `owed_len` from `owed_start` round.
    pub owed: [Owed; OWED_MAX],
    /// Where the first owed lies.
    pub owed_start: usize,
    /// How many.
    pub owed_len: usize,
    /// The next ISS (RFC 9293 section 3.4.1): a clock-driven counter the
    /// caller seeds from its entropy, moved on by each connection.
    pub iss: u32,
    /// The row a pull looks at first.
    pub turn: usize,
    /// What `prepare` chose.
    pub prepared: Prepared,
    /// The row's segment `prepare` chose, built, kept in place for `emit`
    /// to write.
    pub built: Built,
}

/// The ends of a segment that arrived over `network` (remote source),
/// with its ports, seen from this host.
#[must_use]
pub const fn ends_of(network: &Network, source_port: u16, destination_port: u16) -> Ends {
    let local = match network {
        Network::V4 {
            source,
            destination,
        } => Network::V4 {
            source: *destination,
            destination: *source,
        },
        Network::V6 {
            source,
            destination,
        } => Network::V6 {
            source: *destination,
            destination: *source,
        },
    };
    Ends {
        network: local,
        local_port: destination_port,
        remote_port: source_port,
    }
}

/// Whether two ends are the same pair of sockets.
#[must_use]
pub const fn same_ends(a: &Ends, b: &Ends) -> bool {
    if (a.local_port != b.local_port) | (a.remote_port != b.remote_port) {
        return false;
    }
    match (a.network, b.network) {
        (
            Network::V4 {
                source: s1,
                destination: d1,
            },
            Network::V4 {
                source: s2,
                destination: d2,
            },
        ) => (s1 == s2) & (d1 == d2),
        (
            Network::V6 {
                source: s1,
                destination: d1,
            },
            Network::V6 {
                source: s2,
                destination: d2,
            },
        ) => (s1 == s2) & (d1 == d2),
        _ => false,
    }
}

/// The ISS step between connections: RFC 9293 section 3.4.1's clock ticks
/// every 4 microseconds, 250 per millisecond.
const ISS_PER_MS: u32 = 250;

/// The addresses of an IP header as TCP's pseudo-header reads them; `None`
/// when the two are of different families.
#[must_use]
pub const fn network_of(source: Address, destination: Address) -> Option<Network> {
    match (source, destination) {
        (Address::V4(s), Address::V4(d)) => Some(Network::V4 {
            source: u32::from_be_bytes(s),
            destination: u32::from_be_bytes(d),
        }),
        (Address::V6(s), Address::V6(d)) => Some(Network::V6 {
            source: u128::from_be_bytes(s),
            destination: u128::from_be_bytes(d),
        }),
        _ => None,
    }
}

/// The SEND of a segment over `network` (RFC 1122 3.4; RFC 9293 3.9.2):
/// its addresses and protocol, the default TOS and hop limit, DF clear,
/// no options.
#[must_use]
pub const fn send_of(network: &Network) -> ToIp {
    let (source, destination) = match *network {
        Network::V4 {
            source,
            destination,
        } => (Address::v4(source), Address::v4(destination)),
        Network::V6 {
            source,
            destination,
        } => (Address::v6(source), Address::v6(destination)),
    };
    IpSend {
        source,
        destination,
        protocol: PROTOCOL,
        tos: 0,
        hop_limit: None,
        dont_fragment: false,
        options: (),
        payload: (),
        receiver_limit: None,
        initializing: false,
    }
}

/// A reset owed for nothing.
const NO_RESET: Owed = Owed {
    ends: Ends {
        network: Network::V4 {
            source: 0,
            destination: 0,
        },
        local_port: 0,
        remote_port: 0,
    },
    seq: 0,
    ack: 0,
    flags: 0,
};

/// TCP's protocol number.
pub const PROTOCOL: u8 = 6;

impl<B: AsRef<[u8]> + AsMut<[u8]>, R: Rows<Conn<B>>> Tcp<B, R> {
    /// A host on `rows`, its first ISS `seed`.
    pub const fn new(rows: R, seed: u32) -> Self {
        Self {
            rows,
            buffers: PhantomData,
            owed: [NO_RESET; OWED_MAX],
            owed_start: 0,
            owed_len: 0,
            iss: seed,
            turn: 0,
            prepared: Prepared::Nothing,
            built: Built::NONE,
        }
    }

    /// An ISS for a connection opened at `now`.
    pub const fn next_iss(&mut self, now: u64) -> u32 {
        let iss = self.iss.wrapping_add((now as u32).wrapping_mul(ISS_PER_MS));
        self.iss = self.iss.wrapping_add(64_000);
        iss
    }

    /// The row whose connection the segment with `ends` belongs to: a
    /// synchronizing or synchronized row with those ends, or else a row in
    /// LISTEN on the local port.
    #[must_use]
    pub fn find(&self, ends: &Ends) -> Option<usize> {
        let count = self.rows.count();
        let mut listener = count;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                match matches_row(row, ends) {
                    Match::Connection => return Some(at),
                    Match::Listener => {
                        if listener == count {
                            listener = at;
                        }
                    }
                    Match::No => {}
                }
            }
            at += 1;
        }
        if listener < count {
            Some(listener)
        } else {
            None
        }
    }

    /// The row holding the connection with `ends`, synchronizing or
    /// synchronized; a listener does not count.
    #[must_use]
    pub fn connection(&self, ends: &Ends) -> Option<usize> {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && matches!(matches_row(row, ends), Match::Connection)
            {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// An ICMP error `e` about a segment this host sent, read in `packet`,
    /// the packet it came in: for the connection that sent it (RFC 1122
    /// section 4.2.3.9: "TCP MUST act on an ICMP error message passed up
    /// from the IP layer, directing it to the connection that created the
    /// error"), found by the quoted header's addresses and the quoted
    /// segment's ports. The quote must hold the ports and the sequence
    /// number (RFC 792 quotes eight octets).
    #[cold]
    #[inline(never)]
    pub fn report(&mut self, e: &Errored<()>, packet: &[u8]) {
        let quoted = e.quoted_in(packet);
        if quoted.len() < 8 {
            return;
        }
        let (source, destination) = e.original_ends_in(packet);
        let Some(network) = network_of(source, destination) else {
            return;
        };
        let ends = Ends {
            network,
            local_port: (u16::from(quoted[0]) << 8) | u16::from(quoted[1]),
            remote_port: (u16::from(quoted[2]) << 8) | u16::from(quoted[3]),
        };
        let quoted_seq = (u32::from(quoted[4]) << 24)
            | (u32::from(quoted[5]) << 16)
            | (u32::from(quoted[6]) << 8)
            | u32::from(quoted[7]);
        let Some(at) = self.connection(&ends) else {
            return;
        };
        let message = e.message_in(packet);
        let v6 = e.ipv6_in(packet);
        let effect = match self.rows.row_mut(at) {
            Some(row) => row.icmp_error(message, v6, quoted_seq),
            None => Effect::Kept,
        };
        if matches!(effect, Effect::Abort) {
            self.abort(at);
        }
    }

    /// Queues a reset for `ends`, unless the queue is full.
    const fn owe(&mut self, ends: Ends, reply: Reply) {
        if self.owed_len == OWED_MAX {
            return;
        }
        let owed = match reply {
            Reply::None => return,
            Reply::Reset(seq) => Owed {
                ends,
                seq,
                ack: 0,
                flags: RST,
            },
            Reply::ResetAck(ack) => Owed {
                ends,
                seq: 0,
                ack,
                flags: RST | ACK,
            },
        };
        self.owed[(self.owed_start + self.owed_len) % OWED_MAX] = owed;
        self.owed_len += 1;
    }

    /// A segment's octets `bytes` from IP, over `network` (the peer's
    /// address the source), at `now`.
    pub fn take(&mut self, network: &Network, bytes: &[u8], now: u64) -> Arrived {
        let Ok(decoded) = segment::decode(network, bytes) else {
            return Arrived::Dropped;
        };
        let seg = seg_of(&decoded, bytes.len());
        let ends = ends_of(
            network,
            decoded.fields.source_port,
            decoded.fields.destination_port,
        );
        let Some(at) = self.find(&ends) else {
            self.owe(ends, arrive::reset_for(&seg));
            return Arrived::Closed;
        };
        let iss = self.next_iss(now);
        let reply = match self.rows.row_mut(at) {
            Some(row) => arrive_row(row, &decoded, &seg, bytes, ends, iss, now),
            None => Reply::None,
        };
        self.owe(ends, reply);
        Arrived::Row(at)
    }

    /// The next segment owed at `now`, chosen and kept for `emit`: a reset
    /// the host owes, else a row's, each row in turn. Its length and
    /// addresses.
    pub fn choose(&mut self, now: u64) -> Option<(usize, Network)> {
        if self.owed_len > 0 {
            self.prepared = Prepared::Reset;
            return Some((segment::FIXED_LEN, self.owed[self.owed_start].ends.network));
        }
        let count = self.rows.count();
        let mut at = if self.turn < count { self.turn } else { 0 };
        let mut seen = 0;
        while seen < count {
            if let Some(chosen) = self.offer(at, now) {
                return Some(chosen);
            }
            seen += 1;
            at += 1;
            if at == count {
                at = 0;
            }
        }
        self.prepared = Prepared::Nothing;
        None
    }

    /// The segment the row at `at` owes at `now`, if any, chosen and kept
    /// for `emit`: its length and addresses. A row found to owe none is
    /// marked so, and passed over until something makes it owe one.
    fn offer(&mut self, at: usize, now: u64) -> Option<(usize, Network)> {
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        if reached(row.timers.wake, now) {
            row.tick(now);
        }
        if !row.owes {
            return None;
        }
        let plan = match row.plan() {
            Planned::Segment(plan) => plan,
            Planned::Held => {
                row.owes = false;
                row.hold(now);
                return None;
            }
            Planned::Nothing => {
                row.owes = false;
                return None;
            }
        };
        if now > row.now {
            row.now = now;
        }
        let Some(built) = row.build(&plan) else {
            return None;
        };
        self.built = built;
        self.prepared = Prepared::Row(at);
        Some((built.length(), row.ends.network))
    }

    /// Chooses the next segment and writes it into the start of `out`.
    /// Its length and addresses, or `None` when nothing is owed or `out` is
    /// too short.
    pub fn pull(&mut self, out: &mut [u8], now: u64) -> Option<(usize, Network)> {
        let Some((len, network)) = self.choose(now) else {
            return None;
        };
        if out.len() < len {
            self.prepared = Prepared::Nothing;
            return None;
        }
        self.write_chosen(now, &mut out[..len]);
        Some((len, network))
    }

    /// Writes the segment `choose` chose into `out`, as long as it said,
    /// and records that it went.
    pub fn write_chosen(&mut self, now: u64, out: &mut [u8]) {
        match self.prepared {
            Prepared::Reset => self.write_reset(out),
            Prepared::Row(row) => {
                if let Some(conn) = self.rows.row_mut(row)
                    && conn.write(&self.built, out)
                {
                    conn.sent(&self.built.plan, now);
                }
                self.turn = row;
            }
            Prepared::Nothing => {}
        }
        self.prepared = Prepared::Nothing;
    }

    /// Writes the first reset owed into `out`, twenty octets.
    fn write_reset(&mut self, out: &mut [u8]) {
        let owed = self.owed[self.owed_start];
        self.owed_start = (self.owed_start + 1) % OWED_MAX;
        self.owed_len -= 1;
        let outgoing = Outgoing {
            source_port: owed.ends.local_port,
            destination_port: owed.ends.remote_port,
            sequence: owed.seq,
            acknowledgment: owed.ack,
            flags: owed.flags,
            window: 0,
            urgent: 0,
            options: Summary::absent(),
        };
        let _ = segment::write(&owed.ends.network, &outgoing, &[], segment::FIXED_LEN, out);
    }

    /// The earliest moment the host has work with no new input: now, when
    /// a segment is owed; else the earliest deadline of its rows.
    #[must_use]
    pub fn earliest(&self) -> u64 {
        if self.owed_len > 0 {
            return 0;
        }
        let count = self.rows.count();
        let mut wake = FAR;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at) {
                if row.owes && matches!(row.plan(), Planned::Segment(_)) {
                    return 0;
                }
                if row.timers.wake < wake {
                    wake = row.timers.wake;
                }
            }
            at += 1;
        }
        wake
    }

    /// Opens the row at `at` actively to `ends` at `now`.
    ///
    /// # Errors
    ///
    /// `State` when the row is not CLOSED or there is no such row.
    pub fn connect(&mut self, at: usize, ends: Ends, now: u64) -> Result<(), CallError> {
        let iss = self.next_iss(now);
        match self.rows.row_mut(at) {
            Some(row) => row.open_active(ends, iss, now),
            None => Err(CallError::State),
        }
    }

    /// Aborts the row at `at`, owing its reset where one is sent.
    pub fn abort(&mut self, at: usize) {
        let Some(row) = self.rows.row_mut(at) else {
            return;
        };
        let ends = row.ends;
        if let Some(seq) = row.abort() {
            self.owe(ends, Reply::Reset(seq));
        }
    }

    /// Runs every row's timers due at `now`.
    pub fn tick(&mut self, now: u64) {
        let count = self.rows.count();
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row_mut(at)
                && reached(row.timers.wake, now)
            {
                row.tick(now);
            }
            at += 1;
        }
    }
}

/// How a row stands to a segment's ends.
enum Match {
    /// The row is that connection.
    Connection,
    /// The row listens on the local port.
    Listener,
    /// Neither.
    No,
}

/// How `row` stands to a segment with `ends`.
const fn matches_row<B>(row: &Conn<B>, ends: &Ends) -> Match {
    let state = row.state;
    if matches!(state, State::Listen) {
        if row.ends.local_port == ends.local_port {
            return Match::Listener;
        }
        return Match::No;
    }
    if matches!(state, State::Closed) {
        return Match::No;
    }
    if same_ends(&row.ends, ends) {
        Match::Connection
    } else {
        Match::No
    }
}

/// The segment for `row`, by its state.
fn arrive_row<B: AsRef<[u8]> + AsMut<[u8]>>(
    row: &mut Conn<B>,
    decoded: &segment::Decoded,
    seg: &Seg,
    bytes: &[u8],
    ends: Ends,
    iss: u32,
    now: u64,
) -> Reply {
    row.tick(now);
    match row.state {
        State::Listen => listen(row, decoded, seg, ends, iss, now),
        State::SynSent => {
            let shift = row.agreed.receive_shift;
            row.arrive_syn_sent(decoded, seg, shift)
        }
        State::Closed => arrive::reset_for(seg),
        _ => row.arrive_open(seg, bytes),
    }
}

/// A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an
/// ACK answered with a reset, a SYN taken.
fn listen<B: AsRef<[u8]> + AsMut<[u8]>>(
    row: &mut Conn<B>,
    decoded: &segment::Decoded,
    seg: &Seg,
    ends: Ends,
    iss: u32,
    now: u64,
) -> Reply {
    if has(seg.flags, RST) {
        return Reply::None;
    }
    if has(seg.flags, ACK) {
        return Reply::Reset(seg.ack);
    }
    if has(seg.flags, SYN) {
        row.accept_syn(decoded, seg, ends, iss, now);
    }
    Reply::None
}

/// TCP as a layer over IP: it takes segments with their datagram's
/// addresses and keeps what they carry; it sends its segments down with
/// the addresses to send them with. It is the top of the chain: its user
/// calls go to its rows.
impl<B: AsRef<[u8]> + AsMut<[u8]>, R: Rows<Conn<B>>> Layer for Tcp<B, R> {
    type Below = FromIp;
    type Above = ToUser;
    type Request = NoUnit;
    type Requested = ToIp;
    type Refusal = PortUnreachable<()>;
    type UpperRefusal = CallError;

    /// A datagram from IP: the segment it carries, read where it lies in
    /// the packet, over the addresses of its header; or an ICMP error, for
    /// the connection it reports on.
    #[inline]
    fn arrive(
        &mut self,
        now: u64,
        below: &FromIp,
        octets: &[u8],
    ) -> Arrival<ToUser, PortUnreachable<()>> {
        match below {
            Up::Upward(Upward::Transport { d, .. }) => {
                let (source, destination) = d.ends_in(octets);
                if let Some(network) = network_of(source, destination) {
                    let _ = self.take(&network, d.bytes_in(octets), now);
                }
            }
            Up::Upward(Upward::Error { e, .. }) => self.report(e, octets),
            _ => {}
        }
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _below: &FromIp, _octets: &[u8], _why: CallError) {}

    fn held(&self) -> &[u8] {
        &[]
    }

    fn refused_held(&mut self, _now: u64, _why: CallError) {}

    fn release(&mut self) {}

    fn header(&self, _request: &NoUnit) -> Option<Header<ToIp>> {
        None
    }

    fn want(&mut self, _now: u64, _request: &NoUnit) {}

    #[inline]
    fn prepare(&mut self, now: u64) -> Option<Header<ToIp>> {
        match self.choose(now) {
            Some((len, network)) => Some(Header {
                len,
                requested: send_of(&network),
            }),
            None => None,
        }
    }

    #[inline]
    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.write_chosen(now, out);
    }

    fn wrap(&mut self, _now: u64, _request: &NoUnit, _out: &mut [u8]) {}

    fn wake(&self) -> u64 {
        self.earliest()
    }
}

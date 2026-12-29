//! One end of a connection as its user and IP see it: row 0 of a host.

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpSetting, TcpState,
};
use fictionet_layer_tcp::{Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Run, Tcp};
use fictionet_proto_tcp::segment::{self, Network};
use fictionet_proto_tcp::tcp::flags::{ACK, FIN};

use crate::wire;

/// The port of the end that opens the connection.
pub const LOCAL_PORT: u16 = 10_000;
/// The port of the end that listens.
pub const PEER_PORT: u16 = 80;

/// Memory of a fixed size, no heap.
pub struct Fixed<const BYTES: usize, const RUNS: usize>;

impl<const BYTES: usize, const RUNS: usize> Memory for Fixed<BYTES, RUNS> {
    type Buffer = [u8; BYTES];
    type Runs = [Run; RUNS];
    type Rows = [Conn<[u8; BYTES], [Run; RUNS]>; 1];
    type Owed = [Owed; RESETS];
}

/// A host of one connection in memory of a fixed size.
pub fn fixed<const BYTES: usize, const RUNS: usize>(seed: u8) -> Tcp<Fixed<BYTES, RUNS>> {
    let config = Config {
        connections: 1,
        receive_bytes: BYTES,
        send_bytes: BYTES,
        runs: RUNS,
        early_runs: RUNS,
        resets: RESETS,
    };
    let arenas = Arenas {
        rows: [Conn::closed(
            [0; BYTES],
            [0; BYTES],
            [Run::EMPTY; RUNS],
            [Run::EMPTY; RUNS],
        )],
        owed: [NO_RESET; RESETS],
    };
    Tcp::new(&config, arenas, [seed; 32]).expect("the arenas fit the layout")
}

/// A segment on the wire, behind its IP header.
#[derive(Clone, Debug)]
pub struct Sent {
    packet: Vec<u8>,
    start: usize,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    /// How many octets of text it has.
    pub text: usize,
    /// The type of service of its datagram.
    pub tos: u8,
    /// Its Timestamps option's `TSval`.
    pub stamp: Option<u32>,
}

impl Sent {
    fn read(packet: &[u8], start: usize) -> Self {
        let network = match packet[0] >> 4 {
            6 => Network::V6 {
                source: u128::from_be_bytes(packet[8..24].try_into().expect("16 octets")),
                destination: u128::from_be_bytes(packet[24..40].try_into().expect("16 octets")),
            },
            _ => Network::V4 {
                source: u32::from_be_bytes(packet[12..16].try_into().expect("4 octets")),
                destination: u32::from_be_bytes(packet[16..20].try_into().expect("4 octets")),
            },
        };
        let bytes = &packet[start..];
        let decoded = segment::decode(&network, bytes).expect("the segment decodes");
        let fields = decoded.fields;
        Self {
            packet: packet.to_vec(),
            start,
            seq: fields.sequence,
            ack: fields.acknowledgment,
            flags: fields.flags,
            window: fields.window,
            text: bytes.len() - 4 * usize::from(fields.data_offset),
            tos: if packet[0] >> 4 == 6 {
                (packet[0] << 4) | (packet[1] >> 4)
            } else {
                packet[1]
            },
            stamp: decoded.options.timestamps.map(|t| t.value),
        }
    }

    pub const fn is_fin(&self) -> bool {
        self.flags & FIN != 0
    }

    /// The sequence number after its last.
    pub const fn end(&self) -> u32 {
        let fin = if self.is_fin() { 1 } else { 0 };
        self.seq.wrapping_add(self.text as u32).wrapping_add(fin)
    }

    /// Whether it is the probe of a closed window: empty, one before
    /// `una`, with the ACK flag only.
    pub const fn is_probe(&self, una: u32) -> bool {
        self.seq == una.wrapping_sub(1) && self.text == 0 && self.flags == ACK
    }
}

/// A host and its one connection.
pub struct End<M: Memory> {
    host: Tcp<M>,
    name: TcpName,
    /// The time it was last asked for a segment, and how often at that time.
    asked: (u64, u32),
}

impl<M: Memory> End<M> {
    fn open(mut host: Tcp<M>, now: u64, call: TcpHostCall) -> Self {
        let TcpHostAnswer::Named(name) = host.host_call(now, call) else {
            panic!("OPEN refused");
        };
        Self {
            host,
            name,
            asked: (now, 0),
        }
    }

    /// A passive OPEN in the row of a connection that is gone and whose
    /// user has heard why.
    pub fn listens_again(mut self, now: u64) -> Self {
        assert_eq!(self.reports(now), [TcpReport::Aborted]);
        assert!(self.host.settle(0));
        Self::listens(self.host, now)
    }

    /// An active OPEN from `local` to `peer`.
    pub fn connects(host: Tcp<M>, now: u64, local: Address, peer: Address) -> Self {
        let call = TcpHostCall::OpenActive {
            row: 0,
            local_address: local,
            local_port: LOCAL_PORT,
            remote_address: peer,
            remote_port: PEER_PORT,
        };
        Self::open(host, now, call)
    }

    /// A passive OPEN.
    pub fn listens(host: Tcp<M>, now: u64) -> Self {
        let call = TcpHostCall::OpenPassive {
            row: 0,
            local_port: PEER_PORT,
            bound: TcpBound::Any,
        };
        Self::open(host, now, call)
    }

    pub fn set(&mut self, now: u64, setting: TcpSetting) {
        let name = self.name;
        let answer = self.host.host_call(now, TcpHostCall::Set { name, setting });
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// STATUS at `now`.
    pub fn is_asked_for_status(&mut self, now: u64) {
        let name = self.name;
        let answer = self.host.host_call(now, TcpHostCall::Status { name });
        assert!(matches!(answer, TcpHostAnswer::Status(_)), "{answer:?}");
    }

    /// SEND of all of `data`, at the time of the last ask for a segment.
    pub fn send(&mut self, data: &[u8]) {
        assert_eq!(
            self.host.write_send_at(self.asked.0, 0, data),
            Ok(data.len())
        );
    }

    /// RECEIVE of everything that waits, at the time of the last ask.
    pub fn read(&mut self) -> Vec<u8> {
        let mut data = vec![0; self.unread()];
        let (count, _) = self
            .host
            .read_recv_at(self.asked.0, 0, &mut data)
            .expect("open");
        assert_eq!(count, data.len());
        data
    }

    pub fn close(&mut self, now: u64) {
        assert_eq!(self.host.close_at(now, 0), Some(Ok(())));
    }

    /// The connection's state, none once it is gone.
    pub fn state(&self) -> Option<TcpState> {
        self.host.row_state(0)
    }

    /// How many octets wait for the user.
    pub fn unread(&self) -> usize {
        self.host.row_unread(0)
    }

    /// How many octets of SEND the peer has not acknowledged.
    pub fn queued(&self) -> usize {
        self.host.status(self.name).expect("open").queued
    }

    /// When the host next wants to be asked for a segment.
    pub fn wake(&self) -> u64 {
        Layer::wake(&self.host)
    }

    /// The next segment the host sends at `now`. A host that always has one
    /// more, or always asks to be called again now, fails the test and does
    /// not hang it.
    pub fn sends_next(&mut self, now: u64) -> Option<Sent> {
        let (last, times) = self.asked;
        self.asked = (now, if last == now { times + 1 } else { 0 });
        assert!(
            self.asked.1 < wire::ENDLESS,
            "no end of segments or calls at {now}"
        );
        let mut packet = vec![0; 70_000];
        let (len, start) = wire::out(&mut self.host, now, &mut packet)?;
        Some(Sent::read(&packet[..len], start))
    }

    /// Every segment the host sends at `now`.
    pub fn sends(&mut self, now: u64) -> Vec<Sent> {
        std::iter::from_fn(|| self.sends_next(now)).collect()
    }

    pub fn takes(&mut self, now: u64, segment: &Sent) {
        self.takes_packet(now, &segment.packet, segment.start);
    }

    /// A packet whose segment starts at `start` arrives.
    pub fn takes_packet(&mut self, now: u64, packet: &[u8], start: usize) {
        wire::into(&mut self.host, now, packet, start);
    }

    /// The layer below is asked for the next segment and answers
    /// `Sending::Later`.
    pub fn puts_off(&mut self, now: u64) {
        assert!(Layer::prepare(&mut self.host, now).is_some());
        Layer::deferred(&mut self.host, now);
    }

    /// The next segment is too large for the layer below, which carries
    /// `limit` octets of TCP header and text.
    pub fn is_too_large(&mut self, now: u64, limit: u32) {
        assert!(Layer::prepare(&mut self.host, now).is_some());
        Layer::unsent(&mut self.host, now, SendRefusal::TooLarge(limit));
    }

    /// The layer below has no route for the next segment. Whether there was one.
    pub fn has_no_route(&mut self, now: u64) -> bool {
        let offered = Layer::prepare(&mut self.host, now).is_some();
        if offered {
            Layer::unsent(&mut self.host, now, SendRefusal::NoRoute);
        }
        offered
    }

    /// The device takes no segment at `now`.
    pub fn finds_no_room(&mut self, now: u64) {
        self.host.run_timers(now);
    }

    /// The layer below can send again.
    pub fn unblocks(&mut self) {
        Layer::unblocked(&mut self.host);
    }

    /// What the host has told its user since the last call.
    pub fn reports(&mut self, now: u64) -> Vec<TcpReport> {
        let mut told = Vec::new();
        while let Pulled::Up(Notice::Report(row)) = Takes::pull(&mut self.host, now) {
            told.push(row.report);
        }
        told
    }
}

/// Which way a segment goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    ToB,
    ToA,
}

/// Carries segments both ways at `now` until neither end sends. `lost` sees
/// each one and says whether it is lost.
pub fn carry<M: Memory, N: Memory>(
    a: &mut End<M>,
    b: &mut End<N>,
    now: u64,
    lost: &mut dyn FnMut(Way, &Sent) -> bool,
) {
    loop {
        let (to_b, to_a) = (a.sends(now), b.sends(now));
        if to_b.is_empty() && to_a.is_empty() {
            return;
        }
        for s in &to_b {
            if !lost(Way::ToB, s) {
                b.takes(now, s);
            }
        }
        for s in &to_a {
            if !lost(Way::ToA, s) {
                a.takes(now, s);
            }
        }
    }
}

/// Carries every segment both ways at `now` until neither end sends.
pub fn carry_all<M: Memory, N: Memory>(a: &mut End<M>, b: &mut End<N>, now: u64) {
    let mut rounds = 0;
    while wire::moved(&mut a.host, &mut b.host, now) | wire::moved(&mut b.host, &mut a.host, now) {
        rounds += 1;
        assert!(rounds < wire::ENDLESS, "no end of segments at {now}");
    }
}

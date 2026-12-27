//! Congestion control and loss recovery driven over a lossy, reordering
//! in-memory link between two hosts, with invariants checked on every
//! segment and every ACK.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use fictionet_layer_tcp::{
    Algorithm, Arenas, Config, Conn, ECE, Ends, Memory, NO_RESET, Owed, RESETS, Recovery, Run,
    Sack, State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::Network;

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: runs_for(bytes),
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("arenas fit")
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    /// True with probability `per_mille` / 1000.
    fn chance(&mut self, per_mille: u64) -> bool {
        self.next() % 1000 < per_mille
    }
}

#[derive(Clone, Copy, Debug)]
struct Setup {
    seed: u64,
    algorithm: Algorithm,
    sack: bool,
    ecn: bool,
    stamps: bool,
    /// Per-mille loss A to B.
    loss: u64,
    /// Per-mille loss B to A.
    ack_loss: u64,
    /// Per-mille CE marks A to B.
    ce: u64,
    /// One-way delay, ms.
    delay: u64,
    /// Extra random delay up to this, ms (reordering).
    jitter: u64,
    bytes: usize,
    total: usize,
}

struct Packet {
    at: u64,
    bytes: Vec<u8>,
    ce: bool,
}

fn flags_of(p: &[u8]) -> u8 {
    p[13]
}

fn seq_of(p: &[u8]) -> u32 {
    u32::from_be_bytes([p[4], p[5], p[6], p[7]])
}

fn text_of(p: &[u8]) -> usize {
    p.len() - usize::from(p[12] >> 4) * 4
}

/// Runs one transfer of `total` octets from A to B; panics on a broken
/// invariant or a stall.
fn run(s: Setup) {
    let mut rng = Rng(s.seed | 1);
    let mut a = host(s.bytes, 1000 + s.seed as u32);
    let mut b = host(s.bytes, 900_000 + s.seed as u32);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any, 1)
        .unwrap();
    // OPEN resets the settings (RFC 9293 3.10.1): set them after it.
    b.rows[0].set_ecn(s.ecn);
    b.rows[0].set_timestamps(s.stamps);
    b.rows[0].set_congestion_control(s.algorithm);
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_ecn(s.ecn);
    a.rows[0].set_timestamps(s.stamps);
    a.rows[0].set_congestion_control(s.algorithm);
    let data: Vec<u8> = (0..s.total).map(|i| (i * 7 + i / 251) as u8).collect();
    let mut written = 0usize;
    let mut got: Vec<u8> = Vec::with_capacity(s.total);
    let mut ab: Vec<Packet> = Vec::new();
    let mut ba: Vec<Packet> = Vec::new();
    let mut out = vec![0u8; 70000];
    let mut opened = false;
    let limit = 600_000u64;
    let mut now = 1u64;
    while now < limit {
        a.fire_timers(now);
        b.fire_timers(now);
        if !opened
            && a.rows[0].incarnation.state == State::Established
            && b.rows[0].incarnation.state == State::Established
        {
            opened = true;
            if !s.sack {
                a.rows[0].incarnation.agreed.sack = Sack::Off;
                a.rows[0].incarnation.congestion.repair = fictionet_layer_tcp::Repair::Partial;
                b.rows[0].incarnation.agreed.sack = Sack::Off;
                b.rows[0].incarnation.congestion.repair = fictionet_layer_tcp::Repair::Partial;
            }
        }
        if opened && written < s.total && a.rows[0].incarnation.state == State::Established {
            let room = a.rows[0].send_buffer.room();
            let n = room.min(s.total - written);
            if n > 0 {
                crate::common::row_send(&mut a, 0, &data[written..written + n]).unwrap();
                written += n;
            }
        }
        // A's segments.
        loop {
            let c = a.rows[0].incarnation.congestion;
            let una = a.rows[0].incarnation.send.una;
            let max = a.rows[0].incarnation.send.max;
            let wnd = a.rows[0].incarnation.send.window;
            let limited_credit = a.rows[0].incarnation.send_cold.limited_credit;
            let edge = a.rows[0].sacked.lost_edge(c.mss);
            let pipe = a.rows[0]
                .sacked
                .pipe(una, max, edge, a.rows[0].incarnation.send_cold.rxt);
            let sack_on = a.rows[0].incarnation.agreed.sack == Sack::On;
            // RFC 6675 section 2 counts the ACKs with new SACK blocks.
            let duplicates = if sack_on {
                a.rows[0].incarnation.send_cold.sack_dups.into()
            } else {
                c.duplicate_acks
            };
            let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) else {
                break;
            };
            let p = &out[..n];
            let text = text_of(p) as u64;
            if opened && text > 0 {
                let seq = fictionet_layer_tcp::lift_seq(una, seq_of(p));
                let end = seq + text;
                if end > max {
                    // RFC 3042 allows one fresh segment per eligible duplicate ACK.
                    let lim = una + c.cwnd.min(wnd);
                    if end > lim && !(wnd == 0 && text == 1) {
                        assert!(
                            limited_credit > 0
                                && a.rows[0].incarnation.send_cold.limited_credit + 1
                                    == limited_credit
                                && (1..=2).contains(&duplicates)
                                && c.recovery != Recovery::Fast
                                && a.rows[0].incarnation.congestion.cwnd == c.cwnd
                                && seq == max
                                && text <= c.mss
                                && end <= una + wnd.min(c.cwnd + 2 * c.mss),
                            "{s:?} t={now}: new data [{seq},{end}) past una {una} + min(cwnd {}, wnd {wnd}) without Limited Transmit",
                            c.cwnd
                        );
                    }
                    if sack_on && c.recovery == Recovery::Fast {
                        // RFC 6675 section 5 step C: "If cwnd - pipe >= 1 SMSS".
                        assert!(
                            pipe + c.mss <= c.ssthresh,
                            "{s:?} t={now}: new data [{seq},{end}) in SACK recovery with pipe {pipe}, ssthresh {}, cwnd {}",
                            c.ssthresh,
                            c.cwnd
                        );
                    }
                }
            }
            if !rng.chance(s.loss) {
                let ce = s.ecn && text > 0 && rng.chance(s.ce);
                let j = if s.jitter > 0 {
                    rng.next() % s.jitter
                } else {
                    0
                };
                ab.push(Packet {
                    at: now + s.delay + j,
                    bytes: p.to_vec(),
                    ce,
                });
            }
        }
        while let Some((n, _)) = crate::common::pull(&mut b, &mut out, now) {
            if !rng.chance(s.ack_loss) {
                let j = if s.jitter > 0 {
                    rng.next() % s.jitter
                } else {
                    0
                };
                ba.push(Packet {
                    at: now + s.delay + j,
                    bytes: out[..n].to_vec(),
                    ce: false,
                });
            }
        }
        // Deliveries due now.
        let mut i = 0;
        while i < ab.len() {
            if ab[i].at <= now {
                let p = ab.remove(i);
                b.take_with_ce(&AB, &p.bytes, Syns::Taken, p.ce, now);
            } else {
                i += 1;
            }
        }
        let mut i = 0;
        while i < ba.len() {
            if ba[i].at <= now {
                let p = ba.remove(i);
                let row = &a.rows[0];
                let before = row.incarnation.congestion;
                let credit = row.incarnation.send_cold.limited_credit;
                let sack_dups = row.incarnation.send_cold.sack_dups;
                let una = row.incarnation.send.una;
                let sent = row.incarnation.send.max;
                let before_window = row
                    .incarnation
                    .has_rx_ack_window
                    .then_some(row.incarnation.last_rx_ack_window);
                let sack_on = row.incarnation.agreed.sack == Sack::On;
                let previous_sack = if sack_on && before.recovery != Recovery::Fast {
                    row.sacked.rows[..row.sacked.len].to_vec()
                } else {
                    Vec::new()
                };
                let ece = flags_of(&p.bytes) & ECE != 0;
                a.take(&BA, &p.bytes, Syns::Taken, now);
                let row = &a.rows[0];
                let after = row.incarnation.congestion;
                // An ACK of new data ends the credit and the count before it is itself counted.
                let moved = row.incarnation.send.una > una;
                let (credit, sack_dups) = if moved { (0, 0) } else { (credit, sack_dups) };
                if row.incarnation.send_cold.limited_credit > credit {
                    use fictionet_layer_tcp::{ACK, FIN, SYN, lift_seq, wire};
                    let ack = fictionet_proto_tcp::segment::decode(&BA, &p.bytes)
                        .expect("decode the ACK offering Limited Transmit");
                    assert_eq!(ack.fields.flags & (ACK | SYN | FIN), ACK);
                    assert_eq!(text_of(&p.bytes), 0);
                    assert!(row.incarnation.send.una < sent);
                    assert_eq!(row.incarnation.send_cold.limited_credit, credit + 1);
                    if !moved {
                        assert_eq!(after.cwnd, before.cwnd);
                    }
                    if sack_on {
                        let counted = row.incarnation.send_cold.sack_dups;
                        assert_eq!(counted, sack_dups + 1);
                        assert!((1..=2).contains(&counted));
                        assert!(
                            ack.options.sack[..usize::from(ack.options.sack_len)]
                                .iter()
                                .any(|block| {
                                    let left = lift_seq(una, block.left);
                                    let right = lift_seq(una, block.right);
                                    una < left
                                        && left < right
                                        && right <= sent
                                        && !previous_sack
                                            .iter()
                                            .any(|r| r.start <= left && right <= r.end)
                                }),
                            "Limited Transmit credit needs fresh SACK information"
                        );
                    } else {
                        assert_eq!(ack.fields.acknowledgment, wire(una));
                        assert_eq!(Some(ack.fields.window), before_window);
                        assert_eq!(after.duplicate_acks, before.duplicate_acks + 1);
                        assert!((1..=2).contains(&after.duplicate_acks));
                    }
                }
                if opened {
                    let mss = after.mss;
                    assert!(
                        after.ssthresh >= mss,
                        "{s:?} t={now}: ssthresh {} under SMSS",
                        after.ssthresh
                    );
                    assert!(
                        after.cwnd >= mss.min(before.cwnd),
                        "{s:?} t={now}: cwnd {}",
                        after.cwnd
                    );
                    if ece && s.ecn && before.recovery != Recovery::Fast {
                        assert!(
                            after.cwnd <= before.cwnd,
                            "{s:?} t={now}: cwnd grew on ECE {} -> {} ({:?} -> {:?})",
                            before.cwnd,
                            after.cwnd,
                            before.recovery,
                            after.recovery
                        );
                    }
                }
            } else {
                i += 1;
            }
        }
        // B reads.
        let (x, y) = b.rows[0].readable();
        let n = x.len() + y.len();
        if n > 0 {
            got.extend_from_slice(x);
            got.extend_from_slice(y);
            b.rows[0].consume(n);
        }
        if opened && a.rows[0].incarnation.state == State::Closed && got.len() < s.total {
            // R2 gave up (RFC 9293 3.8.3) under heavy loss: no stall.
            return;
        }
        if got.len() == s.total {
            assert_eq!(got, data, "{s:?}: data differs");
            return;
        }
        now += 1;
    }
    panic!(
        "{s:?}: transfer stalled, A state {:?} B state {:?}, B rcv.nxt {}: {} of {} delivered, A una {} max {} cwnd {} ssthresh {} recovery {:?} wnd {}",
        a.rows[0].incarnation.state,
        b.rows[0].incarnation.state,
        b.rows[0].incarnation.recv.next,
        got.len(),
        s.total,
        a.rows[0].incarnation.send.una,
        a.rows[0].incarnation.send.max,
        a.rows[0].incarnation.congestion.cwnd,
        a.rows[0].incarnation.congestion.ssthresh,
        a.rows[0].incarnation.congestion.recovery,
        a.rows[0].incarnation.send.window
    );
}

fn sweep(algorithm: Algorithm, sack: bool, ecn: bool, stamps: bool, seeds: u64) {
    for seed in 1..=seeds {
        let mut r = Rng(seed * 0x9e37_79b9 + 17);
        let s = Setup {
            seed,
            algorithm,
            sack,
            ecn,
            stamps,
            loss: r.next() % 100,
            ack_loss: r.next() % 40,
            ce: if ecn { r.next() % 200 } else { 0 },
            delay: 1 + r.next() % 30,
            jitter: r.next() % 20,
            bytes: [4096, 16384, 65536][(r.next() % 3) as usize],
            total: 200_000,
        };
        run(s);
    }
}

#[test]
fn random_reno_newreno() {
    sweep(Algorithm::Reno, false, false, false, 40);
}

#[test]
fn random_reno_sack() {
    sweep(Algorithm::Reno, true, false, true, 40);
}

#[test]
fn random_reno_ecn() {
    sweep(Algorithm::Reno, true, true, false, 40);
    sweep(Algorithm::Reno, false, true, true, 40);
}

#[test]
fn random_cubic() {
    sweep(Algorithm::Cubic, true, false, true, 40);
    sweep(Algorithm::Cubic, false, false, false, 40);
    sweep(Algorithm::Cubic, true, true, true, 40);
}

mod scripted {
    use super::{A, B, Host, host};
    use crate::common::Opens;
    use fictionet_layer_tcp::{ACK, Algorithm, ECE, Ecn, Ends, Recovery, SYN, State, Syns};
    use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, SackBlock, Summary};

    const PEER: Network = Network::V4 {
        source: B,
        destination: A,
    };
    const IRS: u32 = 5000;
    const SMSS: u64 = 1000;

    /// A segment from the peer with `sack` blocks, relative to A's ISS.
    fn from_peer(iss: u32, ack: u64, flags: u8, sack: &[(u64, u64)], options: Summary) -> Vec<u8> {
        let mut o = options;
        for (i, &(l, r)) in sack.iter().enumerate() {
            o.sack[i] = SackBlock {
                left: iss.wrapping_add(l as u32),
                right: iss.wrapping_add(r as u32),
            };
        }
        o.sack_len = sack.len() as u8;
        let seq = if flags & SYN != 0 { IRS } else { IRS + 1 };
        let out = Outgoing {
            source_port: 80,
            destination_port: 10000,
            sequence: seq,
            acknowledgment: iss.wrapping_add(ack as u32),
            flags,
            window: 65535,
            urgent: 0,
            options: o,
        };
        let h = segment::encode(&PEER, &out, &[]).expect("fits");
        h.bytes[..h.len as usize].to_vec()
    }

    /// What A sent: (sequence relative to ISS, text length).
    fn pull(a: &mut Host, iss: u32, now: u64) -> Option<(u64, u64)> {
        let mut out = vec![0u8; 2000];
        let (n, _) = crate::common::pull(a, &mut out, now)?;
        let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]).wrapping_sub(iss);
        Some((u64::from(seq), (n - usize::from(out[12] >> 4) * 4) as u64))
    }

    /// A in SACK loss recovery (RFC 6675): nine segments of 1000 octets
    /// in flight, the first and the third lost, ssthresh 4500. The third
    /// duplicate ACK starts fast retransmit; four more ACK the same point
    /// and SACK segments 1 and 3 to 7, so segment 2 is lost (`IsLost`) and
    /// segment 8 is still in the network. Then A sends segment 2 again
    /// (NextSeg rule 1) and one new segment, segment 9: pipe is then 4000
    /// (RFC 6675 section 4, SetPipe: segments 0 and 2, sent again, below
    /// HighRxt, and segments 8 and 9). Answers A, its ISS, the position of
    /// segment 0 and the time.
    fn into_sack_recovery() -> (Host, u32, u64, u64) {
        let mut a = host(65536, 77);
        a.connect(
            0,
            Ends {
                network: Network::V4 {
                    source: A,
                    destination: B,
                },
                local_port: 10000,
                remote_port: 80,
            },
            0,
        )
        .unwrap();
        let mut syn_buf = vec![0u8; 200];
        let (_, _) = crate::common::pull(&mut a, &mut syn_buf, 0).expect("SYN");
        let iss = u32::from_be_bytes([syn_buf[4], syn_buf[5], syn_buf[6], syn_buf[7]]);
        let mut o = Summary::absent();
        o.mss = Some(SMSS as u16);
        o.sack_permitted = Permitted::Yes;
        let syn_ack = from_peer(iss, 1, SYN | ACK, &[], o);
        a.take(&PEER, &syn_ack, Syns::Taken, 10);
        assert_eq!(a.rows[0].incarnation.state, State::Established);
        while pull(&mut a, iss, 10).is_some() {}
        assert_eq!(a.rows[0].incarnation.congestion.mss, SMSS);
        // Slow start to cwnd 9000: five segments, each acknowledged.
        let mut base = 1u64;
        let mut now = 20;
        for _ in 0..5 {
            crate::common::row_send(&mut a, 0, &[1u8; SMSS as usize]).unwrap();
            assert_eq!(pull(&mut a, iss, now), Some((base, SMSS)));
            base += SMSS;
            now += 10;
            let ack = from_peer(iss, base, ACK, &[], Summary::absent());
            a.take(&PEER, &ack, Syns::Taken, now);
        }
        assert_eq!(a.rows[0].incarnation.congestion.cwnd, 9 * SMSS);
        crate::common::row_send(&mut a, 0, &[2u8; 9 * SMSS as usize]).unwrap();
        for i in 0..9 {
            assert_eq!(pull(&mut a, iss, now), Some((base + i * SMSS, SMSS)));
        }
        let at = |k: u64| base + k * SMSS;
        now += 10;
        dup(&mut a, iss, base, &[(at(1), at(2))], now);
        dup(&mut a, iss, base, &[(at(3), at(4)), (at(1), at(2))], now);
        dup(&mut a, iss, base, &[(at(3), at(5)), (at(1), at(2))], now);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
        assert_eq!(a.rows[0].incarnation.congestion.ssthresh, 4500);
        assert_eq!(pull(&mut a, iss, now), Some((at(0), SMSS)));
        assert_eq!(pull(&mut a, iss, now), None);
        crate::common::row_send(&mut a, 0, &[3u8; 10 * SMSS as usize]).unwrap();
        now += 1;
        dup(&mut a, iss, base, &[(at(3), at(6)), (at(1), at(2))], now);
        dup(&mut a, iss, base, &[(at(3), at(7)), (at(1), at(2))], now);
        dup(&mut a, iss, base, &[(at(3), at(8)), (at(1), at(2))], now);
        dup(&mut a, iss, base, &[(at(3), at(8)), (at(1), at(2))], now);
        assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
        // NextSeg rule 1: the hole at segment 2, lost.
        assert_eq!(pull(&mut a, iss, now), Some((at(2), SMSS)));
        // pipe 3000 (segments 0, 2 and 8): 4500 - 3000 leaves one SMSS.
        assert_eq!(pull(&mut a, iss, now), Some((at(9), SMSS)));
        (a, iss, base, now)
    }

    /// The duplicate ACK of `base` from the peer with `sack` blocks.
    fn dup(a: &mut Host, iss: u32, base: u64, sack: &[(u64, u64)], now: u64) {
        let s = from_peer(iss, base, ACK, sack, Summary::absent());
        a.take(&PEER, &s, Syns::Taken, now);
    }

    /// RFC 6675 section 5, step (C): in loss recovery new data goes only
    /// while "cwnd - pipe >= 1 SMSS" (C.5: "If cwnd - pipe >= 1 SMSS,
    /// return to (C.1)"), with cwnd = ssthresh (step 4.2). With pipe 4000
    /// and ssthresh 4500 there are 500 octets of room: no segment may go.
    /// A segment of 500 octets went.
    #[test]
    fn sack_recovery_sends_no_new_data_under_one_smss_of_room() {
        let (mut a, iss, _, now) = into_sack_recovery();
        assert_eq!(pull(&mut a, iss, now), None);
    }

    /// As above, after one more duplicate ACK that SACKs nothing new: pipe
    /// is still 4000, under ssthresh by less than one SMSS, so still no new
    /// data may go (RFC 6675 section 5, steps B and C). Segment 10 went.
    #[test]
    fn sack_recovery_duplicate_ack_keeps_room_under_one_smss() {
        let (mut a, iss, base, now) = into_sack_recovery();
        assert_eq!(pull(&mut a, iss, now), None);
        let at = |k: u64| base + k * SMSS;
        dup(
            &mut a,
            iss,
            base,
            &[(at(3), at(8)), (at(1), at(2))],
            now + 1,
        );
        assert_eq!(pull(&mut a, iss, now + 1), None);
    }

    /// RFC 5681 section 3.2, step 4: entering fast recovery "set cwnd to
    /// ssthresh plus 3*SMSS". An ECN-Echo on the third duplicate ACK, when
    /// cwnd was already reduced for this window of data (RFC 3168 section
    /// 6.1.2), keeps the lower ssthresh, and cwnd may not stay above it
    /// plus 3*SMSS. Eight segments of 1000 octets in flight, cwnd 8000 and
    /// ssthresh 2000: the entry leaves ssthresh 2000 and cwnd at most 5000.
    fn ece_on_third_duplicate_after_reduction(algorithm: Algorithm) {
        let mut a = host(65536, 78);
        a.connect(
            0,
            Ends {
                network: Network::V4 {
                    source: A,
                    destination: B,
                },
                local_port: 10000,
                remote_port: 80,
            },
            0,
        )
        .unwrap();
        let mut syn_buf = vec![0u8; 200];
        let (_, _) = crate::common::pull(&mut a, &mut syn_buf, 0).expect("SYN");
        let iss = u32::from_be_bytes([syn_buf[4], syn_buf[5], syn_buf[6], syn_buf[7]]);
        let mut o = Summary::absent();
        o.mss = Some(SMSS as u16);
        let syn_ack = from_peer(iss, 1, SYN | ACK, &[], o);
        a.take(&PEER, &syn_ack, Syns::Taken, 10);
        assert_eq!(a.rows[0].incarnation.state, State::Established);
        while pull(&mut a, iss, 10).is_some() {}
        a.rows[0].settings.algorithm = algorithm;
        a.rows[0].incarnation.agreed.ecn = Ecn::On;
        a.rows[0].refresh_cold_mask();
        // One segment acknowledged, so SND.UNA covers `recover`.
        let mut base = 1u64;
        let mut now = 20;
        crate::common::row_send(&mut a, 0, &[1u8; SMSS as usize]).unwrap();
        assert_eq!(pull(&mut a, iss, now), Some((base, SMSS)));
        base += SMSS;
        now += 10;
        a.take(
            &PEER,
            &from_peer(iss, base, ACK, &[], Summary::absent()),
            Syns::Taken,
            now,
        );
        a.rows[0].incarnation.congestion.cwnd = 8 * SMSS;
        a.rows[0].incarnation.congestion.ssthresh = 2 * SMSS;
        crate::common::row_send(&mut a, 0, &[2u8; 8 * SMSS as usize]).unwrap();
        for i in 0..8 {
            assert_eq!(pull(&mut a, iss, now), Some((base + i * SMSS, SMSS)));
        }
        assert_eq!(pull(&mut a, iss, now), None);
        // cwnd already reduced for this window of data.
        a.rows[0].incarnation.ecn.reduced_until = a.rows[0].incarnation.send.max;
        now += 10;
        dup(&mut a, iss, base, &[], now);
        dup(&mut a, iss, base, &[], now);
        let s = from_peer(iss, base, ACK | ECE, &[], Summary::absent());
        a.take(&PEER, &s, Syns::Taken, now);
        let c = a.rows[0].incarnation.congestion;
        assert_eq!(c.recovery, Recovery::Fast);
        assert_eq!(c.ssthresh, 2 * SMSS);
        assert!(
            c.cwnd <= c.ssthresh + 3 * SMSS,
            "cwnd {} above ssthresh {} + 3*SMSS",
            c.cwnd,
            c.ssthresh
        );
    }

    #[test]
    fn reno_ece_fast_entry_caps_cwnd_at_ssthresh_plus_three() {
        ece_on_third_duplicate_after_reduction(Algorithm::Reno);
    }

    #[test]
    fn cubic_ece_fast_entry_caps_cwnd_at_ssthresh_plus_three() {
        ece_on_third_duplicate_after_reduction(Algorithm::Cubic);
    }
}

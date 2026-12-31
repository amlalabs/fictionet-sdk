//! RFC 3168 section 6.1.2 with RFC 5681 section 3.2 step 4: an ECN-Echo on
//! the duplicate ACK that starts fast retransmit. The ECN-Echo cuts cwnd
//! (handle_ece), then the entry to fast recovery sets cwnd to ssthresh plus
//! 3*SMSS. The step leaves one congestion state (the one record the
//! arrival logs); it must still meet the ECN-Echo response bound:
//! cwnd <= max(cwnd/2, SMSS) (CUBIC: max(0.7 flight, SMSS)) and
//! ssthresh <= the loss threshold of the flight, cwnd and flight taken
//! before the arrival (StreamClosed.ecn).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::Opens;
use fictionet_layer_tcp::{
    ACK, Algorithm, Arenas, Config, Conn, ECE, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Recovery,
    Run, SYN, State, Syns, Tcp, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Permitted, SackBlock, Summary};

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
const PEER: Network = Network::V4 {
    source: B,
    destination: A,
};
const IRS: u32 = 5000;
const SMSS: u64 = 1000;

fn host(bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        resets: RESETS,
    };
    let rows = (0..config.connections)
        .map(|_| {
            Conn::closed(
                vec![0; bytes],
                vec![0; bytes],
                vec![Run::EMPTY; runs_for(bytes)],
                vec![Run::EMPTY; runs_for(bytes)],
            )
        })
        .collect();
    let mut key = [0u8; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; config.resets],
        },
        key,
    )
    .expect("arenas fit")
}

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

fn pull(a: &mut Host, iss: u32, now: u64) -> Option<(u64, u64)> {
    let mut out = vec![0u8; 2000];
    let (n, _) = crate::common::pull(a, &mut out, now)?;
    let seq = u32::from_be_bytes([out[4], out[5], out[6], out[7]]).wrapping_sub(iss);
    Some((u64::from(seq), (n - usize::from(out[12] >> 4) * 4) as u64))
}

fn check(algorithm: Algorithm, sack: bool, cwnd0: u64, ssthresh0: u64) {
    let mut a = host(65536, 91);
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
    crate::common::pull(&mut a, &mut syn_buf, 0).expect("SYN");
    let iss = u32::from_be_bytes([syn_buf[4], syn_buf[5], syn_buf[6], syn_buf[7]]);
    let mut o = Summary::absent();
    o.mss = Some(SMSS as u16);
    if sack {
        o.sack_permitted = Permitted::Yes;
    }
    a.take(
        &PEER,
        &from_peer(iss, 1, SYN | ACK, &[], o),
        Syns::Taken,
        0,
        10,
        0,
    );
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    while pull(&mut a, iss, 10).is_some() {}
    a.rows[0].settings.algorithm = algorithm;
    a.rows[0].incarnation.agreed.ecn = Ecn::On;
    a.rows[0].refresh_cold_mask();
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
        0,
        now,
        0,
    );
    a.rows[0].incarnation.congestion.cwnd = cwnd0;
    a.rows[0].incarnation.congestion.ssthresh = ssthresh0;
    let segs = cwnd0 / SMSS;
    crate::common::row_send(&mut a, 0, &vec![2u8; (segs * SMSS) as usize]).unwrap();
    for i in 0..segs {
        assert_eq!(pull(&mut a, iss, now), Some((base + i * SMSS, SMSS)));
    }
    assert_eq!(pull(&mut a, iss, now), None);
    let at = |k: u64| base + k * SMSS;
    let blocks = |k: u64| {
        if sack {
            vec![(at(1), at(1 + k))]
        } else {
            vec![]
        }
    };
    now += 10;
    for k in 1..=2 {
        a.take(
            &PEER,
            &from_peer(iss, base, ACK, &blocks(k), Summary::absent()),
            Syns::Taken,
            0,
            now,
            0,
        );
    }
    let before = &a.rows[0].incarnation;
    assert_ne!(before.congestion.recovery, Recovery::Fast);
    assert!(
        before.send.una >= before.ecn.reduced_until,
        "not reduced this window"
    );
    let pc = before.congestion;
    let flight = before.send.max - before.send.una;
    a.take(
        &PEER,
        &from_peer(iss, base, ACK | ECE, &blocks(3), Summary::absent()),
        Syns::Taken,
        0,
        now,
        0,
    );
    let c = a.rows[0].incarnation.congestion;
    let cubic = algorithm != Algorithm::Reno;
    let cb = if cubic {
        (7 * flight / 10).max(c.mss)
    } else {
        (pc.cwnd / 2).max(c.mss)
    };
    let sb = if cubic {
        (7 * flight / 10).max(2 * c.mss)
    } else {
        (flight / 2).max(2 * c.mss)
    };
    println!(
        "{algorithm:?} sack {sack}: before cwnd {} ssthresh {} flight {flight}; after cwnd {} ssthresh {} recovery {:?}; bounds cwnd <= {cb} ssthresh <= {sb}",
        pc.cwnd, pc.ssthresh, c.cwnd, c.ssthresh, c.recovery
    );
    assert_eq!(
        c.recovery,
        Recovery::Fast,
        "the third duplicate enters fast recovery"
    );
    assert!(
        c.cwnd <= cb,
        "cwnd {} above the ECN-Echo bound {cb}",
        c.cwnd
    );
    assert!(
        c.ssthresh <= sb,
        "ssthresh {} above the loss threshold {sb}",
        c.ssthresh
    );
}

#[test]
fn reno_ece_on_fast_entry_meets_the_ecn_bound() {
    for &(w, s) in &[(8000, 64000), (8000, 2000), (12000, 3000), (4000, 64000)] {
        check(Algorithm::Reno, false, w, s);
        check(Algorithm::Reno, true, w, s);
    }
}

#[cfg(feature = "cubic")]
#[test]
fn cubic_ece_on_fast_entry_meets_the_ecn_bound() {
    for &(w, s) in &[(8000, 64000), (8000, 2000), (12000, 3000), (4000, 64000)] {
        check(Algorithm::Cubic, false, w, s);
        check(Algorithm::Cubic, true, w, s);
    }
}

/// RFC 5681 section 3.2 step 5 with RFC 3168 section 6.1.2: in fast recovery
/// without SACK, an ACK of nothing new (a duplicate, one that moves the
/// window, one with an ECN-Echo inside the reduced window) never lowers cwnd:
/// the only same-ACK record is the inflation (StreamClosed.cwndCong, the
/// quiet reaction's record is no reduction).
fn quiet_fast(algorithm: Algorithm) {
    let mut a = host(65536, 92);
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
    crate::common::pull(&mut a, &mut syn_buf, 0).expect("SYN");
    let iss = u32::from_be_bytes([syn_buf[4], syn_buf[5], syn_buf[6], syn_buf[7]]);
    let mut o = Summary::absent();
    o.mss = Some(SMSS as u16);
    a.take(
        &PEER,
        &from_peer(iss, 1, SYN | ACK, &[], o),
        Syns::Taken,
        0,
        10,
        0,
    );
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    while pull(&mut a, iss, 10).is_some() {}
    a.rows[0].settings.algorithm = algorithm;
    a.rows[0].incarnation.agreed.ecn = Ecn::On;
    a.rows[0].refresh_cold_mask();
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
        0,
        now,
        0,
    );
    a.rows[0].incarnation.congestion.cwnd = 10 * SMSS;
    crate::common::row_send(&mut a, 0, &vec![2u8; (10 * SMSS) as usize]).unwrap();
    while pull(&mut a, iss, now).is_some() {}
    now += 10;
    for _ in 0..3 {
        a.take(
            &PEER,
            &from_peer(iss, base, ACK, &[], Summary::absent()),
            Syns::Taken,
            0,
            now,
            0,
        );
    }
    assert_eq!(a.rows[0].incarnation.congestion.recovery, Recovery::Fast);
    let mut window = 65535u16;
    for step in 0..12 {
        let before = a.rows[0].incarnation.congestion;
        let flags = if step % 3 == 0 { ACK | ECE } else { ACK };
        if step % 4 == 1 {
            window = window.wrapping_sub(1000);
        }
        let sum = segment::encode(
            &PEER,
            &Outgoing {
                source_port: 80,
                destination_port: 10000,
                sequence: IRS + 1,
                acknowledgment: iss.wrapping_add(base as u32),
                flags,
                window,
                urgent: 0,
                options: Summary::absent(),
            },
            &[],
        )
        .expect("fits");
        let seg = sum.bytes[..sum.len as usize].to_vec();
        a.take(&PEER, &seg, Syns::Taken, 0, now, 0);
        while pull(&mut a, iss, now).is_some() {}
        let after = a.rows[0].incarnation.congestion;
        println!(
            "{algorithm:?} step {step} flags {flags:#x} window {window}: cwnd {} -> {} ssthresh {} -> {} recovery {:?}",
            before.cwnd, after.cwnd, before.ssthresh, after.ssthresh, after.recovery
        );
        assert_eq!(after.recovery, Recovery::Fast);
        assert!(after.cwnd >= before.cwnd, "cwnd lowered without SACK");
        assert_eq!(after.ssthresh, before.ssthresh);
    }
}

#[test]
fn reno_quiet_fast_without_sack_keeps_cwnd() {
    quiet_fast(Algorithm::Reno);
}

#[cfg(feature = "cubic")]
#[test]
fn cubic_quiet_fast_without_sack_keeps_cwnd() {
    quiet_fast(Algorithm::Cubic);
}

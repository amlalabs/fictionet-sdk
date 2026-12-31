//! Which value counts when the peer's SYN has MSS or Window Scale more than
//! once, or when crossed SYNs have other values: the first one of the first
//! SYN. Seen from what goes out: the largest text is the send MSS, and the
//! octets in flight are the window field times two to the shift (at most four
//! segments, the first congestion window).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::TcpState;
use fictionet_layer_tcp::{Bound, Ends, Syns};

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, F_SYN, Host, Opens, drain, fix, flags_of, made, seq_of, text_len,
};

const PEER_ISS: u32 = 5000;

/// MSS options.
fn mss(values: &[u16]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|v| [2, 4, (v >> 8) as u8, *v as u8])
        .collect()
}

/// Window Scale options, each after a No-Operation.
fn scale(values: &[u8]) -> Vec<u8> {
    values.iter().flat_map(|v| [1, 3, 3, *v]).collect()
}

/// A segment of the peer (port 80) to A (port 10000).
fn from_peer(seq: u32, ack: u32, flags: u8, window: u16, options: &[u8]) -> Vec<u8> {
    let mut s = vec![0; 20];
    s[..2].copy_from_slice(&80u16.to_be_bytes());
    s[2..4].copy_from_slice(&10000u16.to_be_bytes());
    s[4..8].copy_from_slice(&seq.to_be_bytes());
    s[8..12].copy_from_slice(&ack.to_be_bytes());
    s[12] = ((20 + options.len()) / 4 * 16) as u8;
    s[13] = flags;
    s[14..16].copy_from_slice(&window.to_be_bytes());
    s.extend_from_slice(options);
    fix(&B_TO_A, &mut s);
    s
}

#[derive(Clone, Copy, Debug)]
enum Open {
    /// A called OPEN and the peer answers with a SYN,ACK.
    Active,
    /// A listens and the peer sends a SYN.
    Passive,
    /// Both called OPEN: a SYN, then the peer's SYN,ACK with `second`.
    Crossed,
    /// A listens and the peer sends its SYN again with `second`.
    PassiveAgain,
}

fn take(a: &mut Host, seg: &[u8], now: u64) {
    let _ = a.take(&B_TO_A, seg, Syns::Taken, 0, now, 0);
}

/// A, open to a peer whose SYN has `first` (its second one `second`), after
/// an acknowledgment with a window field of 100.
fn open(how: Open, first: &[u8], second: &[u8]) -> Host {
    let mut a = made(16384, 1);
    match how {
        Open::Active | Open::Crossed => a.connect(
            0,
            Ends {
                network: A_TO_B,
                local_port: 10000,
                remote_port: 80,
            },
            1,
        ),
        Open::Passive | Open::PassiveAgain => a.listen(0, 10000, Bound::Any),
    }
    .unwrap();
    let mut iss = drain(&mut a, 1).first().map(|s| seq_of(s));
    match how {
        Open::Active => {
            let ack = iss.unwrap().wrapping_add(1);
            take(
                &mut a,
                &from_peer(PEER_ISS, ack, F_SYN | F_ACK, 100, first),
                2,
            );
        }
        Open::Passive | Open::PassiveAgain | Open::Crossed => {
            take(&mut a, &from_peer(PEER_ISS, 0, F_SYN, 100, first), 2);
            let answer = drain(&mut a, 2);
            assert_eq!(flags_of(&answer[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
            iss = Some(seq_of(&answer[0]));
            if matches!(how, Open::PassiveAgain) {
                take(&mut a, &from_peer(PEER_ISS, 0, F_SYN, 100, second), 3);
                drain(&mut a, 3);
            }
            if matches!(how, Open::Crossed) {
                let ack = iss.unwrap().wrapping_add(1);
                let seg = from_peer(PEER_ISS, ack, F_SYN | F_ACK, 100, second);
                take(&mut a, &seg, 3);
                drain(&mut a, 3);
            }
        }
    }
    let ack = iss.unwrap().wrapping_add(1);
    take(&mut a, &from_peer(PEER_ISS + 1, ack, F_ACK, 100, &[]), 4);
    drain(&mut a, 4);
    assert_eq!(a.row_state(0), Some(TcpState::Established), "{how:?}");
    a
}

/// The largest text and all the text that goes when A has 9,000 octets.
fn goes(how: Open, first: &[u8], second: &[u8]) -> (usize, usize) {
    let mut a = open(how, first, second);
    assert_eq!(a.write_send_at(5, 0, &[7; 9000]), Ok(9000));
    let sent: Vec<usize> = drain(&mut a, 5).iter().map(|s| text_len(s)).collect();
    (*sent.iter().max().unwrap(), sent.iter().sum())
}

const ONE: [Open; 2] = [Open::Active, Open::Passive];
const TWO: [Open; 2] = [Open::Crossed, Open::PassiveAgain];

#[test]
fn the_first_mss_of_a_syn_counts() {
    for how in ONE {
        for (values, taken) in [
            ([500, 200], 500),
            ([200, 500], 200),
            ([0, 500], 48),
            ([500, 0], 500),
        ] {
            let options = [mss(&values), scale(&[6])].concat();
            assert_eq!(goes(how, &options, &[]).0, taken, "{how:?} {values:?}");
        }
    }
}

#[test]
fn the_first_window_scale_of_a_syn_counts() {
    for how in ONE {
        for (values, shift) in [([2, 1], 2), ([1, 2], 1), ([0, 2], 0), ([2, 0], 2)] {
            let options = [mss(&[100]), scale(&values)].concat();
            assert_eq!(
                goes(how, &options, &[]).1,
                100 << shift,
                "{how:?} {values:?}"
            );
        }
    }
}

#[test]
fn the_first_of_two_syns_counts() {
    for how in TWO {
        for (first, second) in [(100, 50), (50, 100), (0, 100)] {
            let options = |m| [mss(&[m]), scale(&[6])].concat();
            let largest = goes(how, &options(first), &options(second)).0;
            assert_eq!(largest, usize::from(first).max(48), "{how:?} {first}");
        }
        for (first, second) in [(2, 1), (1, 2), (0, 2)] {
            let options = |s| [mss(&[500]), scale(&[s])].concat();
            let all = goes(how, &options(first), &options(second)).1;
            assert_eq!(all, 100 << first, "{how:?} {first}");
        }
    }
}

/// A Window Scale only on the crossed SYN,ACK is not taken, and an MSS there
/// is not either.
#[test]
fn a_crossed_syn_ack_gives_no_option() {
    let options = [mss(&[50]), scale(&[2])].concat();
    let (largest, all) = goes(Open::Crossed, &mss(&[100]), &options);
    assert_eq!((largest, all), (100, 100));
}

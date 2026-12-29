//! CUBIC keeps 7/10 of the flight and, with fast convergence, 17/20 of the
//! window (RFC 9438 sections 4.6 and 4.7), rounded down, for every `u64`.

use fictionet_layer_tcp::{
    Congestion, Cubic, cubic_on_ece, cubic_on_loss, cubic_ssthresh, cubic_w_max_update,
};

const EDGES: [u64; 12] = [
    0,
    1,
    9,
    10,
    11,
    19,
    20,
    21,
    u64::MAX / 2,
    u64::MAX - 2,
    u64::MAX - 1,
    u64::MAX,
];

/// `x * num / den` rounded down, with a product that always fits.
fn share(x: u64, num: u128, den: u128) -> u64 {
    u64::try_from(u128::from(x) * num / den).expect("a share is no larger than the whole")
}

/// An MSS of 0 takes the lower bounds of the threshold and the window away.
#[test]
fn seven_tenths_of_the_flight() {
    let c = Congestion::new(0);
    for x in EDGES {
        let kept = share(x, 7, 10);
        assert_eq!(cubic_ssthresh(x, 0), kept, "{x}");
        let (lost, _) = cubic_on_loss(c, Cubic::INITIAL, x);
        assert_eq!((lost.cwnd, lost.ssthresh), (kept, kept), "{x}");
        let (marked, _) = cubic_on_ece(c, Cubic::INITIAL, x);
        assert_eq!((marked.cwnd, marked.ssthresh), (kept, kept), "{x}");
    }
}

/// Only a window below `W_max` is cut, so `u64::MAX` stays whole.
#[test]
fn seventeen_twentieths_of_the_window() {
    for x in EDGES {
        let kept = if x < u64::MAX { share(x, 17, 20) } else { x };
        assert_eq!(cubic_w_max_update(x, u64::MAX, true), kept, "{x}");
        assert_eq!(cubic_w_max_update(x, u64::MAX, false), x, "{x}");
        assert_eq!(cubic_w_max_update(x, x, true), x, "{x}");
    }
}

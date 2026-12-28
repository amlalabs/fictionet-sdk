//! A row whose last connection ended while it probed a closed window.

use fictionet_interface_streams::tcp::{TcpSetting, TcpState};
use fictionet_proto_tcp::tcp::flags::{ACK, RST};

use crate::end::End;
use crate::heap::made;
use crate::peer::{Peer, Says};

/// The next connection starts with no probe sent or owed: its probes and its
/// user timeout go as in a row used for the first time.
#[test]
fn the_next_connection_starts_without_the_last_ones_probe() {
    // The peer takes 100 octets and closes its window at `at`; 100 wait.
    let stalls = |p: &mut Peer, first: u32, at: u64| {
        p.end.set(at, TcpSetting::UserTimeoutMs(5000));
        p.end.send(&[7; 100]);
        assert_eq!(p.hears_one(at).text, 100);
        let una = first.wrapping_add(100);
        p.tells(at, una, 0);
        p.end.send(&[8; 100]);
        p.hears_nothing(at);
        una
    };
    let (mut p, first) = Peer::accepted(End::listens(made(32_768, 616), 1), 1);
    p.end.set(1, TcpSetting::Reports(true));
    let una = stalls(&mut p, first, 1);
    assert_eq!(p.times(una, 2, false), (vec![1001, 2001], None));
    // The third probe is due when the reset comes.
    let reset = Says {
        ahead: 0,
        flags: RST | ACK,
        ack: una,
        window: 0,
        text: &[],
    };
    p.says(4001, reset);
    assert_eq!(p.end.state(), None);
    let (mut p, first) = Peer::accepted(p.end.listens_again(4100), 4100);
    assert_eq!(p.end.state(), Some(TcpState::Established));
    let una = stalls(&mut p, first, 4100);
    let times = (vec![5100, 6100, 8100], Some(10_100));
    assert_eq!(p.times(una, 100, false), times);
}

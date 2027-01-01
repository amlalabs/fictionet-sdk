//! What may go has gone once `prepare` answers none (RFC 9293 sections 3.8.6.2.1,
//! 3.10.1, 3.10.4 and 3.10.7.2; RFC 6298 section 5). Every step is a call the
//! stack makes, and the peer is written by hand, so each test reads what the
//! host owes from the segments alone.

use crate::common::two_hosts::address;
use crate::common::{
    B_TO_A, F_ACK, F_FIN, F_RST, F_SYN, Host, bytes_of, flags_of, made, prepare, pull, seq_of,
    text_len,
};
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_datagrams::{Datagram, DatagramEndpoints, Specific, Up, Upward};
use fictionet_interface_packets::LinkCast;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_proto_tcp::segment::{Outgoing, Summary};

pub(super) const PEER_ISS: u32 = 5_000;

pub(super) fn dial(host: &mut Host, now: u64) -> TcpName {
    let open = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::v4(address(0)),
        local_port: 10_000,
        remote_address: Address::v4(address(1)),
        remote_port: 80,
    };
    let TcpHostAnswer::Named(name) = host.host_call(now, open) else {
        panic!("the OPEN is taken")
    };
    name
}

/// The segment `out` of the peer comes to the host.
pub(super) fn arrive(a: &mut Host, now: u64, out: &Outgoing, text: &[u8]) {
    arrive_bytes(a, now, &bytes_of(&B_TO_A, out, text));
}

/// The segment `bytes` of the peer comes to the host.
pub(super) fn arrive_bytes(a: &mut Host, now: u64, bytes: &[u8]) {
    let endpoints = DatagramEndpoints::V4 {
        source: address(1),
        destination: address(0),
    };
    let d = Datagram {
        endpoints,
        traffic_class: 0,
        delivery: endpoints.delivery(LinkCast::Unicast, false),
        source_class: endpoints.source_class(false, false),
        packet: bytes,
        start: 0,
        end: bytes.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
        options_start: 20,
        options_apart: 0,
    };
    let up = Up::Upward(Upward::Transport { protocol: 6, d });
    let _ = Takes::arrive(a, now, up);
}

/// One host that dialled a peer written by hand.
struct Rig {
    a: Host,
    name: TcpName,
    now: u64,
    /// The host's SND.NXT, from its segments.
    next: u32,
    /// The octets given to SEND and not sent.
    queued: usize,
}

impl Rig {
    /// The handshake, with the window `window` on the peer's SYN,ACK.
    fn new(window: u16) -> Self {
        let mut a = made(1 << 16, 21);
        let name = dial(&mut a, 1);
        let mut rig = Self {
            a,
            name,
            now: 1,
            next: 0,
            queued: 0,
        };
        let syn = rig.pull().expect("the SYN");
        assert_ne!(flags_of(&syn) & F_SYN, 0);
        rig.peer(PEER_ISS, F_SYN, window, &[]);
        rig.pull_all();
        rig
    }

    /// The next segment the host sends.
    fn pull(&mut self) -> Option<Vec<u8>> {
        let mut out = vec![0u8; 2048];
        let (n, _) = pull(&mut self.a, &mut out, self.now)?;
        out.truncate(n);
        let text = text_len(&out);
        let took = text as u32 + u32::from(flags_of(&out) & (F_SYN | F_FIN) != 0);
        if took > 0 {
            self.next = seq_of(&out).wrapping_add(took);
        }
        self.queued -= text;
        Some(out)
    }

    fn pull_all(&mut self) -> usize {
        let mut octets = 0;
        while let Some(s) = self.pull() {
            octets += text_len(&s);
        }
        octets
    }

    /// A segment of the peer that acknowledges all the host sent.
    fn peer(&mut self, seq: u32, flags: u8, window: u16, text: &[u8]) {
        let out = Outgoing {
            source_port: 80,
            destination_port: 10_000,
            sequence: seq,
            acknowledgment: self.next,
            flags: flags | F_ACK,
            window,
            urgent: 0,
            options: Summary::absent(),
        };
        arrive(&mut self.a, self.now, &out, text);
    }

    fn call(&mut self, call: TcpHostCall) {
        assert_eq!(self.a.host_call(self.now, call), TcpHostAnswer::Taken);
    }

    fn send(&mut self, count: usize) {
        let (name, urgent) = (self.name, false);
        self.call(TcpHostCall::SendWritten {
            name,
            count,
            urgent,
        });
        self.queued += count;
    }

    /// `prepare` has a segment, and the layer below puts it off. The host then has
    /// none, and says that it waits.
    fn put_off(&mut self) {
        assert!(prepare(&mut self.a, self.now).is_some());
        Layer::deferred(&mut self.a, self.now);
        assert!(prepare(&mut self.a, self.now).is_none());
        assert!(self.a.waits_below());
    }
}

/// A segment to a port of the host with no connection, which owes a reset.
fn stray(a: &mut Host, now: u64) {
    let out = Outgoing {
        source_port: 81,
        destination_port: 9,
        sequence: 1,
        acknowledgment: 7,
        flags: F_ACK,
        window: 100,
        urgent: 0,
        options: Summary::absent(),
    };
    arrive(a, now, &out, &[]);
}

/// Data by each rule of RFC 9293 section 3.8.6.2.1 goes, or waits for the layer
/// below: a segment of the peer's MSS, all that is queued, half the largest window.
#[test]
fn data_goes_or_is_put_off() {
    for (window, count, first) in [(60_000, 2_000, 536), (60_000, 100, 100), (400, 500, 400)] {
        for put_off in [false, true] {
            let mut rig = Rig::new(window);
            rig.send(count);
            if put_off {
                rig.put_off();
                rig.now += 1;
            }
            let s = rig.pull().expect("the data");
            assert_eq!(text_len(&s), first);
            assert!(!rig.a.waits_below());
        }
    }
}

/// RFC 9293 section 3.10.4: the FIN after CLOSE goes, or waits for the layer below.
/// With a window of zero it waits for the persist timer.
#[test]
fn a_fin_goes_or_is_put_off() {
    for put_off in [false, true] {
        let mut rig = Rig::new(60_000);
        rig.call(TcpHostCall::Close { name: rig.name });
        if put_off {
            rig.put_off();
            rig.now += 1;
        }
        let s = rig.pull().expect("the FIN");
        assert_ne!(flags_of(&s) & F_FIN, 0);
    }
    let mut rig = Rig::new(0);
    rig.call(TcpHostCall::Close { name: rig.name });
    assert!(rig.pull().is_none() && !rig.a.waits_below());
}

/// RFC 9293 sections 3.10.1 and 3.10.7.2: the first SYN of a dial and the SYN,ACK of
/// a listener go, or wait for the layer below.
#[test]
fn a_first_syn_goes_or_is_put_off() {
    for listens in [false, true] {
        for put_off in [false, true] {
            let mut a = made(1 << 12, 3);
            if listens {
                let open = TcpHostCall::OpenPassive {
                    row: 0,
                    local_port: 9,
                    bound: TcpBound::Any,
                };
                assert!(matches!(a.host_call(0, open), TcpHostAnswer::Named(_)));
                let syn = Outgoing {
                    source_port: 81,
                    destination_port: 9,
                    sequence: 1,
                    acknowledgment: 0,
                    flags: F_SYN,
                    window: 100,
                    urgent: 0,
                    options: Summary::absent(),
                };
                arrive(&mut a, 0, &syn, &[]);
            } else {
                let _ = dial(&mut a, 0);
            }
            if put_off {
                assert!(prepare(&mut a, 0).is_some());
                Layer::deferred(&mut a, 0);
                assert!(prepare(&mut a, 0).is_none() && a.waits_below());
            }
            let mut out = [0u8; 256];
            let _ = pull(&mut a, &mut out, u64::from(put_off)).expect("the SYN");
            let flags = if listens { F_SYN | F_ACK } else { F_SYN };
            assert_eq!(flags_of(&out) & (F_SYN | F_ACK), flags);
        }
    }
}

/// A reset put off holds the later ones to the same host, the reset of an ABORT too,
/// while the segments of connections go.
#[test]
fn a_reset_put_off_holds_those_to_the_same_host() {
    let mut rig = Rig::new(60_000);
    stray(&mut rig.a, rig.now);
    rig.put_off();
    rig.send(100);
    assert_eq!(rig.pull_all(), 100);
    assert!(rig.a.waits_below());
    // More than the queue of the host holds, and then the reset of an ABORT.
    for _ in 0..64 {
        stray(&mut rig.a, rig.now);
    }
    rig.call(TcpHostCall::Abort { name: rig.name });
    assert!(rig.pull().is_none() && rig.a.waits_below());
    rig.now += 1;
    let mut resets = Vec::new();
    while let Some(s) = rig.pull() {
        assert_ne!(flags_of(&s) & F_RST, 0);
        resets.push(seq_of(&s));
    }
    assert!(resets.len() > 1 && !rig.a.waits_below());
    assert_eq!((resets[0], resets.last()), (7, Some(&rig.next)));
}

/// RFC 6298 rules (2.1) and (5.5): while nothing comes back, the SYN of a dial that the
/// layer below never put off goes again after a second, then after twice the time,
/// up to a minute (rule (2.5)).
#[test]
fn a_syn_goes_again_in_time() {
    let mut a = made(1 << 12, 3);
    let _ = dial(&mut a, 0);
    let (mut now, mut times) = (0, Vec::new());
    let mut out = [0u8; 256];
    loop {
        while pull(&mut a, &mut out, now).is_some() {
            times.push(now);
        }
        let wake = Layer::wake(&a);
        if wake == u64::MAX {
            break;
        }
        now = wake;
    }
    assert!(times.len() > 6);
    for (n, pair) in times.windows(2).enumerate() {
        assert_eq!(pair[1] - pair[0], (1_000 << n).min(60_000));
    }
}

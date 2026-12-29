//! When the program names a host and the link does not take the pair for want
//! of a place, eight other addresses hold the places: each has a pair in use,
//! a lookup with no answer, or a request less than a second old.

use std::collections::BTreeSet;

use super::accept_wire::Wire;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::time::Instant;
use fictionet_net::{Limits, Net, OwnedNet};

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
/// The host named at the end of every run.
const NEW: u8 = 200;

/// What can happen to a host's address, 10.0.0.`host`.
#[derive(Clone, Copy, Debug)]
enum Did {
    /// The program sends it a datagram.
    Send(u8),
    /// It answers the requests for it that went.
    Answers(u8),
    /// It asks for this host's link address.
    Asks(u8),
    /// The program names its link address.
    Named(u8),
    /// 10.0.0.103 becomes the broadcast address of a network of this host.
    Broadcast,
    /// Time passes, in milliseconds.
    Wait(i64),
}

const fn mac(host: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, host]
}

/// An ARP packet of the host, to this one.
fn arp(host: u8, op: u8) -> Vec<u8> {
    let mut frame = [
        &OURS[..],
        &mac(host),
        &[8, 6, 0, 1, 8, 0, 6, 4, 0, op],
        &mac(host),
    ]
    .concat();
    frame.extend([10, 0, 0, host]);
    frame.extend(OURS);
    frame.extend([10, 0, 0, 1]);
    frame.resize(60, 0);
    frame
}

struct Host {
    net: OwnedNet,
    wire: Wire,
    ms: i64,
    /// Every request that went, as (time, host).
    asked: Vec<(i64, u8)>,
    /// Requests that went since the host's last pair or failure.
    open: Vec<(i64, u8)>,
    /// Every host a pair was given for.
    pairs: BTreeSet<u8>,
}

impl Host {
    fn after(script: &[Did]) -> Self {
        let mut wire = Wire::new(Medium::Ethernet);
        let hardware = HardwareAddress::Ethernet(EthernetAddress(OURS));
        let mut net = Net::builder(
            hardware,
            super::secrets_of(7, 1),
            Limits::new()
                .neighbors(8)
                .tcp_sockets(1)
                .tcp_receive_bytes(4096)
                .tcp_send_bytes(4096)
                .udp_sockets(64)
                .udp_datagrams(4)
                .udp_queue_bytes(2048),
        )
        .build(&mut wire, Instant::ZERO)
        .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        let mut host = Self {
            net,
            wire,
            ms: 0,
            asked: Vec::new(),
            open: Vec::new(),
            pairs: BTreeSet::new(),
        };
        host.poll();
        for did in script {
            host.step(*did);
        }
        host
    }

    /// Polls while the network asks for this time; answers the frames sent.
    fn poll(&mut self) -> Vec<Vec<u8>> {
        let now = Instant::from_millis(self.ms);
        for _ in 0..80 {
            self.net.poll(now, &mut self.wire);
            if self.net.poll_at(now).is_none_or(|due| due > now) {
                break;
            }
        }
        // Three requests and a second with no answer end a lookup.
        let ended: Vec<u8> = (2..=255)
            .filter(|h| {
                let of: Vec<_> = self.open.iter().filter(|x| x.1 == *h).collect();
                of.len() == 3 && of[2].0 + 1000 <= self.ms
            })
            .collect();
        self.open.retain(|x| !ended.contains(&x.1));
        let sent = std::mem::take(&mut self.wire.tx);
        for f in sent.iter().filter(|f| f[12..14] == [8, 6] && f[21] == 1) {
            self.asked.push((self.ms, f[41]));
            self.open.push((self.ms, f[41]));
        }
        sent
    }

    fn mapped(&mut self, host: u8) {
        self.pairs.insert(host);
        self.open.retain(|x| x.1 != host);
    }

    fn step(&mut self, did: Did) {
        match did {
            Did::Send(h) => self.send(h),
            Did::Answers(h) => {
                if self.open.iter().any(|x| x.1 == h) {
                    self.wire.rx.push(arp(h, 2));
                    self.mapped(h);
                }
            }
            Did::Asks(h) => {
                self.wire.rx.push(arp(h, 1));
                self.mapped(h);
            }
            Did::Named(h) => {
                self.net
                    .learn_neighbor([10, 0, 0, h].into(), EthernetAddress(mac(h)));
                self.mapped(h);
            }
            Did::Broadcast => {
                let own = [(1, 24), (97, 29)];
                let own = own.map(|(h, n)| Cidr::new(Address::V4([10, 0, 0, h]), n).unwrap());
                self.net.set_ip_addrs(&own).unwrap();
                self.open.retain(|x| x.1 != 103);
                self.pairs.remove(&103);
            }
            Did::Wait(ms) => {
                let end = self.ms + ms;
                while self.ms < end {
                    self.ms = end.min(self.ms + 50);
                    self.poll();
                }
            }
        }
        self.poll();
    }

    fn send(&mut self, host: u8) {
        let socket = self.net.bind_udp(LocalPort::Any).unwrap();
        let to = Endpoint::new(Address::V4([10, 0, 0, host]), 53);
        let _ = self.net.udp_mut(&socket).send_to(b"anyone", to);
        self.net.close(socket).unwrap();
    }

    /// Whether a datagram for the host goes at once to its link address.
    fn holds(mut self, host: u8) -> bool {
        self.poll();
        self.send(host);
        let sent = self.poll();
        let asked = sent
            .iter()
            .any(|f| f[12..14] == [8, 6] && f[21] == 1 && f[41] == host);
        !asked
            && sent
                .iter()
                .any(|f| f[..6] == mac(host) && f[12..14] == [8, 0])
    }
}

/// The addresses that hold a place when `script` has run.
fn holders(script: &[Did]) -> (BTreeSet<u8>, [usize; 3]) {
    let host = Host::after(script);
    let ms = host.ms;
    let pair: BTreeSet<u8> = host
        .pairs
        .iter()
        .copied()
        .filter(|h| *h != NEW && Host::after(script).holds(*h))
        .collect();
    let open: BTreeSet<u8> = host
        .open
        .iter()
        .map(|x| x.1)
        .filter(|h| !pair.contains(h))
        .collect();
    let recent: BTreeSet<u8> = host
        .asked
        .iter()
        .filter(|x| ms < x.0 + 1000)
        .map(|x| x.1)
        .filter(|h| !pair.contains(h) && !open.contains(h))
        .collect();
    let kinds = [pair.len(), open.len(), recent.len()];
    (&(&pair | &open) | &recent, kinds)
}

/// Whether the pair the program names at the end is taken; if not, eight
/// other addresses hold the places.
fn named_at_the_end(script: &[Did]) -> Option<[usize; 3]> {
    let mut all = script.to_vec();
    all.push(Did::Named(NEW));
    if Host::after(&all).holds(NEW) {
        return None;
    }
    let (others, kinds) = holders(script);
    assert!(others.len() >= 8, "{kinds:?} {others:?} after {script:?}");
    Some(kinds)
}

fn silent(from: u8, n: u8) -> Vec<Did> {
    (from..from + n).map(Did::Send).collect()
}

fn live(from: u8, n: u8) -> Vec<Did> {
    (from..from + n)
        .flat_map(|h| [Did::Send(h), Did::Answers(h)])
        .collect()
}

#[test]
fn each_mix_of_eight_leaves_no_place() {
    for n in 0..=8 {
        let mut script = [live(100, n), silent(120, 8 - n)].concat();
        assert_eq!(
            named_at_the_end(&script),
            Some([n.into(), (8 - n).into(), 0]),
            "{n} pairs"
        );
        script.push(Did::Wait(1500));
        assert_eq!(
            named_at_the_end(&script),
            Some([n.into(), (8 - n).into(), 0]),
            "{n} pairs, later"
        );
        script.push(Did::Wait(1600));
        assert_eq!(
            named_at_the_end(&script).is_some(),
            n == 8,
            "{n} pairs, the others failed"
        );
    }
}

#[test]
fn a_known_host_and_one_looked_up_are_taken_with_no_place_free() {
    let script = [live(100, 4), silent(120, 4), vec![Did::Wait(1200)]].concat();
    for h in [100, 121] {
        let mut all = script.clone();
        all.push(Did::Named(h));
        assert!(Host::after(&all).holds(h), "{h}");
    }
}

/// A host that asked first loses its place to a lookup, and is then named
/// while eight answered lookups hold the places.
#[test]
fn a_host_that_lost_its_place_is_not_taken_again() {
    let mut script = vec![Did::Asks(NEW), Did::Wait(1100)];
    script.extend(live(100, 8));
    for wait in [100, 1500, 30_000] {
        let mut script = script.clone();
        script.push(Did::Wait(wait));
        assert_eq!(
            named_at_the_end(&script),
            Some([8, 0, 0]),
            "after {wait} ms"
        );
    }
}

/// One of eight hosts asked for has the broadcast address of a network set
/// since. Its place is kept till the request is a second old.
#[test]
fn a_request_for_an_address_now_a_broadcast_keeps_the_place_for_its_second() {
    for (wait, taken) in [(0, false), (900, false), (1000, true)] {
        let script = [silent(100, 8), vec![Did::Broadcast, Did::Wait(wait)]].concat();
        let holders = (!taken).then_some([0, 7, 1]);
        assert_eq!(named_at_the_end(&script), holders, "after {wait} ms");
    }
}

#[test]
fn random_runs_have_eight_holders() {
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        (x >> 20) % n
    };
    let mut seen = std::collections::BTreeMap::new();
    let mut taken = 0;
    for _ in 0..20_000 {
        let mut script = Vec::new();
        for _ in 0..8 + next(30) {
            let h = 100 + next(12) as u8;
            script.push(match next(13) {
                0..=4 => Did::Send(h),
                5..=6 => Did::Answers(h),
                7 => Did::Asks(h),
                8 => Did::Named(h),
                9 => Did::Wait(1 + next(90) as i64),
                10 => Did::Wait(100 * next(12) as i64),
                11 if next(4) == 0 => Did::Broadcast,
                _ => Did::Wait([999, 1000, 1001, 3000, 61_000][next(5) as usize]),
            });
        }
        match named_at_the_end(&script) {
            Some(kinds) => *seen.entry(kinds).or_insert(0) += 1,
            None => taken += 1,
        }
    }
    println!("taken {taken}; not taken, by [pairs, open, recent]: {seen:?}");
}

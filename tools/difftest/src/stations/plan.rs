//! What a seed draws.

use std::net::{IpAddr, Ipv6Addr};

use fictionet_difftest_guest::GUEST_V4;

use super::frames;
use crate::dst::plan::Rng;
use crate::scenarios::peer_host;
use crate::stack::HostConfig;

/// The host's IPv6 address, which it tests at the start of the run (RFC 4862
/// 5.4). A Linux guest has another one too.
pub const HOST_V6: Ipv6Addr = Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 5);
/// The port with a listener, and one without.
pub const OPEN: u16 = 7100;
const SHUT: u16 = 7101;

/// When the test of the address is over: a random delay of at most
/// `MAX_RTR_SOLICITATION_DELAY` (1 s) and `RetransTimer` (1 s), and room.
pub const TESTED_US: i64 = 3_000_000;
/// The items come in this time after that.
const ITEMS_US: u64 = 6_000_000;
/// How long the run goes on after the last item.
const AFTER_US: i64 = 15_000_000;
/// How late the last fragment of an unfinished packet is: the longest time that
/// RFC 1122 3.3.2 recommends to wait for it is 120 s, and for IPv6 it is 60 s
/// (RFC 8200 4.5).
const LATE_US: i64 = 125_000_000;

/// A station that the program talks to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Station {
    /// Its address.
    pub address: IpAddr,
    /// How long it takes to answer for it, in microseconds; `None`: it never
    /// does.
    pub answers: Option<i64>,
}

/// What goes wrong, or not, while the host tests its IPv6 address. The times are
/// from its first solicitation, in microseconds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Test {
    /// The bursts of a router's advertisements.
    pub bursts: Vec<Burst>,
    /// When another station says that the address is its own.
    pub claimed: Option<i64>,
}

/// Router Advertisements at one instant, each with another hop limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Burst {
    /// When.
    pub at: i64,
    /// How many.
    pub count: u8,
    /// The `RetransTimer` of the last one, in milliseconds: it has the host end
    /// its test sooner (RFC 4861 6.3.4, RFC 4862 5.4). The others, and this one if
    /// it is 0, leave the time open.
    pub retrans_ms: u32,
}

/// One thing that the harness or the program does.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum What {
    /// The program sends a datagram to this station.
    Say(usize),
    /// This station sends an Echo Request, in one fragment for each of these
    /// ECN codepoints.
    Ping(usize, Vec<u8>),
    /// Strangers send a SYN each, from the address of this number on.
    Strangers {
        /// Over IPv6.
        v6: bool,
        /// How many.
        count: u16,
        /// How long after one the next comes, in microseconds.
        every_us: i64,
        /// The first one's number.
        first: u16,
        /// Whether a program listens on the port.
        is_open: bool,
    },
}

/// When it does so, in microseconds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Item {
    /// When.
    pub at: i64,
    /// What.
    pub what: What,
}

/// An Echo Request in fragments, of which one comes only when a host must have
/// given up the others (RFC 1122 3.3.2, RFC 8200 4.5). It is the last item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unfinished {
    /// The station that sends it.
    pub from: usize,
    /// How many fragments it has.
    pub count: usize,
    /// The one that is late.
    pub late: usize,
}

/// A run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    /// Its seed.
    pub seed: u64,
    /// The host runs only at multiples of this time, as one with a busy program
    /// does; 0: whenever it has to. A guest runs as it likes.
    pub busy_us: i64,
    /// While the address is tested.
    pub test: Test,
    /// The stations.
    pub stations: Vec<Station>,
    /// What happens after that, in order.
    pub items: Vec<Item>,
    /// What comes a second after the last of them.
    pub unfinished: Option<Unfinished>,
}

impl Plan {
    /// The plan of `seed`.
    #[must_use]
    pub fn draw(seed: u64) -> Self {
        let mut rng = Rng::new(seed ^ 0x57a7_1045);
        let busy_us = if rng.chance(50) {
            0
        } else {
            rng.log(1_000, 200_000) as i64
        };
        let test = Test::draw(&mut rng);
        let stations: Vec<Station> = (0..rng.range(2, 6) as u8)
            .map(|n| Station {
                address: frames::station(rng.chance(50), 20 + n),
                answers: (!rng.chance(35)).then(|| match rng.range(0, 2) {
                    0 => 0,
                    _ => rng.log(100, 900_000) as i64,
                }),
            })
            .collect();
        let mut items: Vec<Item> = (0..rng.range(1, 24))
            .map(|_| Item {
                at: TESTED_US + rng.range(0, ITEMS_US) as i64,
                what: What::draw(&mut rng, stations.len()),
            })
            .collect();
        items.sort_by_key(|item| item.at);
        let unfinished = rng.chance(30).then(|| {
            let count = rng.range(2, 4);
            Unfinished {
                from: rng.range(0, stations.len() as u64 - 1) as usize,
                count: count as usize,
                late: rng.range(0, count - 1) as usize,
            }
        });
        Self {
            seed,
            busy_us,
            test,
            stations,
            items,
            unfinished,
        }
    }

    /// The host of this run, for a stack of this process.
    #[must_use]
    pub fn host(&self) -> HostConfig {
        HostConfig {
            addresses: vec![(GUEST_V4.into(), 24), (HOST_V6.into(), 64)],
            ..peer_host(self.seed)
        }
    }

    /// When the run ends.
    #[must_use]
    pub fn end(&self) -> i64 {
        self.last() + AFTER_US + self.unfinished.map_or(0, |_| LATE_US)
    }

    /// When the last item comes.
    fn last(&self) -> i64 {
        self.items.last().map_or(TESTED_US, |item| item.at)
    }

    /// The fragments of the unfinished Echo Request, each with its time.
    #[must_use]
    pub fn pieces(&self) -> Vec<(i64, Vec<u8>)> {
        let Some(it) = self.unfinished else {
            return Vec::new();
        };
        let at = self.last() + 1_000_000;
        let marks = vec![0; it.count];
        let all = frames::ping(self.stations[it.from].address, frames::UNFINISHED, &marks);
        (all.into_iter().enumerate())
            .map(|(n, frame)| (if n == it.late { at + LATE_US } else { at }, frame))
            .collect()
    }

    /// The shortest `RetransTimer` that the host may have, in microseconds.
    #[must_use]
    pub fn retrans_us(&self) -> i64 {
        let told = self.test.bursts.iter().map(|burst| burst.retrans_ms);
        let least = told.filter(|ms| *ms != 0).min().unwrap_or(1_000);
        i64::from(least) * 1_000
    }

    /// Whether the host gets the Ethernet address of `station`: it asks three times
    /// (RFC 4861 10, `MAX_MULTICAST_SOLICIT`), and gives up a `RetransTimer` after
    /// the last. A busy one reads the answer at its next turn. For IPv4 no RFC says
    /// how long it asks; no station takes 1 s.
    #[must_use]
    pub fn is_live(&self, station: &Station) -> bool {
        let most = if station.address.is_ipv6() {
            3 * self.retrans_us()
        } else {
            1_000_000
        };
        station
            .answers
            .is_some_and(|after| after + self.busy_us < most)
    }

    /// The frames during the test, each with its time from the first
    /// solicitation.
    #[must_use]
    pub fn during_test(&self) -> Vec<(i64, Vec<u8>)> {
        let mut all = Vec::new();
        for burst in &self.test.bursts {
            for left in (0..burst.count).rev() {
                let hop_limit = all.len() as u8 + 1;
                let retrans_ms = if left == 0 { burst.retrans_ms } else { 0 };
                let message = frames::advertisement(hop_limit, retrans_ms);
                all.push((burst.at, message));
            }
        }
        if let Some(at) = self.test.claimed {
            all.push((at, frames::claim()));
        }
        all
    }

    /// The answer of the station at `address` to the host's address `to`, and how
    /// long it takes.
    #[must_use]
    pub fn answer(&self, address: IpAddr, to: IpAddr) -> Option<(i64, Vec<u8>)> {
        let station = self.stations.iter().find(|s| s.address == address)?;
        Some((station.answers?, frames::answer(address, to)))
    }

    /// The frames that item `at` puts on the link, each with its time.
    #[must_use]
    pub fn frames(&self, at: usize) -> Vec<(i64, Vec<u8>)> {
        let item = &self.items[at];
        match &item.what {
            What::Say(_) => Vec::new(),
            What::Ping(from, marks) => {
                let all = frames::ping(self.stations[*from].address, at, marks);
                all.into_iter().map(|frame| (item.at, frame)).collect()
            }
            What::Strangers {
                v6,
                count,
                every_us,
                first,
                is_open,
            } => {
                let port = if *is_open { OPEN } else { SHUT };
                (0..*count)
                    .map(|k| {
                        let at = item.at + i64::from(k) * every_us;
                        (at, frames::syn(*v6, first + k, port))
                    })
                    .collect()
            }
        }
    }
}

impl Test {
    fn draw(rng: &mut Rng) -> Self {
        let when = |rng: &mut Rng| match rng.range(0, 2) {
            // About when the test ends.
            0 => 1_000_000,
            1 => rng.range(900_000, 1_100_000) as i64,
            _ => rng.range(0, 1_500_000) as i64,
        };
        let bursts = if rng.chance(40) { 0 } else { rng.range(1, 3) };
        Self {
            bursts: (0..bursts)
                .map(|_| Burst {
                    at: when(rng),
                    count: rng.log(1, 40) as u8,
                    retrans_ms: if rng.chance(70) {
                        0
                    } else {
                        rng.log(100, 1_000) as u32
                    },
                })
                .collect(),
            claimed: rng.chance(15).then(|| rng.range(0, 900_000) as i64),
        }
    }
}

impl What {
    fn draw(rng: &mut Rng, stations: usize) -> Self {
        let station = rng.range(0, stations as u64 - 1) as usize;
        match rng.weighted(&[5, 5, 1]) {
            0 => Self::Say(station),
            1 => {
                // Most often of one codepoint, as from one sender, with the
                // marks of a router on some (RFC 3168 5.3).
                let sent = rng.range(0, 2) as u8;
                let marks = (0..rng.range(1, 4))
                    .map(|_| match rng.range(0, 9) {
                        0..=6 => sent,
                        7..=8 => 3,
                        _ => rng.range(0, 2) as u8,
                    })
                    .collect();
                Self::Ping(station, marks)
            }
            _ => Self::Strangers {
                v6: rng.chance(50),
                count: rng.log(1, 300) as u16,
                every_us: if rng.chance(50) {
                    0
                } else {
                    rng.log(1_000, 50_000) as i64
                },
                first: rng.range(0, 1_000) as u16,
                is_open: rng.chance(50),
            },
        }
    }
}

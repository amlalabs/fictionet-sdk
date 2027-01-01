//! Two TCP hosts of a few places each, driven at random through the calls a
//! stack makes: `Tcp::host_call`, `Tcp::settle`, and the layer's `arrive`,
//! `pull`, `prepare` and `emit`. Each step makes one call and says what it was,
//! what it answered, and the state of every place before it. The tests that
//! check what the calls answer read the steps.

use std::collections::VecDeque;

use fictionet_core::Address;
use fictionet_core::layer::{Pulled, Takes};
use fictionet_interface_datagrams::{Datagram, DatagramEndpoints, Specific, Up, Upward};
use fictionet_interface_packets::LinkCast;
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpRowReport, TcpSetting, TcpState, TcpStatus,
};

use super::{
    A, A_TO_B, B, B_TO_A, F_ACK, F_FIN, F_PSH, F_RST, F_SYN, Host, fix, made_rows, pull,
    quoted_error,
};

/// The places of each host. The driver also asks for the place after them.
pub const PLACES: usize = 3;
/// The octets of each buffer.
pub const BYTES: usize = 512;
/// A port nothing opens.
pub const CLOSED_PORT: u16 = 999;

/// One step: the call and what it answered.
#[derive(Clone, Debug)]
pub enum Did {
    /// A call of the application.
    Called(TcpHostCall, TcpHostAnswer),
    /// `Tcp::settle` of a place.
    Settled(usize, bool),
    /// A pull of the reports TCP owes.
    Pulled(Option<TcpRowReport>),
    /// A segment sent.
    Sent(Vec<u8>),
    /// A segment that arrived.
    Took(Vec<u8>),
    /// An ICMP error about the last segment sent arrived.
    Icmp,
    /// The clock moved on.
    Later,
}

/// What a host holds, as its public reads say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seen {
    pub states: Vec<Option<TcpState>>,
    pub unread: Vec<usize>,
    /// STATUS of the last name each place gave.
    pub status: Vec<Option<TcpStatus>>,
}

pub struct World {
    pub now: u64,
    pub hosts: [Host; 2],
    /// Segments on the way to each host.
    pub wire: [VecDeque<Vec<u8>>; 2],
    /// Every name each host gave.
    pub names: [Vec<TcpName>; 2],
    last: [Option<Vec<u8>>; 2],
    /// The last segment each host sent.
    pub sent: [Option<Vec<u8>>; 2],
    draw: u64,
}

const fn to_host(h: usize) -> fictionet_proto_tcp::segment::Network {
    if h == 0 { B_TO_A } else { A_TO_B }
}

pub const fn address(h: usize) -> u32 {
    if h == 0 { A } else { B }
}

impl World {
    pub fn new(seed: u32) -> Self {
        Self {
            now: 1,
            hosts: [
                made_rows(PLACES, BYTES, seed),
                made_rows(PLACES, BYTES, seed.wrapping_mul(7) + 3),
            ],
            wire: [VecDeque::new(), VecDeque::new()],
            names: [Vec::new(), Vec::new()],
            last: [None, None],
            sent: [None, None],
            draw: u64::from(seed) * 0x9e37_79b9 + 0x5851_f42d,
        }
    }

    /// A number below `n` (xorshift64).
    pub fn below(&mut self, n: u64) -> u64 {
        self.draw ^= self.draw << 13;
        self.draw ^= self.draw >> 7;
        self.draw ^= self.draw << 17;
        self.draw % n
    }

    pub fn seen(&self, h: usize) -> Seen {
        let host = &self.hosts[h];
        Seen {
            states: (0..PLACES).map(|at| host.row_state(at)).collect(),
            unread: (0..PLACES).map(|at| host.row_unread(at)).collect(),
            status: (0..PLACES)
                .map(|at| {
                    let name = self.names[h].iter().rev().find(|n| n.row == at)?;
                    host.status(*name)
                })
                .collect(),
        }
    }

    /// A segment arrives at the host `h`.
    pub fn arrive(&mut self, h: usize, bytes: &[u8]) -> Did {
        let endpoints = DatagramEndpoints::V4 {
            source: address(1 - h),
            destination: address(h),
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
        let _ = Takes::arrive(
            &mut self.hosts[h],
            self.now,
            Up::Upward(Upward::Transport { protocol: 6, d }),
        );
        self.last[h] = Some(bytes.to_vec());
        Did::Took(bytes.to_vec())
    }

    /// An ACK for no connection arrives at the host `h`: it owes a reset.
    pub fn arrive_for_nothing(&mut self, h: usize) {
        let mut s = vec![0u8; 20];
        s[..2].copy_from_slice(&7u16.to_be_bytes());
        s[2..4].copy_from_slice(&CLOSED_PORT.to_be_bytes());
        s[4..8].copy_from_slice(&1u32.to_be_bytes());
        s[8..12].copy_from_slice(&9u32.to_be_bytes());
        s[12] = 5 << 4;
        s[13] = F_ACK;
        fix(&to_host(h), &mut s);
        let _ = self.arrive(h, &s);
    }

    /// The ICMP error of type 3, code `code`, that names the MTU `mtu`, about
    /// the last segment the host `h` sent.
    pub fn icmp(&mut self, h: usize, code: u8, mtu: u16) -> Did {
        let Some(sent) = self.sent[h].clone() else {
            return Did::Later;
        };
        let [high, low] = mtu.to_be_bytes();
        let mut packet = vec![3, code, 0, 0, 0, 0, high, low];
        let mut header = [0u8; 20];
        header[0] = 0x45;
        header[9] = 6;
        header[12..16].copy_from_slice(&address(h).to_be_bytes());
        header[16..20].copy_from_slice(&address(1 - h).to_be_bytes());
        packet.extend_from_slice(&header);
        let upper = packet.len() as u32;
        packet.extend_from_slice(&sent[..8]);
        let e = quoted_error(&packet[..], 0, upper, packet.len() as u32, 6);
        let _ = Takes::arrive(
            &mut self.hosts[h],
            self.now,
            Up::Upward(Upward::Error { protocol: 6, e }),
        );
        Did::Icmp
    }

    /// The next report the host `h` owes.
    pub fn pull_report(&mut self, h: usize) -> Option<TcpRowReport> {
        match Takes::pull(&mut self.hosts[h], self.now) {
            Pulled::Up(Notice::Report(r)) => Some(r),
            Pulled::Up(_) => panic!("a notice that is no report"),
            _ => None,
        }
    }

    /// The next segment the host `h` sends, if it owes one.
    pub fn send_one(&mut self, h: usize) -> Option<Vec<u8>> {
        let mut out = vec![0u8; 2048];
        let (n, _) = pull(&mut self.hosts[h], &mut out, self.now)?;
        out.truncate(n);
        self.sent[h] = Some(out.clone());
        Some(out)
    }

    pub fn call(&mut self, h: usize, call: TcpHostCall) -> TcpHostAnswer {
        let answer = self.hosts[h].host_call(self.now, call);
        if let TcpHostAnswer::Named(n) = answer {
            self.names[h].push(n);
        }
        answer
    }

    /// A name of the host `h`, most often one of its last.
    fn some_name(&mut self, h: usize) -> TcpName {
        let len = self.names[h].len() as u64;
        if len == 0 || self.below(40) == 0 {
            return TcpName {
                row: self.below(PLACES as u64 + 1) as usize,
                generation: 1000 + self.below(3),
            };
        }
        let far = self.below(8) == 0;
        let back = self.below(if far { len } else { len.min(3) });
        self.names[h][(len - 1 - back) as usize]
    }

    /// A place of the host, now and then the one after its last.
    fn some_place(&mut self) -> usize {
        let past = u64::from(self.below(20) == 0);
        self.below(PLACES as u64 + past) as usize
    }

    /// SEND of `data`, written in place as a caller writes it.
    pub fn send(&mut self, h: usize, name: TcpName, data: &[u8], urgent: bool) -> TcpHostAnswer {
        let mut left = data;
        if let Some((first, second)) = self.hosts[h].send_room(name) {
            for run in [first, second] {
                let n = run.len().min(left.len());
                run[..n].copy_from_slice(&left[..n]);
                left = &left[n..];
            }
        }
        let count = data.len();
        self.call(
            h,
            TcpHostCall::SendWritten {
                name,
                count,
                urgent,
            },
        )
    }

    /// RECEIVE of up to `count` octets: the octets ready before the call.
    pub fn receive(&mut self, h: usize, name: TcpName, count: usize) -> (Vec<u8>, TcpHostAnswer) {
        let (first, second) = self.hosts[h].readable(name);
        let ready = [first, second].concat();
        let answer = self.call(h, TcpHostCall::ReceiveRead { name, count });
        (ready, answer)
    }

    fn open(&mut self, h: usize) -> TcpHostCall {
        let row = self.some_place();
        if self.below(2) == 0 {
            return TcpHostCall::OpenPassive {
                row,
                local_port: 80 + self.below(2) as u16,
                bound: if self.below(4) == 0 {
                    TcpBound::V4(address(h))
                } else {
                    TcpBound::Any
                },
            };
        }
        let remote = match self.below(30) {
            0 => 0,
            1 => 0xe000_0001,
            2 => u32::MAX,
            _ => address(1 - h),
        };
        let remote_port = match self.below(12) {
            0 => 0,
            1 => CLOSED_PORT,
            n => 80 + (n % 2) as u16,
        };
        TcpHostCall::OpenActive {
            row,
            local_address: Address::v4(address(h)),
            local_port: 1000 + self.below(4) as u16,
            remote_address: Address::v4(remote),
            remote_port,
        }
    }

    /// The last segment the host `h` took, changed: a reset, a second SYN, a
    /// FIN, or as it was.
    fn forged(&mut self, h: usize) -> Option<Vec<u8>> {
        let mut s = self.last[h].clone()?;
        match self.below(4) {
            0 => s[13] = (s[13] | F_RST) & !(F_SYN | F_FIN | F_PSH),
            1 => s[13] = (s[13] | F_SYN) & !(F_ACK | F_FIN),
            2 => s[13] |= F_FIN,
            _ => {}
        }
        fix(&to_host(h), &mut s);
        Some(s)
    }

    /// One step at random: the host it was at, what that host held before,
    /// and what was done.
    pub fn step(&mut self) -> (usize, Seen, Did) {
        let h = self.below(2) as usize;
        let before = self.seen(h);
        let did = match self.below(100) {
            0..=9 => {
                let call = self.open(h);
                Did::Called(call, self.call(h, call))
            }
            10..=17 => {
                let name = self.some_name(h);
                let most = if self.below(4) == 0 { 700 } else { 60 };
                let data: Vec<u8> = (0..self.below(most)).map(|i| i as u8).collect();
                let urgent = self.below(10) == 0;
                let answer = self.send(h, name, &data, urgent);
                let count = data.len();
                let call = TcpHostCall::SendWritten {
                    name,
                    count,
                    urgent,
                };
                Did::Called(call, answer)
            }
            18..=25 => {
                let name = self.some_name(h);
                let count = self.below(100) as usize;
                let (_, answer) = self.receive(h, name, count);
                Did::Called(TcpHostCall::ReceiveRead { name, count }, answer)
            }
            26..=35 => {
                let name = self.some_name(h);
                let call = match self.below(9) {
                    0..=3 => TcpHostCall::Close { name },
                    4 | 5 => TcpHostCall::Abort { name },
                    6 => TcpHostCall::Release { name },
                    7 => TcpHostCall::Set {
                        name,
                        setting: TcpSetting::Nagle(self.below(2) == 0),
                    },
                    _ => TcpHostCall::Status { name },
                };
                Did::Called(call, self.call(h, call))
            }
            36..=45 => {
                let at = self.some_place();
                Did::Settled(at, self.hosts[h].settle(at))
            }
            46..=51 => Did::Pulled(self.pull_report(h)),
            52..=72 => match self.send_one(h) {
                Some(s) => {
                    match self.below(20) {
                        0 => {}
                        1 => {
                            self.wire[1 - h].push_back(s.clone());
                            self.wire[1 - h].push_back(s.clone());
                        }
                        _ => self.wire[1 - h].push_back(s.clone()),
                    }
                    Did::Sent(s)
                }
                None => Did::Later,
            },
            73..=91 => match self.wire[h].pop_front() {
                Some(s) => self.arrive(h, &s),
                None => Did::Later,
            },
            92 => match self.forged(h) {
                Some(s) => self.arrive(h, &s),
                None => Did::Later,
            },
            93 if self.below(3) == 0 => self.icmp(h, 3, 0),
            93 => {
                for _ in 0..=self.below(6) {
                    self.arrive_for_nothing(h);
                }
                Did::Later
            }
            _ => {
                self.now += match self.below(40) {
                    0 => 300_000,
                    1 | 2 => 5_000,
                    3..=8 => 250,
                    _ => 3,
                };
                Did::Later
            }
        };
        (h, before, did)
    }
}

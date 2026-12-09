//! The native replay of a trace.
//!
//! A trace's calls are made again on a host of this crate, each line written again from what that host answers and compared with
//! the line recorded. A trace whose every line comes back the same is a run
//! the native host makes from its inputs alone.

use std::borrow::ToOwned;
use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use fictionet_core::layer::{Layer, Rows, Takes};
use fictionet_core::{Address, CookieKey};
use fictionet_interface_datagrams::{Errored, IcmpMessage, Specific};
use fictionet_interface_streams::tcp::{TcpBound, TcpHopLimit, TcpHostCall, TcpName, TcpSetting};
use fictionet_proto_tcp::segment::Network;

use super::{Const, dbg, ends, errored, hex, host_answer, host_call, net, quiet, settings, unit};
use crate::{
    Algorithm, Arenas, Bound, Config, Conn, Ecn, Ends, Memory, NO_RESET, Nagle, Owed, RESETS,
    ReportSwitch, Run, Settings, Syns, Tcp, layout,
};

/// A row of the replay's hosts.
pub type Row = Conn<Vec<u8>, Vec<Run>>;

/// The memory of a host `Tcp::new` makes: every arena a vector.
pub struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Row>;
    type Owed = Vec<Owed>;
}

/// The row changes a trace makes (`seat`, `empty`, `count`).
trait Seats: Rows<Row> {
    fn seat(&mut self, at: usize, row: Row) -> Result<(), String>;
    fn empty(&mut self, at: usize) -> Result<(), String>;
    fn set_count(&mut self, n: usize) -> Result<(), String>;
}

impl Seats for Vec<Row> {
    fn seat(&mut self, at: usize, row: Row) -> Result<(), String> {
        let place = self.get_mut(at).ok_or("seat past the rows")?;
        *place = row;
        Ok(())
    }
    fn empty(&mut self, _at: usize) -> Result<(), String> {
        Err("a host Tcp::new makes has no empty places".to_owned())
    }
    fn set_count(&mut self, n: usize) -> Result<(), String> {
        if n == self.len() {
            Ok(())
        } else {
            Err("a host Tcp::new makes keeps its rows".to_owned())
        }
    }
}

/// What a replay found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Replayed {
    /// The lines replayed and found the same, the header included.
    pub same: usize,
    /// The lines of the trace.
    pub lines: usize,
    /// The first line that came back different, or could not be made:
    /// its number (from 1), the recorded line and what came back.
    pub differs: Option<(usize, String, String)>,
}

/// Replays `text`; see [`Replayed`].
#[must_use]
pub fn replay(text: &str) -> Replayed {
    quiet(|| replay_quiet(text))
}

fn replay_quiet(text: &str) -> Replayed {
    let lines: Vec<&str> = text.lines().filter(|l| !l.is_empty()).collect();
    let mut out = Replayed {
        same: 0,
        lines: lines.len(),
        differs: None,
    };
    let Some(first) = lines.first() else {
        return out;
    };
    let mut host = match header(first) {
        Ok(h) => h,
        Err(e) => {
            out.differs = Some((1, (*first).to_owned(), e));
            return out;
        }
    };
    out.same = 1;
    for (i, line) in lines.iter().enumerate().skip(1) {
        match step(&mut host, line) {
            Ok(again) if again == *line => out.same += 1,
            Ok(again) => {
                out.differs = Some((i + 1, (*line).to_owned(), again));
                return out;
            }
            Err(e) => {
                out.differs = Some((i + 1, (*line).to_owned(), e));
                return out;
            }
        }
    }
    out
}

// ---------------------------------------------------------------------
// Reading tokens.

struct Words<'a> {
    words: Vec<&'a str>,
    at: usize,
}

impl<'a> Words<'a> {
    fn new(line: &'a str) -> Self {
        Self {
            words: line.split(' ').collect(),
            at: 0,
        }
    }
    fn word(&mut self) -> Result<&'a str, String> {
        let w = self
            .words
            .get(self.at)
            .copied()
            .ok_or("the line ends too soon")?;
        self.at += 1;
        Ok(w)
    }
    fn num<T: core::str::FromStr>(&mut self) -> Result<T, String> {
        let w = self.word()?;
        w.parse().map_err(|_| format!("not a number: {w}"))
    }
    fn flag(&mut self) -> Result<bool, String> {
        Ok(self.num::<u8>()? == 1)
    }
    fn bytes(&mut self) -> Result<Vec<u8>, String> {
        octets(self.word()?)
    }
    fn net(&mut self) -> Result<Network, String> {
        match self.word()? {
            "N4" => Ok(Network::V4 {
                source: self.num()?,
                destination: self.num()?,
            }),
            "N6" => Ok(Network::V6 {
                source: wide(&self.bytes()?)?,
                destination: wide(&self.bytes()?)?,
            }),
            w => Err(format!("not a network: {w}")),
        }
    }
    fn ends(&mut self) -> Result<Ends, String> {
        Ok(Ends {
            network: self.net()?,
            local_port: self.num()?,
            remote_port: self.num()?,
        })
    }
    fn address(&mut self) -> Result<Address, String> {
        let w = self.word()?;
        if w.starts_with('x') {
            let b = octets(w)?;
            let a: [u8; 16] = b.try_into().map_err(|_| "a v6 address is 16 octets")?;
            Ok(Address::V6(a))
        } else {
            let a: u32 = w.parse().map_err(|_| format!("not an address: {w}"))?;
            Ok(Address::V4(a.to_be_bytes()))
        }
    }
    fn bound(&mut self) -> Result<Bound, String> {
        match self.word()? {
            "any" => Ok(Bound::Any),
            "v4" => Ok(Bound::V4(self.num()?)),
            "v6" => Ok(Bound::V6(wide(&self.bytes()?)?)),
            w => Err(format!("not a bound: {w}")),
        }
    }
    fn name(&mut self) -> Result<TcpName, String> {
        Ok(TcpName {
            row: self.num()?,
            generation: self.num()?,
        })
    }
    fn setting(&mut self) -> Result<TcpSetting, String> {
        Ok(match self.word()? {
            "nagle" => TcpSetting::Nagle(self.flag()?),
            "ts" => TcpSetting::Timestamps(self.flag()?),
            "ecn" => TcpSetting::Ecn(self.flag()?),
            "cubic" => TcpSetting::Cubic(self.flag()?),
            "ackdelay" => TcpSetting::AckDelayMs(self.num()?),
            "keepalive" => TcpSetting::KeepAliveMs(self.num()?),
            "keepaliveintvl" => TcpSetting::KeepAliveIntvlMs(self.num()?),
            "keepaliveprobes" => TcpSetting::KeepAliveProbes(self.num()?),
            "fintimeout" => TcpSetting::FinTimeoutMs(self.num()?),
            "usertimeout" => TcpSetting::UserTimeoutMs(self.num()?),
            "r2" => TcpSetting::R2Ms(self.num()?),
            "r1" => TcpSetting::R1Ms(self.num()?),
            "reports" => TcpSetting::Reports(self.flag()?),
            "tos" => TcpSetting::Tos(self.num()?),
            "hop" => match self.word()? {
                "default" => TcpSetting::HopLimit(TcpHopLimit::Default),
                w => TcpSetting::HopLimit(TcpHopLimit::Set(
                    w.parse().map_err(|_| format!("not a hop limit: {w}"))?,
                )),
            },
            "challengelimit" => TcpSetting::ChallengeAckLimit(self.num()?),
            "challengeinterval" => TcpSetting::ChallengeAckIntervalMs(self.num()?),
            w => return Err(format!("not a setting: {w}")),
        })
    }
    fn algorithm(&mut self) -> Result<Algorithm, String> {
        match self.word()? {
            "reno" => Ok(Algorithm::Reno),
            #[cfg(feature = "cubic")]
            "cubic" => Ok(Algorithm::Cubic),
            w => Err(format!("not an algorithm: {w}")),
        }
    }
    fn hop(&mut self) -> Result<Option<u8>, String> {
        match self.word()? {
            "-" => Ok(None),
            w => Ok(Some(
                w.parse().map_err(|_| format!("not a hop limit: {w}"))?,
            )),
        }
    }
    fn settings(&mut self) -> Result<Settings, String> {
        let mut settings = Settings {
            nagle: if self.flag()? { Nagle::On } else { Nagle::Off },
            r2_ms: self.num()?,
            user_timeout_ms: self.num()?,
            keep_alive_ms: self.num()?,
            fin_timeout_ms: self.num()?,
            reports: if self.flag()? {
                ReportSwitch::On
            } else {
                ReportSwitch::Off
            },
            tos: self.num()?,
            hop_limit: self.hop()?,
            offer_timestamps: self.flag()?,
            offer_ecn: if self.flag()? { Ecn::On } else { Ecn::Off },
            ack_delay_ms: self.num()?,
            algorithm: self.algorithm()?,
            challenge_limit: self.num()?,
            challenge_interval_ms: self.num()?,
            ..Settings::DEFAULT
        };
        if self.at < self.words.len() {
            settings.keep_alive_intvl_ms = self.num()?;
            settings.keep_alive_probes = self.num()?;
        }
        Ok(settings)
    }
}

fn octets(w: &str) -> Result<Vec<u8>, String> {
    let Some(h) = w.strip_prefix('x') else {
        return Err(format!("not an octet string: {w}"));
    };
    if h.len() % 2 != 0 {
        return Err("odd hex length".to_owned());
    }
    (0..h.len() / 2)
        .map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).map_err(|_| "not hex".to_owned()))
        .collect()
}

fn wide(b: &[u8]) -> Result<u128, String> {
    let a: [u8; 16] = b.try_into().map_err(|_| "a v6 address is 16 octets")?;
    Ok(u128::from_be_bytes(a))
}

fn key_of(w: &str) -> Result<[u8; 32], String> {
    octets(w)?
        .try_into()
        .map_err(|_| "a key is 32 octets".to_owned())
}

// ---------------------------------------------------------------------
// Making the host.

fn header(line: &str) -> Result<Box<Tcp<Heap>>, String> {
    let mut w = Words::new(line);
    match w.word()? {
        "H" | "HK" => {
            let kind = w.words[0];
            let connections = w.num()?;
            let receive_bytes = w.num()?;
            let send_bytes = w.num()?;
            let runs = w.num()?;
            let (resets, key) = if kind == "H" {
                let seed: u32 = w.num()?;
                let mut key = [0; 32];
                key[..4].copy_from_slice(&seed.to_le_bytes());
                (RESETS, key)
            } else {
                (w.num()?, key_of(w.word()?)?)
            };
            let early_runs = if w.at == w.words.len() {
                runs
            } else {
                w.num()?
            };
            let config = Config {
                connections,
                receive_bytes,
                send_bytes,
                runs,
                early_runs,
                resets,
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
            let arenas = Arenas {
                rows,
                owed: vec![NO_RESET; need.owed],
            };
            Tcp::new(&config, arenas, key)
                .map(Box::new)
                .ok_or_else(|| "Tcp::new refused the header's arenas".to_owned())
        }
        k => Err(format!("not a header: {k}")),
    }
}

// ---------------------------------------------------------------------
// One line.

fn written(row: &mut Row, bytes: &[u8]) -> Result<(), String> {
    let free: &mut [u8] = match row.send_buffer.free_runs_mut() {
        Some((first, _)) => first,
        None => &mut [],
    };
    let room = free
        .get_mut(..bytes.len())
        .ok_or("more octets than the send buffer's room")?;
    room.copy_from_slice(bytes);
    Ok(())
}

/// Makes the call of `line` on `t` and writes its line again.
#[allow(clippy::too_many_lines)]
fn step<M>(t: &mut Tcp<M>, line: &str) -> Result<String, String>
where
    M: Memory<Buffer = Vec<u8>, Runs = Vec<Run>>,
    M::Rows: Seats,
{
    let mut w = Words::new(line);
    let kind = w.word()?;
    Ok(match kind {
        "cookie_key" => {
            t.set_cookie_key(CookieKey::new(key_of(w.word()?)?));
            line.to_owned()
        }
        "key" => {
            t.key = key_of(w.word()?)?;
            line.to_owned()
        }
        "turn" => {
            t.turn = w.num()?;
            line.to_owned()
        }
        "count" => {
            t.rows.set_count(w.num()?)?;
            line.to_owned()
        }
        "seat" => {
            let at = w.num()?;
            let rx = vec![0; w.num()?];
            let tx = vec![0; w.num()?];
            let early = vec![Run::EMPTY; w.num()?];
            let sacked = vec![Run::EMPTY; w.num()?];
            let row = if w.at < w.words.len() {
                let flight = vec![Run::EMPTY; w.num()?];
                Conn::closed_with_flight(rx, tx, early, sacked, flight)
            } else {
                Conn::closed(rx, tx, early, sacked)
            };
            t.rows.seat(at, row)?;
            line.to_owned()
        }
        "empty" => {
            t.rows.empty(w.num()?)?;
            line.to_owned()
        }
        "U" => {
            let at: usize = w.num()?;
            let row = t.rows.row_mut(at).ok_or_else(|| format!("no row {at}"))?;
            format!("U {at} {}", row_step(row, &mut w)?)
        }
        "C" | "CM" => {
            let now: u64 = w.num()?;
            let mtu = if kind == "CM" { w.num()? } else { 0 };
            let data = w.bytes()?;
            let out_len: usize = w.num()?;
            let call = match w.word()? {
                "oa" => TcpHostCall::OpenActive {
                    row: w.num()?,
                    local_address: w.address()?,
                    local_port: w.num()?,
                    remote_address: w.address()?,
                    remote_port: w.num()?,
                },
                "op" => {
                    let row = w.num()?;
                    let local_port = w.num()?;
                    let bound = match w.word()? {
                        "any" => TcpBound::Any,
                        "v4" => TcpBound::V4(w.num()?),
                        "v6" => TcpBound::V6(wide(&w.bytes()?)?),
                        b => return Err(format!("not a bound: {b}")),
                    };
                    TcpHostCall::OpenPassive {
                        row,
                        local_port,
                        bound,
                    }
                }
                "sw" => TcpHostCall::SendWritten {
                    name: w.name()?,
                    count: w.num()?,
                    urgent: w.flag()?,
                },
                "rr" => TcpHostCall::ReceiveRead {
                    name: w.name()?,
                    count: w.num()?,
                },
                "cl" => TcpHostCall::Close { name: w.name()? },
                "release" => TcpHostCall::Release { name: w.name()? },
                "ab" => TcpHostCall::Abort { name: w.name()? },
                "st" => TcpHostCall::Status { name: w.name()? },
                "set" => TcpHostCall::Set {
                    name: w.name()?,
                    setting: w.setting()?,
                },
                c => return Err(format!("not a host call: {c}")),
            };
            let mut got = Vec::new();
            match call {
                TcpHostCall::SendWritten { name, .. } => {
                    let (first, second) = t.send_room(name).unwrap_or_default();
                    let a = first.len().min(data.len());
                    first[..a].copy_from_slice(&data[..a]);
                    let rest = second
                        .get_mut(..data.len() - a)
                        .ok_or("more octets than the send buffer's room")?;
                    rest.copy_from_slice(&data[a..]);
                }
                TcpHostCall::ReceiveRead { name, count } => {
                    let (first, second) = t.readable(name);
                    got.extend_from_slice(first);
                    got.extend_from_slice(second);
                    got.truncate(count);
                }
                _ => {}
            }
            let answer = t.host_call_with_mtu(now, call, mtu);
            let head = if mtu == 0 {
                format!("C {now}")
            } else {
                format!("CM {now} {mtu}")
            };
            format!(
                "{head} {} {out_len} {} = {}",
                hex(&data),
                host_call(&call),
                host_answer(&answer, &got)
            )
        }
        "T" | "TG" => {
            let now: u64 = w.num()?;
            let ce = w.flag()?;
            let (network, syns, bytes) = if kind == "T" {
                let network = Network::V4 {
                    source: w.num()?,
                    destination: w.num()?,
                };
                (network, Syns::Taken, w.bytes()?)
            } else {
                let syns = if w.flag()? {
                    Syns::Taken
                } else {
                    Syns::Ignored
                };
                let network = w.net()?;
                (network, syns, w.bytes()?)
            };
            let arrived = t.take_with_ce(&network, &bytes, syns, ce, now);
            if kind == "T" {
                line.to_owned()
            } else {
                format!(
                    "TG {now} {} {} {} {} = {}",
                    u8::from(ce),
                    u8::from(matches!(syns, Syns::Taken)),
                    net(&network),
                    hex(&bytes),
                    dbg(&arrived)
                )
            }
        }
        "TM" => {
            let now: u64 = w.num()?;
            let ce = w.flag()?;
            let syns = if w.flag()? {
                Syns::Taken
            } else {
                Syns::Ignored
            };
            let mtu: u32 = w.num()?;
            let network = w.net()?;
            let bytes = w.bytes()?;
            let arrived = t.take_with_mtu(&network, &bytes, syns, ce, now, mtu);
            format!(
                "TM {now} {} {} {mtu} {} {} = {}",
                u8::from(ce),
                u8::from(matches!(syns, Syns::Taken)),
                net(&network),
                hex(&bytes),
                dbg(&arrived)
            )
        }
        "L" => {
            let now = w.num()?;
            let _ = t.step_clock(now);
            line.to_owned()
        }
        "R" => {
            let packet = w.bytes()?;
            let start = w.num()?;
            let upper = w.num()?;
            let end = w.num()?;
            let protocol = w.num()?;
            let hop_limit = w.num()?;
            let fragment_header = w.flag()?;
            let specific = match w.word()? {
                "dst" => Specific::Destination,
                "own4" => Specific::Own4(w.num::<u32>()?.to_be_bytes()),
                "unknown" => Specific::Unknown,
                "acquiring" => Specific::Acquiring,
                s => return Err(format!("not a specific destination: {s}")),
            };
            let e = Errored {
                packet: &packet[..],
                start,
                upper,
                end,
                protocol,
                hop_limit,
                fragment_header,
                specific,
            };
            t.report(e);
            format!("R {}", errored(&e))
        }
        "emit" => {
            let now = w.num()?;
            let len = w.num()?;
            let mut out = vec![0; len];
            t.write_chosen(now, &mut out);
            format!("emit {now} {len} = {}", hex(&out))
        }
        "unsent" => {
            let now = w.num()?;
            t.unsent_chosen(now);
            line.to_owned()
        }
        "toolarge" => {
            let now = w.num()?;
            let mtu = w.num()?;
            t.too_large_chosen(now, mtu);
            line.to_owned()
        }
        "deferred" => {
            let now = w.num()?;
            t.deferred_chosen(now);
            line.to_owned()
        }
        "unblock" => {
            t.clear_deferred();
            line.to_owned()
        }
        "pull_report" => {
            let r = t.pull_report();
            format!("pull_report = {}", super::host::pulled_text(&r))
        }
        "report" => {
            let now: u64 = w.num()?;
            let r = Takes::pull(t, now);
            format!("report {now} = {}", super::host::pulled_text(&r))
        }
        "prepare" => {
            let now: u64 = w.num()?;
            let r = Layer::prepare(t, now);
            format!(
                "prepare {now} = {}",
                r.map_or_else(|| "none".to_owned(), |h| dbg(&h))
            )
        }
        k => return Err(format!("not a line kind: {k}")),
    })
}

/// A row's own call (`U <row> ...`), written again.
#[allow(clippy::too_many_lines, reason = "one arm per call")]
fn row_step(row: &mut Row, w: &mut Words<'_>) -> Result<String, String> {
    let kind = w.word()?;
    let k = match kind {
        "close" => Const::Close(row.close()),
        "abort" => Const::Abort(row.abort()),
        "open_passive" => {
            let port = w.num()?;
            let b = w.bound()?;
            let generation = w.num()?;
            Const::OpenPassive(port, b, generation, row.open_passive(port, b, generation))
        }
        "set" => match w.word()? {
            "nagle" => {
                let v = w.flag()?;
                row.set_nagle(v);
                Const::Nagle(v)
            }
            "keepalive" => {
                let v = w.num()?;
                row.set_keep_alive(v);
                Const::KeepAlive(v)
            }
            "usertimeout" => {
                let v = w.num()?;
                row.set_user_timeout(v);
                Const::UserTimeout(v)
            }
            "rtt" => {
                let clock = w.num()?;
                let initial = w.num()?;
                let floor = w.num()?;
                let ceiling = match w.word()? {
                    "-" => None,
                    text => Some(text.parse().map_err(|_| "invalid RTT ceiling")?),
                };
                let config = fictionet_core::rtt::TcpConfig::new(clock, initial, floor, ceiling)
                    .ok_or("invalid RTT configuration")?;
                row.set_rtt_config(config);
                Const::RttConfig(config)
            }
            "ts" => {
                let v = w.flag()?;
                row.set_timestamps(v);
                Const::Timestamps(v)
            }
            "r2" => {
                let v = w.num()?;
                row.set_r2(v);
                Const::R2(v)
            }
            "tos" => {
                let v = w.num()?;
                row.set_tos(v);
                Const::Tos(v)
            }
            "reports" => {
                let v = w.flag()?;
                row.set_reports(v);
                Const::Reports(v)
            }
            "challengelimit" => {
                let v = w.num()?;
                row.set_challenge_ack_limit(v);
                Const::ChallengeLimit(v)
            }
            "challengeinterval" => {
                let v = w.num()?;
                row.set_challenge_ack_interval(v);
                Const::ChallengeInterval(v)
            }
            "ecn" => {
                let v = w.flag()?;
                row.set_ecn(v);
                Const::Ecn(v)
            }
            s => return Err(format!("not a row setter: {s}")),
        },
        "hop_limit" => {
            let h = w.hop()?;
            Const::HopLimit(h, row.set_hop_limit(h))
        }
        "algorithm" => {
            let a = w.algorithm()?;
            row.set_congestion_control(a);
            Const::Algorithm(a)
        }
        "setting" => {
            let s = w.setting()?;
            row.apply_setting(s);
            Const::Setting(s)
        }
        "take_report" => Const::TakeReport(row.take_report()),
        "enter_time_wait" => {
            let now = w.num()?;
            row.enter_time_wait(now);
            Const::EnterTimeWait(now)
        }
        _ => return text_step(row, kind, w),
    };
    Ok(k.text())
}

#[allow(clippy::too_many_lines, reason = "one arm per call")]
fn text_step(row: &mut Row, kind: &str, w: &mut Words<'_>) -> Result<String, String> {
    Ok(match kind {
        "settings" => {
            row.settings = w.settings()?;
            format!("settings {}", settings(&row.settings))
        }
        "open_active" => {
            let e = w.ends()?;
            let now: u64 = w.num()?;
            let generation: u64 = w.num()?;
            let r = row.open_active(e, now, generation);
            format!("open_active {} {now} {generation} = {}", ends(&e), unit(&r))
        }
        "open_active_mtu" => {
            let e = w.ends()?;
            let now: u64 = w.num()?;
            let generation: u64 = w.num()?;
            let mtu: u32 = w.num()?;
            let r = row.open_active_with_mtu(e, now, generation, mtu);
            format!(
                "open_active_mtu {} {now} {generation} {mtu} = {}",
                ends(&e),
                unit(&r)
            )
        }
        "seat_iss" => {
            let iss: u32 = w.num()?;
            row.seat_iss(iss);
            format!("seat_iss {iss}")
        }
        "consume" => {
            let n = w.num()?;
            row.consume(n);
            format!("consume {n}")
        }
        "send_written_urgent" => {
            let bytes = w.bytes()?;
            let urgent = w.flag()?;
            written(row, &bytes)?;
            let r = row.send_written_urgent(bytes.len(), urgent);
            format!(
                "send_written_urgent {} {} = {}",
                hex(&bytes),
                u8::from(urgent),
                unit(&r)
            )
        }
        "icmp_error_with_quote" => {
            let kind_no: u8 = w.num()?;
            let code: u8 = w.num()?;
            let rest: [u8; 4] = w
                .bytes()?
                .try_into()
                .map_err(|_| "an ICMP rest is 4 octets")?;
            let v6 = w.flag()?;
            let seq: u32 = w.num()?;
            let message = IcmpMessage {
                kind: kind_no,
                code,
                rest,
            };
            let head = format!(
                "{kind} {kind_no} {code} {} {} {seq}",
                hex(&rest),
                u8::from(v6)
            );
            let total: u16 = w.num()?;
            let ihl: u16 = w.num()?;
            let r = row.icmp_error_with_quote(message, v6, seq, total, ihl);
            format!("{head} {total} {ihl} = {}", dbg(&r))
        }
        k => return Err(format!("not a row call: {k}")),
    })
}

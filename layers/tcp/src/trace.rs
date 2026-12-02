//! The recorder of the clause checker (feature `trace`, off by default and
//! never seen by the translation).
//!
//! It records every call a run makes on a host's entry
//! points, with its inputs and what the host answered, one line per call,
//! one file per host. `layers/tcp/clause-check` replays the files through
//! the Aeneas translation and evaluates the TCP top relation's clauses on
//! every state; [`replay`] replays them through this crate, to check that
//! the native host gives back every recorded line (`cargo xtask
//! clause-traces` records them all and runs that check).
//!
//! A host records only while `CLAUSE_TRACE_DIR` names a directory; its file
//! is written there when the host is dropped, named after [`label`] (or the
//! test binary and the thread). A trace holds at most `CLAUSE_TRACE_BYTES`
//! (default 256 KiB): a longer run's trace is its first lines, and a
//! `.stopped` file beside it says why it ends.
//!
//! The entry points carry `#[traced(...)]` (crate
//! `fictionet-layer-tcp-trace-derive`): a call is recorded when no other
//! recorded call of the same host (or, for a row's own calls, of the same
//! row) is running. Calls on a row
//! (`Conn`) made outside every host call are kept in the row (`ConnTrace`,
//! fixed places, so the `const` calls can keep them) and written before the
//! host's next call, after the lines that say which rows the host has and
//! which of its fields the caller wrote. A run that does what the format
//! cannot say (a row from another host, more calls on a row between two
//! host calls than the row keeps) ends its trace there. Fields a test writes
//! itself (a row's `incarnation`) are not seen: the replay check finds the
//! first line they change, and keeps the trace up to it.
//!
//! # The format
//!
//! One line per call, words split by one space. Octets are `x` and
//! lowercase hex (`x` alone: none); numbers are decimal; an IPv4 address is
//! its big-endian `u32`, an IPv6 one `x` and its 16 octets. `NET` is
//! `N4 <source> <destination>` or `N6 <source> <destination>`, `ENDS` is
//! `NET <local port> <remote port>` (as the segments the host sends read
//! it), `BOUND` is `any`, `v4 <a>` or `v6 <a>`, `RESULT` is `ok` or
//! `err <CallError>`. Words after ` = ` are what the host answered.
//!
//! The first line makes the host:
//!
//! - `H <connections> <receive_bytes> <send_bytes> <runs> <seed>`: `Tcp::new`
//!   on `Config { .., resets: RESETS }`, every arena as `layout` says (rows
//!   `Conn::closed` on zeroed buffers), key `seed.to_le_bytes()` then zeros.
//! - `HK <connections> <receive_bytes> <send_bytes> <runs> <resets> <key>`:
//!   the same with any key and `resets`.
//! - `N`: the socket set's host (`fictionet-net`), made as the set makes it:
//!   no rows (`count` 0), `owed` `[NO_RESET; RESETS]`, key zero, `turn` 0,
//!   `prepared` `Nothing`, `built` `NONE`, both flags false,
//!   `deferred_mask` 0, `deferred_at` `u64::MAX`, `clock` 0, `link_mtu`
//!   `(0, 0)`.
//!
//! The host's calls (the lines of `clause_corpus.rs` kept as they are):
//!
//! - `C <now> <data> <out_len> <call> = <answer> <received>`: `host_call(now,
//!   call, data, &mut [0; out_len])`; `call` is `oa <row> <laddr> <lport>
//!   <raddr> <rport>`, `op <row> <lport> any|v4 <a>|v6 <a>`, `sd <row> <gen>
//!   <urgent>`, `rc`, `cl`, `ab`, `st <row> <gen>`, `set <row> <gen>
//!   <setting>`; `setting` is `nagle|ts|ecn|cubic|reports 0|1`,
//!   `ackdelay|keepalive|usertimeout|r2|r1|challengeinterval <ms>`, `tos
//!   <n>`, `hop default|<n>`, `challengelimit <n>`; `answer` is `named <row>
//!   <gen>`, `taken`, `recvd <n>`, `status <Debug>`, `refused <Debug>`, and
//!   `received` the octets of a `recvd`.
//! - `T <now> <ce> <src> <dst> <bytes>`: `take_with_ce(V4 {src, dst}, bytes,
//!   Syns::Taken, ce, now)` (`take` is `take_with_ce` with `ce` 0).
//!   `TG <now> <ce> <syns> NET <bytes> = <Arrived>`: the same over any network,
//!   `syns` 1 for `Taken`, 0 for `Ignored`.
//! - `P <now> none` or `P <now> <src> <dst> <bytes>`: `pull(&mut [0; 1600],
//!   now)`; `PG <now> <len> none` or `PG <now> <len> NET <bytes>`: with a
//!   buffer of `len` octets, or a V6 segment.
//! - `K <now>`: `tick(now)`. `L <now>`: an arrival that held nothing for a
//!   row (`Takes::arrive` with no segment, or before an ICMP error): the
//!   host's clock stepped to `now`.
//! - `R <packet> <start> <upper> <end> <protocol> <hop_limit> <fragment>
//!   dst|own4 <a>|unknown|acquiring`: `report(Errored { .. })`.
//! - `prepare <now> = none|<Header Debug>`, `emit <now> <len> = <out>`,
//!   `unsent <now>`, `refused <now>`, `deferred <now>`, `unblock`: the
//!   `Layer` calls (`prepare`, `write_chosen`, `unsent_chosen`,
//!   `refused_chosen`, `deferred_chosen`, `clear_deferred`). `toolarge <now>
//!   <mtu>`: `too_large_chosen(now, mtu)`. `choose <now> = none|<len> NET`.
//! - `connect <row> ENDS <now> = named <row> <gen>|err <e>`, `listen <row>
//!   <port> BOUND = ...`, `call <now> <row> <gen> send <octets> <urgent>|receive
//!   <n>|close|abort = taken|waits|gone <e>|refused <e>` (a `send` writes
//!   its octets in the row's free room first), `pull_report = <pulled>`,
//!   `report <now> = <pulled>` (`Takes::pull`), `advice = none|<Query
//!   Debug>`; `pulled` is `readable <n>`, `report <Debug>`, `refused <e>`,
//!   `taken` or `nothing`.
//!
//! What the caller changed between two calls, before the next:
//!
//! - `key <key>`, `mtu <v4> <v6>`, `turn <n>`: it wrote the host's `key`,
//!   `link_mtu`, `turn`. `count <n>`: the rows' count is now `n`.
//! - `seat <row> <receive> <send> <early> <sacked>`: a new row there,
//!   `Conn::closed` on zeroed buffers and run tables of those lengths.
//!   An optional flight arena length follows the SACK table length.
//!   `empty <row>`: the place holds no row.
//! - `U <row> <call>`: a call on the row itself: `close = RESULT`, `abort =
//!   RESULT`, `open_passive <port> BOUND = RESULT`, `open_active ENDS <now> =
//!   RESULT`, `set nagle|ts|ecn|reports <0|1>`, `set
//!   keepalive|usertimeout|r2|challengeinterval <ms>`, `set tos|challengelimit
//!   <n>`, `nagle_off`, `hop_limit -|<n> = <0|1>`, `algorithm reno|cubic`,
//!   `setting <setting>` (`apply_setting`), `take_advice = <0|1>`,
//!   `take_report = <Debug>`, `enter_time_wait <now>`, `seat_iss <iss>`,
//!   `send <octets> = ok <n>|err <e>`, `send_data <octets> <urgent> =
//!   RESULT`, `consume <n>`, `receive_read <n> = RESULT`, `commit <octets>`,
//!   `send_written <octets> = RESULT`, `send_written_urgent <octets>
//!   <urgent> = RESULT` (the octets were written in the send buffer's free
//!   room first), `icmp_error <kind> <code> <rest> <v6> <seq> = <Effect>`,
//!   `icmp_error_with_quote <kind> <code> <rest> <v6> <seq> <total> <ihl> =
//!   <Effect>`; and the socket layer's own writes, `settings <nagle> <r2>
//!   <user_timeout> <keep_alive> <reports> <tos> <hop|-> <timestamps> <ecn>
//!   <ack_delay> reno|cubic <challenge_limit> <challenge_interval>` (the
//!   row's settings, every field) and `ends ENDS <tx_base_sum>`.

use core::fmt::{Debug, Write as _};
use std::borrow::ToOwned;
use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::format;
use std::path::PathBuf;
use std::string::{String, ToString};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_interface_datagrams::Errored;
use fictionet_interface_datagrams::Specific;
use fictionet_interface_streams::tcp::{
    TcpBound, TcpHopLimit, TcpHostAnswer, TcpHostCall, TcpSetting,
};
use fictionet_proto_tcp::segment::Network;

use crate::{Algorithm, Bound, CallError, Conn, Ends, Memory, Settings, Tcp};

pub mod falsify;
pub mod replay;

/// The places a row keeps for its own calls between two host calls.
pub const NOTES: usize = 32;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);
static FILES: Mutex<Option<HashMap<String, usize>>> = Mutex::new(None);

std::thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
    static QUIET: Cell<bool> = const { Cell::new(false) };
    static LABEL: RefCell<Option<String>> = const { RefCell::new(None) };
}

fn dir() -> Option<&'static PathBuf> {
    static DIR: OnceLock<Option<PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| std::env::var_os("CLAUSE_TRACE_DIR").map(PathBuf::from))
        .as_ref()
}

/// The most bytes a trace holds (`CLAUSE_TRACE_BYTES`, default 256 KiB, 0
/// for no cap): a longer run's trace is its first lines.
fn cap() -> usize {
    static CAP: OnceLock<usize> = OnceLock::new();
    *CAP.get_or_init(|| {
        std::env::var("CLAUSE_TRACE_BYTES")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(256 * 1024)
    })
}

fn recording() -> bool {
    dir().is_some() && !QUIET.with(Cell::get)
}

/// Names the hosts this thread makes from now on (their files are
/// `<label>.<n>.trace`); `None` goes back to the test binary and thread.
pub fn label(name: Option<&str>) {
    LABEL.with(|l| *l.borrow_mut() = name.map(ToOwned::to_owned));
}

/// Runs `f` with recording off on this thread (the replay's own hosts).
pub fn quiet<R>(f: impl FnOnce() -> R) -> R {
    let was = QUIET.with(|q| q.replace(true));
    let r = f();
    QUIET.with(|q| q.set(was));
    r
}

fn default_label() -> String {
    if let Some(l) = LABEL.with(|l| l.borrow().clone()) {
        return l;
    }
    let exe = std::env::current_exe()
        .ok()
        .and_then(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
        .unwrap_or_default();
    // Test binaries are `<name>-<hash>`.
    let exe = match exe.rsplit_once('-') {
        Some((name, hash)) if hash.len() == 16 && hash.bytes().all(|b| b.is_ascii_hexdigit()) => {
            name.to_owned()
        }
        _ => exe,
    };
    let thread = std::thread::current().name().unwrap_or("thread").to_owned();
    format!("{exe}.{thread}")
}

fn file_name(label: &str) -> String {
    let clean: String = label
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '.' || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let mut files = FILES
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let entry = files
        .get_or_insert_with(HashMap::new)
        .entry(clean.clone())
        .or_insert(0);
    *entry += 1;
    let n = *entry;
    drop(files);
    format!("{clean}.{n}")
}

// ---------------------------------------------------------------------
// Formatting, shared with the replay.

/// `x` and the octets in lowercase hex.
#[must_use]
pub fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2 + 1);
    s.push('x');
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// A value's `Debug` with its whitespace taken out: one token.
pub fn dbg<T: Debug>(t: &T) -> String {
    format!("{t:?}")
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect()
}

/// `N4 <source> <destination>` or `N6 <source hex> <destination hex>`.
#[must_use]
pub fn net(n: &Network) -> String {
    match *n {
        Network::V4 {
            source,
            destination,
        } => format!("N4 {source} {destination}"),
        Network::V6 {
            source,
            destination,
        } => format!(
            "N6 {} {}",
            hex(&source.to_be_bytes()),
            hex(&destination.to_be_bytes())
        ),
    }
}

/// The network as the segments this host sends read it, then the ports.
#[must_use]
pub fn ends(e: &Ends) -> String {
    format!("{} {} {}", net(&e.network), e.local_port, e.remote_port)
}

/// A v4 address as its u32, a v6 one as `x` and its 16 octets.
#[must_use]
pub fn address(a: &Address) -> String {
    match a {
        Address::V4(b) => u32::from_be_bytes(*b).to_string(),
        Address::V6(b) => hex(b),
    }
}

/// `any`, `v4 <a>` or `v6 <hex>`.
#[must_use]
pub fn bound(b: &Bound) -> String {
    match *b {
        Bound::Any => "any".to_owned(),
        Bound::V4(a) => format!("v4 {a}"),
        Bound::V6(a) => format!("v6 {}", hex(&a.to_be_bytes())),
    }
}

/// `ok` or `err <CallError>`.
#[must_use]
pub fn unit(r: &Result<(), CallError>) -> String {
    match r {
        Ok(()) => "ok".to_owned(),
        Err(e) => format!("err {e:?}"),
    }
}

/// A setting as the `set` call of a `C` line names it.
#[must_use]
pub fn setting(s: &TcpSetting) -> String {
    match *s {
        TcpSetting::Nagle(on) => format!("nagle {}", u8::from(on)),
        TcpSetting::Timestamps(on) => format!("ts {}", u8::from(on)),
        TcpSetting::Ecn(on) => format!("ecn {}", u8::from(on)),
        TcpSetting::Cubic(on) => format!("cubic {}", u8::from(on)),
        TcpSetting::AckDelayMs(ms) => format!("ackdelay {ms}"),
        TcpSetting::KeepAliveMs(ms) => format!("keepalive {ms}"),
        TcpSetting::KeepAliveIntvlMs(ms) => format!("keepaliveintvl {ms}"),
        TcpSetting::KeepAliveProbes(n) => format!("keepaliveprobes {n}"),
        TcpSetting::FinTimeoutMs(ms) => format!("fintimeout {ms}"),
        TcpSetting::UserTimeoutMs(ms) => format!("usertimeout {ms}"),
        TcpSetting::R2Ms(ms) => format!("r2 {ms}"),
        TcpSetting::R1Ms(ms) => format!("r1 {ms}"),
        TcpSetting::Reports(on) => format!("reports {}", u8::from(on)),
        TcpSetting::Tos(t) => format!("tos {t}"),
        TcpSetting::HopLimit(TcpHopLimit::Default) => "hop default".to_owned(),
        TcpSetting::HopLimit(TcpHopLimit::Set(v)) => format!("hop {v}"),
        TcpSetting::ChallengeAckLimit(n) => format!("challengelimit {n}"),
        TcpSetting::ChallengeAckIntervalMs(ms) => format!("challengeinterval {ms}"),
    }
}

/// Every field of a row's settings, in declaration order.
#[must_use]
pub fn settings(s: &Settings) -> String {
    format!(
        "{} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        u8::from(matches!(s.nagle, crate::Nagle::On)),
        s.r2_ms,
        s.user_timeout_ms,
        s.keep_alive_ms,
        s.keep_alive_intvl_ms,
        s.keep_alive_probes,
        s.fin_timeout_ms,
        u8::from(matches!(s.reports, crate::ReportSwitch::On)),
        s.tos,
        s.hop_limit
            .map_or_else(|| "-".to_owned(), |h| h.to_string()),
        u8::from(s.offer_timestamps),
        u8::from(matches!(s.offer_ecn, crate::Ecn::On)),
        s.ack_delay_ms,
        algorithm(s.algorithm),
        s.challenge_limit,
        s.challenge_interval_ms,
    )
}

const fn algorithm(a: Algorithm) -> &'static str {
    match a {
        Algorithm::Reno => "reno",
        #[cfg(feature = "cubic")]
        Algorithm::Cubic => "cubic",
    }
}

/// A host call as `clause_corpus.rs` writes it.
#[must_use]
pub fn host_call(call: &TcpHostCall) -> String {
    match *call {
        TcpHostCall::OpenActive {
            row,
            local_address,
            local_port,
            remote_address,
            remote_port,
        } => format!(
            "oa {row} {} {local_port} {} {remote_port}",
            address(&local_address),
            address(&remote_address)
        ),
        TcpHostCall::OpenPassive {
            row,
            local_port,
            bound,
        } => match bound {
            TcpBound::Any => format!("op {row} {local_port} any"),
            TcpBound::V4(a) => format!("op {row} {local_port} v4 {a}"),
            TcpBound::V6(a) => format!("op {row} {local_port} v6 {}", hex(&a.to_be_bytes())),
        },
        TcpHostCall::Send { name, urgent } => {
            format!("sd {} {} {}", name.row, name.generation, u8::from(urgent))
        }
        TcpHostCall::Receive { name } => format!("rc {} {}", name.row, name.generation),
        TcpHostCall::Close { name } => format!("cl {} {}", name.row, name.generation),
        TcpHostCall::Abort { name } => format!("ab {} {}", name.row, name.generation),
        TcpHostCall::Status { name } => format!("st {} {}", name.row, name.generation),
        TcpHostCall::Set { name, setting: s } => {
            format!("set {} {} {}", name.row, name.generation, setting(&s))
        }
    }
}

/// A host call's answer, and the octets a RECEIVE gave, as
/// `clause_corpus.rs` writes them.
#[must_use]
pub fn host_answer(answer: &TcpHostAnswer, out: &[u8]) -> String {
    let a = match answer {
        TcpHostAnswer::Named(n) => format!("named {} {}", n.row, n.generation),
        TcpHostAnswer::Taken => "taken".to_owned(),
        TcpHostAnswer::Received(n) => format!("recvd {n}"),
        TcpHostAnswer::Status(s) => format!("status {s:?}"),
        TcpHostAnswer::Refused(e) => format!("refused {e:?}"),
    };
    let got = match *answer {
        TcpHostAnswer::Received(n) => hex(&out[..n.min(out.len())]),
        _ => hex(&[]),
    };
    format!("{a} {got}")
}

/// An ICMP error as the `R` line writes it.
#[must_use]
pub fn errored(e: &Errored<&[u8]>) -> String {
    let specific = match e.specific {
        Specific::Destination => "dst".to_owned(),
        Specific::Own4(a) => format!("own4 {}", u32::from_be_bytes(a)),
        Specific::Unknown => "unknown".to_owned(),
        Specific::Acquiring => "acquiring".to_owned(),
    };
    format!(
        "{} {} {} {} {} {} {} {specific}",
        hex(e.packet),
        e.start,
        e.upper,
        e.end,
        e.protocol,
        e.hop_limit,
        u8::from(e.fragment_header)
    )
}

// ---------------------------------------------------------------------
// A row's own calls.

/// A row call kept until the host's next call.
#[derive(Clone, Copy)]
pub enum Note {
    /// No call.
    Empty,
    /// A `const` call with its arguments and answer.
    Call(Const),
    /// The caller wrote the row's settings (the socket layer).
    Settings(Settings),
    /// The caller wrote the row's ends and their sum (the socket layer).
    Ends(Ends, u64),
}

/// The `const` row calls, with their arguments and answers.
#[derive(Clone, Copy)]
pub enum Const {
    /// `close`.
    Close(Result<(), CallError>),
    /// `abort`.
    Abort(Result<(), CallError>),
    /// `open_passive(port, bound)`.
    OpenPassive(u16, Bound, Result<(), CallError>),
    /// `set_nagle`.
    Nagle(bool),
    /// `set_nagle_off`.
    NagleOff,
    /// `set_keep_alive`.
    KeepAlive(u64),
    /// `set_user_timeout`.
    UserTimeout(u64),
    /// `set_rtt_config`.
    RttConfig(fictionet_core::rtt::TcpConfig),
    /// `set_timestamps`.
    Timestamps(bool),
    /// `set_r2`.
    R2(u64),
    /// `take_negative_advice`.
    TakeAdvice(bool),
    /// `set_tos`.
    Tos(u8),
    /// `set_hop_limit`.
    HopLimit(Option<u8>, bool),
    /// `set_reports`.
    Reports(bool),
    /// `set_challenge_ack_limit`.
    ChallengeLimit(u32),
    /// `set_challenge_ack_interval`.
    ChallengeInterval(u64),
    /// `set_ecn`.
    Ecn(bool),
    /// `set_congestion_control`.
    Algorithm(Algorithm),
    /// `apply_setting`.
    Setting(TcpSetting),
    /// `take_report`.
    TakeReport(Option<crate::Report>),
    /// `enter_time_wait(now)`.
    EnterTimeWait(u64),
}

impl Const {
    fn text(&self) -> String {
        match self {
            Self::Close(r) => format!("close = {}", unit(r)),
            Self::Abort(r) => format!("abort = {}", unit(r)),
            Self::OpenPassive(p, b, r) => format!("open_passive {p} {} = {}", bound(b), unit(r)),
            Self::Nagle(on) => format!("set nagle {}", u8::from(*on)),
            Self::NagleOff => "nagle_off".to_owned(),
            Self::KeepAlive(ms) => format!("set keepalive {ms}"),
            Self::UserTimeout(ms) => format!("set usertimeout {ms}"),
            Self::RttConfig(c) => {
                let (clock, initial, floor, ceiling) = c.parameters();
                match ceiling {
                    Some(cap) => format!("set rtt {clock} {initial} {floor} {cap}"),
                    None => format!("set rtt {clock} {initial} {floor} -"),
                }
            }
            Self::Timestamps(on) => format!("set ts {}", u8::from(*on)),
            Self::R2(ms) => format!("set r2 {ms}"),
            Self::TakeAdvice(b) => format!("take_advice = {}", u8::from(*b)),
            Self::Tos(t) => format!("set tos {t}"),
            Self::HopLimit(h, ok) => format!(
                "hop_limit {} = {}",
                h.map_or_else(|| "-".to_owned(), |v| v.to_string()),
                u8::from(*ok)
            ),
            Self::Reports(on) => format!("set reports {}", u8::from(*on)),
            Self::ChallengeLimit(n) => format!("set challengelimit {n}"),
            Self::ChallengeInterval(ms) => format!("set challengeinterval {ms}"),
            Self::Ecn(on) => format!("set ecn {}", u8::from(*on)),
            Self::Algorithm(a) => format!("algorithm {}", algorithm(*a)),
            Self::Setting(s) => format!("setting {}", setting(s)),
            Self::TakeReport(r) => format!("take_report = {}", dbg(r)),
            Self::EnterTimeWait(now) => format!("enter_time_wait {now}"),
        }
    }
}

/// What a row keeps of its own calls (a field of `Conn` with the feature).
pub struct ConnTrace {
    notes: [Note; NOTES],
    len: usize,
    depth: u32,
    overflow: bool,
    /// The host that has this row, 0 for none yet.
    host: u64,
    /// Its place in that host.
    slot: usize,
    text: Vec<String>,
    /// The row's settings as the trace last left them.
    settings_seen: Option<String>,
}

impl ConnTrace {
    /// No calls, in no host.
    pub const NEW: Self = Self {
        notes: [Note::Empty; NOTES],
        len: 0,
        depth: 0,
        overflow: false,
        host: 0,
        slot: 0,
        text: Vec::new(),
        settings_seen: None,
    };

    const fn note(&mut self, n: Note) {
        if self.len < NOTES {
            self.notes[self.len] = n;
            self.len += 1;
        } else {
            self.overflow = true;
        }
    }

    /// The calls kept in the fixed places, written out after the ones
    /// before them, so the places are free again.
    fn flush(&mut self) {
        for i in 0..self.len {
            if let Some(t) = note_text(&self.notes[i]) {
                self.text.push(t);
            }
        }
        self.len = 0;
    }

    fn clear(&mut self) {
        self.len = 0;
        self.overflow = false;
        self.text.clear();
    }
}

fn note_text(n: &Note) -> Option<String> {
    Some(match n {
        Note::Empty => return None,
        Note::Call(k) => k.text(),
        Note::Settings(s) => format!("settings {}", settings(s)),
        Note::Ends(e, sum) => format!("ends {} {sum}", ends(e)),
    })
}

/// Whether the call is the row's outermost: a row's call made by another
/// of its calls is not recorded.
#[derive(Clone, Copy)]
pub struct ConnMark {
    outer: bool,
}

const fn conn_enter<B, E>(c: &mut Conn<B, E>) -> ConnMark {
    let outer = c.trace.depth == 0;
    c.trace.depth += 1;
    ConnMark { outer }
}

const fn conn_leave<B, E>(m: ConnMark, c: &mut Conn<B, E>, n: Const) {
    c.trace.depth -= 1;
    if m.outer {
        c.trace.note(Note::Call(n));
    }
}

fn conn_leave_text<B, E>(m: ConnMark, c: &mut Conn<B, E>, text: impl FnOnce() -> String) {
    c.trace.depth -= 1;
    if m.outer && recording() {
        c.trace.flush();
        c.trace.text.push(text());
    }
}

/// The socket layer wrote `c.settings` (or a field of it).
pub const fn wrote_settings<B, E>(c: &mut Conn<B, E>) {
    if c.trace.depth == 0 {
        let s = c.settings;
        c.trace.note(Note::Settings(s));
    }
}

/// The socket layer wrote `c.incarnation.ends` and `tx_base_sum`.
pub const fn wrote_ends<B, E>(c: &mut Conn<B, E>) {
    if c.trace.depth == 0 {
        let e = c.incarnation.ends;
        let s = c.incarnation.tx_base_sum;
        c.trace.note(Note::Ends(e, s));
    }
}

/// The hooks of a row's calls (`#[traced(conn::...)]`).
pub mod conn {
    use super::{
        Bound, CallError, Conn, ConnMark, Const, Ends, String, TcpSetting, conn_enter, conn_leave,
        conn_leave_text, dbg, ends, format, hex,
    };
    use crate::Algorithm;
    use fictionet_interface_datagrams::IcmpMessage;

    macro_rules! constant {
        ($before:ident, $after:ident, ($($arg:ident: $ty:ty),*), $ret:ty, |$r:ident| $note:expr) => {
            #[doc = "Recorder hook."]
            pub const fn $before<B, E>(c: &mut Conn<B, E>, $($arg: &$ty),*) -> ConnMark {
                $(let _ = $arg;)*
                conn_enter(c)
            }
            #[doc = "Recorder hook."]
            pub const fn $after<B, E>(m: ConnMark, c: &mut Conn<B, E>, $r: &mut $ret) {
                conn_leave(m, c, $note);
            }
        };
    }

    constant!(close_before, close_after, (), Result<(), CallError>, |r| Const::Close(*r));
    constant!(abort_before, abort_after, (), Result<(), CallError>, |r| Const::Abort(*r));
    constant!(nagle_off_before, nagle_off_after, (), (), |_r| {
        Const::NagleOff
    });

    macro_rules! one {
        ($before:ident, $after:ident, $ty:ty, $ret:ty, |$v:ident, $r:ident| $note:expr) => {
            #[doc = "Recorder hook."]
            pub const fn $before<B, E>(c: &mut Conn<B, E>, v: &$ty) -> (ConnMark, $ty) {
                (conn_enter(c), *v)
            }
            #[doc = "Recorder hook."]
            pub const fn $after<B, E>(m: (ConnMark, $ty), c: &mut Conn<B, E>, $r: &mut $ret) {
                let $v = m.1;
                conn_leave(m.0, c, $note);
            }
        };
    }

    one!(nagle_before, nagle_after, bool, (), |v, _r| Const::Nagle(v));
    one!(keep_alive_before, keep_alive_after, u64, (), |v, _r| {
        Const::KeepAlive(v)
    });
    one!(user_timeout_before, user_timeout_after, u64, (), |v, _r| {
        Const::UserTimeout(v)
    });
    one!(
        rtt_config_before,
        rtt_config_after,
        fictionet_core::rtt::TcpConfig,
        (),
        |v, _r| Const::RttConfig(v)
    );
    one!(timestamps_before, timestamps_after, bool, (), |v, _r| {
        Const::Timestamps(v)
    });
    one!(r2_before, r2_after, u64, (), |v, _r| Const::R2(v));
    one!(tos_before, tos_after, u8, (), |v, _r| Const::Tos(v));
    one!(
        hop_limit_before,
        hop_limit_after,
        Option<u8>,
        bool,
        |v, r| Const::HopLimit(v, *r)
    );
    one!(reports_before, reports_after, bool, (), |v, _r| {
        Const::Reports(v)
    });
    one!(
        challenge_limit_before,
        challenge_limit_after,
        u32,
        (),
        |v, _r| Const::ChallengeLimit(v)
    );
    one!(
        challenge_interval_before,
        challenge_interval_after,
        u64,
        (),
        |v, _r| Const::ChallengeInterval(v)
    );
    one!(ecn_before, ecn_after, bool, (), |v, _r| Const::Ecn(v));
    one!(algorithm_before, algorithm_after, Algorithm, (), |v, _r| {
        Const::Algorithm(v)
    });
    one!(setting_before, setting_after, TcpSetting, (), |v, _r| {
        Const::Setting(v)
    });
    one!(
        enter_time_wait_before,
        enter_time_wait_after,
        u64,
        (),
        |v, _r| Const::EnterTimeWait(v)
    );

    /// Recorder hook.
    pub const fn take_advice_before<B, E>(c: &mut Conn<B, E>) -> ConnMark {
        conn_enter(c)
    }
    /// Recorder hook.
    pub const fn take_advice_after<B, E>(m: ConnMark, c: &mut Conn<B, E>, r: &mut bool) {
        conn_leave(m, c, Const::TakeAdvice(*r));
    }
    /// Recorder hook.
    pub const fn take_report_before<B, E>(c: &mut Conn<B, E>) -> ConnMark {
        conn_enter(c)
    }
    /// Recorder hook.
    pub const fn take_report_after<B, E>(
        m: ConnMark,
        c: &mut Conn<B, E>,
        r: &mut Option<crate::Report>,
    ) {
        conn_leave(m, c, Const::TakeReport(*r));
    }
    /// Recorder hook.
    pub const fn open_passive_before<B, E>(
        c: &mut Conn<B, E>,
        port: &u16,
        bound: &Bound,
    ) -> (ConnMark, u16, Bound) {
        (conn_enter(c), *port, *bound)
    }
    /// Recorder hook.
    pub const fn open_passive_after<B, E>(
        m: (ConnMark, u16, Bound),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave(m.0, c, Const::OpenPassive(m.1, m.2, *r));
    }

    // The calls that are not `const`: written out at once.

    /// Recorder hook.
    pub fn open_active_before<B, E>(
        c: &mut Conn<B, E>,
        e: &Ends,
        now: &u64,
        mtu: &u32,
    ) -> (ConnMark, String) {
        let call = if *mtu == 0 {
            format!("open_active {} {now}", ends(e))
        } else {
            format!("open_active_mtu {} {now} {mtu}", ends(e))
        };
        (conn_enter(c), call)
    }
    /// Recorder hook.
    pub fn open_active_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave_text(m.0, c, move || format!("{} = {}", m.1, super::unit(r)));
    }
    /// Recorder hook.
    pub const fn seat_iss_before<B, E>(c: &mut Conn<B, E>, iss: &u32) -> (ConnMark, u32) {
        (conn_enter(c), *iss)
    }
    /// Recorder hook.
    pub fn seat_iss_after<B, E>(m: (ConnMark, u32), c: &mut Conn<B, E>, _r: &mut ()) {
        conn_leave_text(m.0, c, move || format!("seat_iss {}", m.1));
    }
    /// Recorder hook.
    pub fn send_before<B, E>(c: &mut Conn<B, E>, data: &&[u8]) -> (ConnMark, String) {
        let m = conn_enter(c);
        (
            m,
            if m.outer && super::recording() {
                hex(data)
            } else {
                String::new()
            },
        )
    }
    /// Recorder hook.
    pub fn send_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut Result<usize, CallError>,
    ) {
        conn_leave_text(m.0, c, move || match r {
            Ok(n) => format!("send {} = ok {n}", m.1),
            Err(e) => format!("send {} = err {e:?}", m.1),
        });
    }
    /// Recorder hook.
    pub fn send_data_before<B, E>(
        c: &mut Conn<B, E>,
        data: &&[u8],
        urgent: &bool,
    ) -> (ConnMark, String) {
        let m = conn_enter(c);
        let s = if m.outer && super::recording() {
            format!("send_data {} {}", hex(data), u8::from(*urgent))
        } else {
            String::new()
        };
        (m, s)
    }
    /// Recorder hook.
    pub fn send_data_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave_text(m.0, c, move || format!("{} = {}", m.1, super::unit(r)));
    }
    /// Recorder hook.
    pub const fn consume_before<B, E>(c: &mut Conn<B, E>, n: &usize) -> (ConnMark, usize) {
        (conn_enter(c), *n)
    }
    /// Recorder hook.
    pub fn consume_after<B, E>(m: (ConnMark, usize), c: &mut Conn<B, E>, _r: &mut ()) {
        conn_leave_text(m.0, c, move || format!("consume {}", m.1));
    }
    /// Recorder hook.
    pub const fn receive_read_before<B, E>(c: &mut Conn<B, E>, n: &usize) -> (ConnMark, usize) {
        (conn_enter(c), *n)
    }
    /// Recorder hook.
    pub fn receive_read_after<B, E>(
        m: (ConnMark, usize),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave_text(m.0, c, move || {
            format!("receive_read {} = {}", m.1, super::unit(r))
        });
    }

    /// The octets the caller wrote in place at the front of the send
    /// buffer's free room.
    fn written<B: AsRef<[u8]> + AsMut<[u8]>, E>(c: &mut Conn<B, E>, n: usize) -> String {
        let free = c.send_buffer.free_mut();
        hex(&free[..n.min(free.len())])
    }

    /// Recorder hook.
    pub fn commit_before<B: AsRef<[u8]> + AsMut<[u8]>, E>(
        c: &mut Conn<B, E>,
        n: &usize,
    ) -> (ConnMark, String) {
        let m = conn_enter(c);
        let s = if m.outer && super::recording() {
            written(c, *n)
        } else {
            String::new()
        };
        (m, s)
    }
    /// Recorder hook.
    pub fn commit_after<B, E>(m: (ConnMark, String), c: &mut Conn<B, E>, _r: &mut ()) {
        conn_leave_text(m.0, c, move || format!("commit {}", m.1));
    }
    /// Recorder hook.
    pub fn send_written_before<B: AsRef<[u8]> + AsMut<[u8]>, E>(
        c: &mut Conn<B, E>,
        n: &usize,
    ) -> (ConnMark, String) {
        commit_before(c, n)
    }
    /// Recorder hook.
    pub fn send_written_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave_text(m.0, c, move || {
            format!("send_written {} = {}", m.1, super::unit(r))
        });
    }
    /// Recorder hook.
    pub fn send_written_urgent_before<B: AsRef<[u8]> + AsMut<[u8]>, E>(
        c: &mut Conn<B, E>,
        n: &usize,
        urgent: &bool,
    ) -> (ConnMark, String) {
        let (m, s) = commit_before(c, n);
        (m, format!("{s} {}", u8::from(*urgent)))
    }
    /// Recorder hook.
    pub fn send_written_urgent_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut Result<(), CallError>,
    ) {
        conn_leave_text(m.0, c, move || {
            format!("send_written_urgent {} = {}", m.1, super::unit(r))
        });
    }
    /// Recorder hook.
    pub fn icmp_error_before<B, E>(
        c: &mut Conn<B, E>,
        message: &IcmpMessage,
        v6: &bool,
        quoted_seq: &u32,
    ) -> (ConnMark, String) {
        (
            conn_enter(c),
            format!(
                "icmp_error {} {} {} {} {quoted_seq}",
                message.kind,
                message.code,
                hex(&message.rest),
                u8::from(*v6)
            ),
        )
    }
    /// Recorder hook.
    pub fn icmp_error_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut crate::Effect,
    ) {
        conn_leave_text(m.0, c, move || format!("{} = {}", m.1, dbg(r)));
    }
    /// Recorder hook.
    pub fn icmp_error_with_quote_before<B, E>(
        c: &mut Conn<B, E>,
        message: &IcmpMessage,
        v6: &bool,
        quoted_seq: &u32,
        quoted_total_len: &u16,
        quoted_ihl_bytes: &u16,
    ) -> (ConnMark, String) {
        (
            conn_enter(c),
            format!(
                "icmp_error_with_quote {} {} {} {} {quoted_seq} {quoted_total_len} {quoted_ihl_bytes}",
                message.kind,
                message.code,
                hex(&message.rest),
                u8::from(*v6)
            ),
        )
    }
    /// Recorder hook.
    pub fn icmp_error_with_quote_after<B, E>(
        m: (ConnMark, String),
        c: &mut Conn<B, E>,
        r: &mut crate::Effect,
    ) {
        conn_leave_text(m.0, c, move || format!("{} = {}", m.1, dbg(r)));
    }
}

// ---------------------------------------------------------------------
// The host.

/// What a host keeps of its trace (a field of `Tcp` with the feature).
pub struct HostTrace {
    id: u64,
    label: String,
    lines: Vec<String>,
    started: bool,
    stopped: Option<String>,
    net: bool,
    seen: Vec<Option<usize>>,
    count: usize,
    key: [u8; 32],
    turn: usize,
    mtu: (u32, u32),
    bytes: usize,
}

impl HostTrace {
    fn make(net: bool) -> Self {
        let id = if recording() {
            NEXT_ID.fetch_add(1, Ordering::Relaxed)
        } else {
            0
        };
        Self {
            id,
            label: if id == 0 {
                String::new()
            } else {
                default_label()
            },
            lines: Vec::new(),
            started: false,
            stopped: None,
            net,
            seen: Vec::new(),
            count: 0,
            key: [0; 32],
            turn: 0,
            mtu: (0, 0),
            bytes: 0,
        }
    }

    /// The trace of a host `Tcp::new` makes: its header is written when it
    /// is made.
    #[must_use]
    pub fn new() -> Self {
        Self::make(false)
    }

    /// The trace of the socket set's host (`fictionet-net`), made with every
    /// field as the set makes it: no rows, key zero (the `N` header).
    #[must_use]
    pub fn net() -> Self {
        Self::make(true)
    }

    fn stop(&mut self, why: String) {
        if self.stopped.is_none() {
            self.stopped = Some(why);
        }
    }

    /// Whether `line` still fits under the cap on a trace's size; when it
    /// does not, the trace ends.
    fn fits(&mut self, line: &str) -> bool {
        let cap = cap();
        if cap != 0 && self.bytes + line.len() + 1 > cap {
            self.stop(format!("longer than {cap} bytes (CLAUSE_TRACE_BYTES)"));
            return false;
        }
        self.stopped.is_none()
    }

    fn push(&mut self, line: String) {
        if self.fits(&line) {
            self.bytes += line.len() + 1;
            self.lines.push(line);
        }
    }

    const fn live(&self) -> bool {
        (self.id != 0) & self.stopped.is_none()
    }
}

impl Default for HostTrace {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for HostTrace {
    fn drop(&mut self) {
        if self.id == 0 || self.lines.is_empty() {
            return;
        }
        if falsify::active() {
            let mut body = self.lines.join("\n");
            body.push('\n');
            falsify::take(&self.label, &body);
            return;
        }
        let Some(dir) = dir() else { return };
        let _ = std::fs::create_dir_all(dir);
        let name = file_name(&self.label);
        let mut body = self.lines.join("\n");
        body.push('\n');
        let _ = std::fs::write(dir.join(format!("{name}.trace")), body);
        if let Some(why) = &self.stopped {
            let _ = std::fs::write(dir.join(format!("{name}.stopped")), format!("{why}\n"));
        }
    }
}

/// Whether a host call is its host's outermost recorded one.
pub struct Mark {
    outer: bool,
    line: String,
}

fn row_shape<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[crate::Run]>>(
    c: &Conn<B, E>,
) -> (usize, usize, usize, usize) {
    (
        c.recv_buffer.capacity(),
        c.send_buffer.capacity(),
        c.early.rows.as_ref().len(),
        c.sacked.rows.as_ref().len(),
    )
}

/// Writes what the caller changed since the host's last call: its rows,
/// the fields it wrote, and the rows' own calls.
#[allow(
    clippy::too_many_lines,
    reason = "one pass per kind of change, in the order they are written"
)]
fn sync<M: Memory>(t: &mut Tcp<M>) {
    if !t.trace.started {
        t.trace.started = true;
        if t.trace.net {
            t.trace.push("N".to_owned());
        }
    }
    if t.key != t.trace.key {
        t.trace.key = t.key;
        let line = format!("key {}", hex(&t.key));
        t.trace.push(line);
    }
    if t.link_mtu != t.trace.mtu {
        t.trace.mtu = t.link_mtu;
        let line = format!("mtu {} {}", t.link_mtu.0, t.link_mtu.1);
        t.trace.push(line);
    }
    if t.turn != t.trace.turn {
        t.trace.turn = t.turn;
        let line = format!("turn {}", t.turn);
        t.trace.push(line);
    }
    let count = t.rows.count();
    if count != t.trace.count {
        t.trace.count = count;
        t.trace.push(format!("count {count}"));
    }
    if t.trace.seen.len() < count {
        t.trace.seen.resize(count, None);
    }
    let id = t.trace.id;
    for at in 0..count {
        let place = t
            .rows
            .row(at)
            .map(|c| (core::ptr::from_ref(c).addr(), c.trace.host, c.trace.slot));
        match place {
            None => {
                if t.trace.seen[at].take().is_some() {
                    t.trace.push(format!("empty {at}"));
                }
            }
            Some((addr, host, slot)) => {
                if host == id && slot == at {
                    // The same row, perhaps moved with its arena (a
                    // growing vector of sockets).
                    t.trace.seen[at] = Some(addr);
                    continue;
                }
                if host != 0 {
                    t.trace
                        .stop(format!("row {at} came from another place or host"));
                    return;
                }
                let Some(c) = t.rows.row_mut(at) else {
                    continue;
                };
                c.trace.host = id;
                c.trace.slot = at;
                let (rx, tx, early, sacked) = row_shape(c);
                t.trace.seen[at] = Some(addr);
                let flight = c.flight.arena_len();
                let line = format!("seat {at} {rx} {tx} {early} {sacked} {flight}");
                t.trace.push(line);
            }
        }
    }
    for at in 0..count {
        let Some(c) = t.rows.row_mut(at) else {
            continue;
        };
        if c.trace.overflow {
            t.trace.stop(format!(
                "row {at} had more than {NOTES} setter calls of its own in a row between two host calls"
            ));
            return;
        }
        let len = c.trace.len + c.trace.text.len();
        let mut lines = Vec::with_capacity(len + 1);
        // Settings the caller wrote with no call of the row's in between
        // (a test's own write).
        let current = settings(&c.settings);
        if len == 0
            && c.trace
                .settings_seen
                .as_ref()
                .is_some_and(|seen| *seen != current)
        {
            lines.push(format!("U {at} settings {current}"));
        }
        c.trace.settings_seen = Some(current);
        c.trace.flush();
        for text in &c.trace.text {
            lines.push(format!("U {at} {text}"));
        }
        c.trace.clear();
        for l in lines {
            t.trace.push(l);
        }
    }
}

fn enter<M: Memory>(t: &mut Tcp<M>) -> bool {
    let depth = DEPTH.with(|d| d.replace(d.get() + 1));
    let outer = depth == 0 && t.trace.live() && recording();
    if outer {
        sync(t);
    }
    outer && t.trace.live()
}

fn leave<M: Memory>(t: &mut Tcp<M>, m: Mark, output: impl FnOnce() -> String) {
    DEPTH.with(|d| d.set(d.get() - 1));
    if !m.outer {
        return;
    }
    // A row's calls made by this host call are not the caller's.
    for at in 0..t.rows.count() {
        if let Some(c) = t.rows.row_mut(at) {
            c.trace.clear();
            c.trace.settings_seen = Some(settings(&c.settings));
        }
    }
    let out = output();
    let line = if out.is_empty() {
        m.line
    } else {
        format!("{} = {out}", m.line)
    };
    t.trace.push(line);
    t.trace.turn = t.turn;
    t.trace.mtu = t.link_mtu;
    t.trace.key = t.key;
}

/// The hooks of the host's calls (`#[traced(host::...)]`).
pub mod host {
    use super::{
        Debug, Errored, Mark, Memory, Network, String, Tcp, ToOwned, dbg, enter, errored, format,
        hex, host_answer, host_call, leave, net,
    };
    use crate::{Arenas, Arrived, Config, Name, SendParams, Syns, ToIp, ToUser, layout};
    use fictionet_core::Address;
    use fictionet_core::layer::{Header, Pulled, Rows};
    use fictionet_interface_datagrams::Query;
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
    use fictionet_interface_streams::{Call, Called, Notice};

    fn begin<M: Memory>(t: &mut Tcp<M>, line: impl FnOnce() -> String) -> Mark {
        let outer = enter(t);
        Mark {
            outer,
            line: if outer { line() } else { String::new() },
        }
    }

    fn option_dbg<T: Debug>(r: Option<&T>) -> String {
        match r {
            None => "none".to_owned(),
            Some(v) => dbg(v),
        }
    }

    /// The header of a host `Tcp::new` makes.
    pub struct NewMark {
        header: Result<String, String>,
    }

    /// Recorder hook.
    pub fn new_before<M: Memory>(config: &&Config, arenas: &Arenas<M>, key: &[u8; 32]) -> NewMark {
        let need = layout(config);
        let mut fits = arenas.rows.count() == need.rows && arenas.owed.as_ref().len() == need.owed;
        for at in 0..arenas.rows.count() {
            match arenas.rows.row(at) {
                Some(c) => {
                    fits &= super::row_shape(c)
                        == (need.receive_bytes, need.send_bytes, need.runs, need.runs);
                }
                None => fits = false,
            }
        }
        let seed = u32::from_le_bytes([key[0], key[1], key[2], key[3]]);
        let header = if !fits {
            Err("arenas other than layout's".to_owned())
        } else if key[4..].iter().all(|&b| b == 0) && config.resets == crate::RESETS {
            Ok(format!(
                "H {} {} {} {} {seed}",
                config.connections, config.receive_bytes, config.send_bytes, config.runs
            ))
        } else {
            Ok(format!(
                "HK {} {} {} {} {} {}",
                config.connections,
                config.receive_bytes,
                config.send_bytes,
                config.runs,
                config.resets,
                hex(key)
            ))
        };
        NewMark { header }
    }

    /// Recorder hook.
    pub fn new_after<M: Memory>(m: NewMark, r: &mut Option<Tcp<M>>) {
        let Some(t) = r else { return };
        if t.trace.id == 0 {
            return;
        }
        t.trace.started = true;
        t.trace.key = t.key;
        t.trace.count = t.rows.count();
        let id = t.trace.id;
        match m.header {
            Ok(h) => t.trace.push(h),
            Err(why) => {
                t.trace.stop(why);
                return;
            }
        }
        t.trace.seen.clear();
        for at in 0..t.rows.count() {
            let addr = t.rows.row_mut(at).map(|c| {
                c.trace.host = id;
                c.trace.slot = at;
                core::ptr::from_ref(&*c).addr()
            });
            t.trace.seen.push(addr);
        }
    }

    /// Recorder hook.
    pub fn take_before<M: Memory>(
        t: &mut Tcp<M>,
        network: &&Network,
        bytes: &&[u8],
        syns: &Syns,
        now: &u64,
    ) -> Mark {
        take_with_ce_before(t, network, bytes, syns, &false, now)
    }
    /// Recorder hook.
    pub fn take_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Arrived) {
        take_with_ce_after(m, t, r);
    }
    /// Recorder hook.
    pub fn take_with_ce_before<M: Memory>(
        t: &mut Tcp<M>,
        network: &&Network,
        bytes: &&[u8],
        syns: &Syns,
        ce: &bool,
        now: &u64,
    ) -> Mark {
        begin(t, || match (**network, syns) {
            (
                Network::V4 {
                    source,
                    destination,
                },
                Syns::Taken,
            ) => format!(
                "T {now} {} {source} {destination} {}",
                u8::from(*ce),
                hex(bytes)
            ),
            _ => format!(
                "TG {now} {} {} {} {}",
                u8::from(*ce),
                u8::from(matches!(syns, Syns::Taken)),
                net(network),
                hex(bytes)
            ),
        })
    }
    /// Recorder hook.
    pub fn take_with_ce_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Arrived) {
        let general = m.line.starts_with("TG");
        leave(t, m, || if general { dbg(r) } else { String::new() });
    }

    /// Recorder hook.
    pub fn report_before<M: Memory>(t: &mut Tcp<M>, e: &Errored<&[u8]>) -> Mark {
        begin(t, || format!("R {}", errored(e)))
    }
    /// Recorder hook.
    pub fn report_after<M: Memory>(m: Mark, t: &mut Tcp<M>, _r: &mut ()) {
        leave(t, m, String::new);
    }

    /// Recorder hook.
    pub fn choose_before<M: Memory>(t: &mut Tcp<M>, now: &u64) -> Mark {
        begin(t, || format!("choose {now}"))
    }
    /// Recorder hook.
    pub fn choose_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Option<(usize, Network)>) {
        leave(t, m, || match r {
            None => "none".to_owned(),
            Some((len, n)) => format!("{len} {}", net(n)),
        });
    }

    /// Recorder hook.
    pub fn pull_before<M: Memory>(t: &mut Tcp<M>, out: &&mut [u8], now: &u64) -> Mark {
        let len = out.len();
        begin(t, || {
            if len == 1600 {
                format!("P {now}")
            } else {
                format!("PG {now} {len}")
            }
        })
    }
    /// Recorder hook.
    pub fn pull_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        out: &&mut [u8],
        r: &mut Option<(usize, Network)>,
    ) {
        // The `P` line of `clause_corpus.rs`: no ` = `.
        let Mark { outer, line: head } = m;
        let line = match r {
            None => format!("{head} none"),
            Some((len, n)) => {
                let bytes = hex(&out[..*len]);
                match (head.starts_with("P "), *n) {
                    (
                        true,
                        Network::V4 {
                            source,
                            destination,
                        },
                    ) => format!("{head} {source} {destination} {bytes}"),
                    (true, _) => format!("PG {} 1600 {} {bytes}", &head[2..], net(n)),
                    (false, _) => format!("{head} {} {bytes}", net(n)),
                }
            }
        };
        let m = Mark { outer, line };
        leave(t, m, String::new);
    }

    /// Recorder hook.
    pub fn write_chosen_before<M: Memory>(t: &mut Tcp<M>, now: &u64, out: &&mut [u8]) -> Mark {
        begin(t, || format!("emit {now} {}", out.len()))
    }
    /// Recorder hook.
    pub fn write_chosen_after<M: Memory>(m: Mark, t: &mut Tcp<M>, out: &&mut [u8], _r: &mut ()) {
        leave(t, m, || hex(out));
    }

    macro_rules! at_now {
        ($before:ident, $after:ident, $word:literal) => {
            #[doc = "Recorder hook."]
            pub fn $before<M: Memory>(t: &mut Tcp<M>, now: &u64) -> Mark {
                begin(t, || format!(concat!($word, " {}"), now))
            }
            #[doc = "Recorder hook."]
            pub fn $after<M: Memory>(m: Mark, t: &mut Tcp<M>, _r: &mut ()) {
                leave(t, m, String::new);
            }
        };
    }

    at_now!(unsent_chosen_before, unsent_chosen_after, "unsent");
    at_now!(refused_chosen_before, refused_chosen_after, "refused");
    at_now!(deferred_chosen_before, deferred_chosen_after, "deferred");

    /// Recorder hook.
    pub fn too_large_chosen_before<M: Memory>(t: &mut Tcp<M>, now: &u64, mtu: &u32) -> Mark {
        begin(t, || format!("toolarge {now} {mtu}"))
    }
    /// Recorder hook.
    pub fn too_large_chosen_after<M: Memory>(m: Mark, t: &mut Tcp<M>, _r: &mut ()) {
        leave(t, m, String::new);
    }
    at_now!(tick_before, tick_after, "K");

    /// Recorder hook.
    pub fn clear_deferred_before<M: Memory>(t: &mut Tcp<M>) -> Mark {
        begin(t, || "unblock".to_owned())
    }
    /// Recorder hook.
    pub fn clear_deferred_after<M: Memory>(m: Mark, t: &mut Tcp<M>, _r: &mut ()) {
        leave(t, m, String::new);
    }

    /// Recorder hook.
    pub fn connect_before<M: Memory>(
        t: &mut Tcp<M>,
        at: &usize,
        e: &crate::Ends,
        now: &u64,
    ) -> Mark {
        begin(t, || format!("connect {at} {} {now}", super::ends(e)))
    }
    /// Recorder hook.
    pub fn connect_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        r: &mut Result<Name, crate::CallError>,
    ) {
        leave(t, m, || name_result(r));
    }
    /// Recorder hook.
    pub fn listen_before<M: Memory>(
        t: &mut Tcp<M>,
        at: &usize,
        port: &u16,
        b: &crate::Bound,
    ) -> Mark {
        begin(t, || format!("listen {at} {port} {}", super::bound(b)))
    }
    /// Recorder hook.
    pub fn listen_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        r: &mut Result<Name, crate::CallError>,
    ) {
        leave(t, m, || name_result(r));
    }

    fn name_result(r: &Result<Name, crate::CallError>) -> String {
        match r {
            Ok(n) => format!("named {} {}", n.row, n.generation),
            Err(e) => format!("err {e:?}"),
        }
    }

    /// Recorder hook.
    pub fn host_call_before<M: Memory>(
        t: &mut Tcp<M>,
        now: &u64,
        call: &TcpHostCall,
        data: &&[u8],
        out: &&mut [u8],
    ) -> Mark {
        begin(t, || {
            format!("C {now} {} {} {}", hex(data), out.len(), host_call(call))
        })
    }
    /// Recorder hook.
    pub fn host_call_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        out: &&mut [u8],
        r: &mut TcpHostAnswer,
    ) {
        leave(t, m, || host_answer(r, out));
    }

    /// Recorder hook.
    pub fn call_before<M: Memory>(
        t: &mut Tcp<M>,
        now: &u64,
        name: &&Name,
        call: &&Call<SendParams>,
    ) -> Mark {
        let n = **name;
        let line = |t: &mut Tcp<M>| {
            let what = match **call {
                Call::Send { count, params } => {
                    let bytes = t.rows.row_mut(n.row).map_or_else(String::new, |c| {
                        let free = c.send_buffer.free_mut();
                        hex(&free[..(count as usize).min(free.len())])
                    });
                    format!("send {bytes} {}", u8::from(params.urgent))
                }
                Call::Receive { count } => format!("receive {count}"),
                Call::Close => "close".to_owned(),
                Call::Abort => "abort".to_owned(),
            };
            format!("call {now} {} {} {what}", n.row, n.generation)
        };
        let outer = enter(t);
        Mark {
            outer,
            line: if outer { line(t) } else { String::new() },
        }
    }
    /// Recorder hook.
    pub fn call_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        r: &mut Called<Call<SendParams>, crate::CallError>,
    ) {
        leave(t, m, || match r {
            Called::Taken => "taken".to_owned(),
            Called::Waits(_) => "waits".to_owned(),
            Called::Gone(e) => format!("gone {e:?}"),
            Called::Refused(e) => format!("refused {e:?}"),
        });
    }

    /// A report pull's answer as its line writes it.
    #[must_use]
    pub fn pulled_text(r: &Pulled<ToUser>) -> String {
        match r {
            Pulled::Up(Notice::Readable { ready }) => format!("readable {ready}"),
            Pulled::Up(Notice::Report(n)) => format!("report {}", dbg(n)),
            Pulled::Up(Notice::Refused(e)) => format!("refused {e:?}"),
            Pulled::Taken => "taken".to_owned(),
            Pulled::Nothing => "nothing".to_owned(),
        }
    }

    /// Recorder hook.
    pub fn pull_report_before<M: Memory>(t: &mut Tcp<M>) -> Mark {
        begin(t, || "pull_report".to_owned())
    }
    /// Recorder hook.
    pub fn pull_report_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Pulled<ToUser>) {
        leave(t, m, || pulled_text(r));
    }
    /// Recorder hook.
    pub fn takes_pull_before<M: Memory>(t: &mut Tcp<M>, now: &u64) -> Mark {
        begin(t, || format!("report {now}"))
    }
    /// Recorder hook.
    pub fn takes_pull_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Pulled<ToUser>) {
        leave(t, m, || pulled_text(r));
    }
    /// Recorder hook.
    pub fn take_negative_advice_before<M: Memory>(t: &mut Tcp<M>) -> Mark {
        begin(t, || "advice".to_owned())
    }
    /// Recorder hook.
    pub fn take_negative_advice_after<M: Memory>(
        m: Mark,
        t: &mut Tcp<M>,
        r: &mut Option<Query<Address>>,
    ) {
        leave(t, m, || option_dbg(r.as_ref()));
    }
    /// Recorder hook.
    pub fn prepare_before<M: Memory>(t: &mut Tcp<M>, now: &u64) -> Mark {
        begin(t, || format!("prepare {now}"))
    }
    /// Recorder hook.
    pub fn prepare_after<M: Memory>(m: Mark, t: &mut Tcp<M>, r: &mut Option<Header<ToIp>>) {
        leave(t, m, || option_dbg(r.as_ref()));
    }

    /// Where an arrival's lines start, and its clock.
    #[derive(Clone, Copy)]
    pub struct ArriveMark {
        at: Option<usize>,
        now: u64,
    }

    /// Recorder hook. An arrival is recorded as the calls it makes (`T`,
    /// `TG`, `R`); one that makes none of those, or only `R`, steps the
    /// clock first: `L <now>`.
    pub fn arrive_before<M: Memory, X>(t: &mut Tcp<M>, now: &u64, _below: &X) -> ArriveMark {
        let outer =
            super::DEPTH.with(std::cell::Cell::get) == 0 && t.trace.live() && super::recording();
        if outer {
            super::sync(t);
        }
        ArriveMark {
            at: (outer && t.trace.live()).then_some(t.trace.lines.len()),
            now: *now,
        }
    }
    /// Recorder hook.
    pub fn arrive_after<M: Memory, X>(m: ArriveMark, t: &mut Tcp<M>, _r: &mut X) {
        let Some(at) = m.at else { return };
        if !t.trace.live() {
            return;
        }
        if t.trace.lines[at..]
            .iter()
            .all(|l| l.starts_with("R ") || l.starts_with("U "))
        {
            let line = format!("L {}", m.now);
            if t.trace.fits(&line) {
                t.trace.bytes += line.len() + 1;
                t.trace.lines.insert(at, line);
            }
        }
    }
}

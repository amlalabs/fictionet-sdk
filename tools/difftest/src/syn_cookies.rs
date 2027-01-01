//! A client told to wait by a SYN cookie.
//!
//! One connection of a Fictionet host's port is open, and a second client
//! holds the listener's only place, when a third asks. It gets a SYN,ACK that
//! the host keeps nothing of (RFC 4987 3.6), and its ACK is dropped without a
//! reply. Once the second is accepted, the third's next segment opens its
//! connection, of which the host now knows only what the cookie says. What the
//! guide and the RFCs promise of each step is checked.

use std::net::IpAddr;

use fictionet_core::Time;
use fictionet_difftest_guest::{GUEST_MAC, fill, mismatch};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::{Error, Net, OwnedNet, TcpListener, TcpStream};

use crate::dst::frames::{self, Ip4, Seg};
use crate::probe::resolved;
use crate::scenarios::{SUBJECT_MAC, peer_ip, subject_ip};
use crate::suite::{Cell, Options, Pairing};
use crate::udp_close::{Port, TCP, secrets, settled};
use crate::wire::{self, Packet, Tcp, Transport, flag};

const PORT: u16 = 5130;
/// The octets the host sends the third client, which fit in its buffer.
const TOTAL: usize = 4000;
const ISN: u32 = 0x4000_0000;

/// What the third client offers, and when it answers.
pub struct Case {
    /// Its name.
    pub name: &'static str,
    /// Over IPv6.
    pub v6: bool,
    /// The Maximum Segment Size in its SYN.
    pub offered: Option<u16>,
    /// How long it takes for its first ACK after the SYN,ACK.
    pub after_ms: u64,
}

const fn case(name: &'static str, v6: bool, offered: Option<u16>) -> Case {
    Case {
        name,
        v6,
        offered,
        after_ms: 1,
    }
}

/// Every case.
pub const CASES: &[Case] = &[
    case("syn-cookie", false, Some(1460)),
    case("syn-cookie-no-mss", false, None),
    case("syn-cookie-mss-536", false, Some(536)),
    case("syn-cookie-mss-1299", false, Some(1299)),
    case("syn-cookie-mss-9000", false, Some(9000)),
    case("syn-cookie-v6", true, Some(1440)),
    case("syn-cookie-no-mss-v6", true, None),
    case("syn-cookie-mss-1419-v6", true, Some(1419)),
    Case {
        after_ms: 59_000,
        ..case("syn-cookie-late", false, Some(1460))
    },
];

/// The host under test, and the clients' side of its link.
struct Host {
    net: OwnedNet,
    port: Port,
    now_ms: u64,
    listener: TcpListener,
    v6: bool,
}

impl Host {
    fn new(v6: bool) -> Result<Self, Error> {
        let mut port = Port::default();
        let hardware = HardwareAddress::Ethernet(EthernetAddress(GUEST_MAC));
        let net = Net::builder(hardware, secrets())
            .tcp_capacity(4)
            .udp_capacity(1)
            .syn_cookies([7; 32])
            .build(&mut port, Time::ZERO)?;
        let (mut net, port, now_ms) = settled(net, port, peer_ip(v6))?;
        let listener = net.listen(PORT, 1, TCP, TcpOptions::new())?;
        Ok(Self {
            net,
            port,
            now_ms,
            listener,
            v6,
        })
    }

    /// The host gets a segment of the client `sport`, and runs for `ms`: what
    /// it sends that client.
    fn gets(&mut self, sport: u16, seg: Seg, ms: u64) -> Vec<Tcp> {
        let (from, to): (IpAddr, IpAddr) = (subject_ip(self.v6), peer_ip(self.v6));
        let seg = Seg {
            sport,
            dport: PORT,
            window: 65535,
            ..seg
        };
        let packet = frames::ip_packet(from, to, 6, &frames::tcp(from, to, &seg), Ip4::default());
        let frame = frames::ethernet(SUBJECT_MAC, GUEST_MAC, &packet);
        self.port.rx.push_back(frame);
        self.runs(sport, ms)
    }

    fn runs(&mut self, sport: u16, ms: u64) -> Vec<Tcp> {
        let mut got = Vec::new();
        for _ in 0..ms {
            self.net
                .poll(Time::from_millis(self.now_ms), &mut self.port);
            self.now_ms += 1;
            for frame in std::mem::take(&mut self.port.tx) {
                self.port.rx.extend(resolved(&frame));
                if let Some(Packet::Ip(ip)) = wire::parse(&frame).map(|f| f.packet)
                    && let Transport::Tcp(t) = ip.transport
                    && t.dport == sport
                {
                    got.push(t);
                }
            }
        }
        got
    }

    /// The client `sport` opens a connection that finds a place.
    fn opens(&mut self, sport: u16) -> Result<(), String> {
        let syn = Seg {
            seq: ISN,
            flags: flag::SYN,
            ..Seg::default()
        };
        let [answer] = &self.gets(sport, syn, 20)[..] else {
            return Err(format!("client {sport}: no single answer to its SYN"));
        };
        let ack = answer.seq.wrapping_add(1);
        let none = self.gets(sport, segment(ISN + 1, ack, b""), 20);
        match none[..] {
            [] => Ok(()),
            _ => Err(format!("client {sport}: an answer to its ACK")),
        }
    }

    fn accepts(&mut self, who: &str) -> Result<TcpStream, String> {
        let taken = self.net.accept(&mut self.listener);
        taken
            .map_err(|e| e.to_string())?
            .ok_or_else(|| format!("no connection to accept for {who}"))
    }

    /// An ACK of what the host never sent is reset, with that number as the
    /// reset's sequence number (RFC 9293 3.10.7.1, 3.10.7.2).
    fn refuses_an_invented_ack(&mut self, sport: u16, ack: u32, when: &str) -> Result<(), String> {
        let got = self.gets(sport, segment(ISN + 1, ack, b""), 20);
        match &got[..] {
            [t] if t.flags == flag::RST && t.seq == ack => Ok(()),
            _ => Err(format!("{when}, an ACK of no cookie is not reset: {got:?}")),
        }
    }
}

/// A client's segment after its SYN.
fn segment(seq: u32, ack: u32, payload: &[u8]) -> Seg {
    Seg {
        seq,
        ack,
        flags: flag::ACK,
        payload: payload.to_vec(),
        ..Seg::default()
    }
}

/// The SYN of `case`'s third client and what follows, up to the connection:
/// the acknowledgment number of its segments.
fn waits(case: &Case, host: &mut Host) -> Result<u32, String> {
    // Window Scale 7, SACK-Permitted and Timestamps, which a cookie has no room
    // for.
    let mut options = vec![3, 3, 7, 4, 2, 8, 10, 0, 0, 0, 1, 0, 0, 0, 0];
    if let Some(mss) = case.offered {
        options.extend([2, 4]);
        options.extend(mss.to_be_bytes());
    }
    let syn = Seg {
        seq: ISN,
        flags: flag::SYN,
        options,
        ..Seg::default()
    };
    let got = host.gets(6002, syn, case.after_ms);
    let [answer] = &got[..] else {
        return Err(format!("no single answer to the SYN: {got:?}"));
    };
    let o = &answer.options;
    if answer.flags != flag::SYN | flag::ACK
        || answer.ack != ISN + 1
        || answer.window != 0
        || o.mss.is_none()
        || o.wscale.is_some()
        || o.sack_permitted
        || o.timestamps.is_some()
    {
        return Err(format!(
            "not a SYN,ACK with window 0 and only an MSS option: {answer:?}"
        ));
    }
    let ack = answer.seq.wrapping_add(1);
    let got = host.gets(6002, segment(ISN + 1, ack, b""), 300);
    if !got.is_empty() {
        return Err(format!("an answer to the ACK that waits: {got:?}"));
    }
    host.refuses_an_invented_ack(6003, ack, "while clients wait")?;
    let _second = host.accepts("the second client")?;
    host.refuses_an_invented_ack(6003, ack, "while the port listens")?;

    // The probe of a window of 0 opens it, and the octet goes again.
    let got = host.gets(6002, segment(ISN + 1, ack, b"x"), 20);
    match &got[..] {
        [t] if t.flags == flag::ACK && t.ack == ISN + 1 && t.window > 0 => {}
        _ => return Err(format!("the probe is not told of a window: {got:?}")),
    }
    Ok(ack)
}

/// Runs `case`, whose third client has to get no segment of more than `most`
/// octets.
///
/// # Errors
///
/// What was wrong.
pub fn run_case(case: &Case, most: usize) -> Result<(), String> {
    let mut host = Host::new(case.v6).map_err(|e| e.to_string())?;
    host.opens(6000)?;
    let _first = host.accepts("the first client")?;
    host.opens(6001)?;
    let ack = waits(case, &mut host)?;
    let mut got = host.gets(6002, segment(ISN + 1, ack, b"x"), 20);
    let third = host.accepts("the third client")?;
    let mut read = [0; 8];
    let mut stream = host.net.tcp_mut(&third);
    match stream.recv(&mut read) {
        Ok(1) if read[0] == b'x' => {}
        other => return Err(format!("the third client's octet: {other:?}")),
    }
    let mut data = vec![0; TOTAL];
    fill(1, 0, &mut data);
    match stream.send(&data) {
        Ok(TOTAL) => {}
        other => return Err(format!("the host's own octets: {other:?}")),
    }
    let mut taken = 0;
    for _ in 0..50 {
        for t in std::mem::take(&mut got) {
            if t.flags & (flag::SYN | flag::RST) != 0 || t.options_len != 0 {
                return Err(format!("not what the connection agreed on: {t:?}"));
            }
            if t.payload.len() > most {
                return Err(format!(
                    "a segment of {} octets to a client that takes {most} (RFC 9293 3.7.1 MUST-15, MUST-16)",
                    t.payload.len()
                ));
            }
            let at = t.seq.wrapping_sub(ack) as usize;
            if mismatch(1, at as u64, &t.payload).is_some() {
                return Err(format!("wrong octets at {at}"));
            }
            if at <= taken {
                taken = taken.max(at + t.payload.len());
            }
        }
        if taken == TOTAL {
            return Ok(());
        }
        got = host.gets(
            6002,
            segment(ISN + 2, ack.wrapping_add(taken as u32), b""),
            20,
        );
    }
    Err(format!("{taken} of {TOTAL} octets in a second"))
}

/// The cases on Fictionet. Linux is not asked: a SYN,ACK with its cookie offers
/// a window, so its clients do not wait.
#[must_use]
pub fn run(options: &Options) -> Vec<Cell> {
    let is_wanted = |c: &&Case| options.only.as_ref().is_none_or(|o| c.name.contains(&**o));
    let wanted = CASES.iter().filter(is_wanted);
    wanted
        .map(|case| {
            // "If an MSS Option is not received at connection setup, TCP
            // implementations MUST assume a default send MSS of 536 (576 - 40)
            // for IPv4 or 1220 (1280 - 60) for IPv6" (RFC 9293 3.7.1).
            let default = if case.v6 { 1220 } else { 536 };
            let most = case.offered.unwrap_or(default);
            let problems = run_case(case, most.into()).err();
            Cell {
                scenario: case.name.into(),
                pairing: Pairing::OursSmol,
                problems: problems.into_iter().collect(),
                violations: Vec::new(),
                peer_violations: Vec::new(),
                peer_failure: Vec::new(),
                peer: None,
                unsettled: Vec::new(),
                is_harness_failure: false,
                elapsed_ms: 0,
                trace: Vec::new(),
                states: String::new(),
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::{case, run_case};

    #[test]
    fn a_segment_over_the_offered_size_is_found() {
        // The host hears 1460 where the client would say 536.
        let case = case("", false, Some(1460));
        assert_eq!(run_case(&case, 1460), Ok(()));
        let why = run_case(&case, 536).unwrap_err();
        assert!(why.contains("MUST-16"), "{why}");
    }
}

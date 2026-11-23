//! ICMP errors about a connection's segments (RFC 1122 section 4.2.3.9,
//! RFC 5461, RFC 5927, RFC 1191 and RFC 8201).

use fictionet_interface_datagrams::IcmpMessage;
use fictionet_proto_tcp::segment::Network;

use crate::arrive::TIMESTAMPS_LEN;
use crate::assemble::Run;
use crate::conn::{Conn, Stamps, State};
use crate::seq::lift_seq;

/// What an ICMP or `ICMPv6` message says, as TCP acts on it (RFC 792,
/// RFC 1191 section 4, RFC 4443 sections 3.1 to 3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reading {
    /// Source Quench (ICMP type 4).
    Quench,
    /// Fragmentation needed and DF set (ICMP type 3, code 4, the Next-Hop
    /// MTU in the low sixteen of the four octets), or Packet Too Big
    /// (`ICMPv6` type 2, all thirty-two): the MTU reported.
    TooBig(u32),
    /// Protocol or Port Unreachable (ICMP type 3, codes 2 and 3): hard
    /// errors (RFC 9293 section 3.9.2.2: "For ICMP these include
    /// Destination Unreachable -- codes 2-4"; code 4 is read as `TooBig`).
    /// RFC 9293 names no `ICMPv6` hard error, so none is read as one.
    Hard,
    /// Any other error: soft.
    Soft,
}

/// What `message`, an ICMP message (`v6` false) or an `ICMPv6` one, says.
const fn reading(message: IcmpMessage, v6: bool) -> Reading {
    let r = message.rest;
    if v6 {
        if message.kind == 2 {
            let mtu = ((r[0] as u32) << 24) | ((r[1] as u32) << 16) | ((r[2] as u32) << 8);
            return Reading::TooBig(mtu | r[3] as u32);
        }
        return Reading::Soft;
    }
    if message.kind == 4 {
        return Reading::Quench;
    }
    if message.kind == 3 {
        if message.code == 4 {
            return Reading::TooBig(((r[2] as u32) << 8) | r[3] as u32);
        }
        if (message.code == 2) | (message.code == 3) {
            return Reading::Hard;
        }
    }
    Reading::Soft
}

/// What an ICMP error does to its connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Nothing, or a change kept in the row.
    Kept,
    /// The connection is aborted.
    Abort,
}

/// The smallest IPv4 MTU (RFC 791 section 3.2: "Every internet module must
/// be able to forward a datagram of 68 octets without further
/// fragmentation"): a smaller one reported is not believed.
pub const MTU_MIN_V4: u32 = 68;
/// The IPv6 minimum link MTU (RFC 8200 section 5).
///
/// A Packet Too Big reporting less lowers the estimate only to it (RFC
/// 8201 section 4: "A node MUST NOT reduce its estimate of the Path MTU
/// below the IPv6 minimum link MTU").
pub const MTU_MIN_V6: u32 = 1280;

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// An ICMP error `message` (an `ICMPv6` one when `v6`) about this
    /// connection's segment whose sequence number was `quoted_seq`.
    ///
    /// The error counts only when the quoted sequence number is one this
    /// end sent and has not seen acknowledged, SND.UNA up to SND.NXT (RFC
    /// 5927 section 4.1). Then: a Source Quench is discarded (RFC 6633
    /// section 3); fragmentation needed or Packet Too Big lowers
    /// Eff.snd.MSS to the reported MTU (RFC 1191 section 6.1, RFC 8201
    /// section 5.2, with RFC 9293 section 3.7.1's formula); ICMP Protocol
    /// and Port Unreachable abort a connection in SYN-SENT (RFC 9293 section
    /// 3.9.2.2: "These are hard error conditions, so TCP implementations
    /// SHOULD abort the connection (SHLD-26)"; RFC 5461 section 4 keeps
    /// them soft once synchronized), and nothing else aborts it;
    /// every other error is soft: the connection goes on and keeps it for
    /// the application (RFC 1122 section 4.2.3.9: "TCP MUST NOT abort the
    /// connection, and it SHOULD make the information available to the
    /// application").
    pub fn icmp_error(&mut self, message: IcmpMessage, v6: bool, quoted_seq: u32) -> Effect {
        let said = reading(message, v6);
        if matches!(said, Reading::Quench) {
            return Effect::Kept;
        }
        let position = lift_seq(self.send.una, quoted_seq);
        if position < self.send.una {
            return Effect::Kept;
        }
        if position >= self.send.max {
            return Effect::Kept;
        }
        if let Reading::TooBig(mtu) = said {
            self.path_mtu(mtu);
            return Effect::Kept;
        }
        let hard = matches!(said, Reading::Hard);
        let opening = matches!(self.state, State::SynSent);
        if hard & opening {
            return Effect::Abort;
        }
        self.soft_error = Some(message);
        let enabled = self.reports.enabled;
        if matches!(enabled, crate::conn::ReportSwitch::On) {
            self.reports.icmp = crate::conn::IcmpReport {
                active: true,
                ipv6: v6,
                kind: message.kind,
                code: message.code,
            };
            self.reports.pending = true;
        }
        self.changed = true;
        Effect::Kept
    }

    /// The path's MTU reported as `mtu`: `Eff.snd.MSS = min(SendMSS + 20,
    /// MMS_S) - TCPhdrsize - IPoptionsize` (RFC 9293 section 3.7.1), with
    /// `MMS_S` the reported MTU less the IP header, lowered only.
    fn path_mtu(&mut self, mtu: u32) {
        let v6 = matches!(self.ends.network, Network::V6 { .. });
        let (ip, floor) = if v6 {
            (40, MTU_MIN_V6)
        } else {
            (20, MTU_MIN_V4)
        };
        let reported = if v6 & (mtu < floor) { floor } else { mtu };
        if reported < floor {
            return;
        }
        let options = match self.agreed.stamps {
            Stamps::On => TIMESTAMPS_LEN,
            Stamps::Off => 0,
        };
        let room = u64::from(reported);
        if room <= ip + 20 + options {
            return;
        }
        let mss = room - ip - 20 - options;
        if mss < self.agreed.send_mss {
            self.agreed.send_mss = mss;
            self.owes = true;
        }
    }
}

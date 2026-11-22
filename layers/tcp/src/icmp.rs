//! ICMP errors about a connection's segments (RFC 1122 section 4.2.3.9,
//! RFC 5461, RFC 5927, RFC 1191 and RFC 8201).

use fictionet_layer_boundary::Message;
use fictionet_proto_tcp::segment::Network;

use crate::arrive::TIMESTAMPS_LEN;
use crate::conn::{Conn, Stamps, State};
use crate::seq::lift_seq;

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

impl<B: AsRef<[u8]> + AsMut<[u8]>> Conn<B> {
    /// An ICMP error `message` about this connection's segment whose
    /// sequence number was `seq`.
    ///
    /// The error counts only when the quoted sequence number is one this
    /// end sent and has not seen acknowledged, SND.UNA up to SND.NXT (RFC
    /// 5927 section 4.1). Then: a Source Quench is discarded (RFC 6633
    /// section 3); fragmentation needed or Packet Too Big lowers
    /// Eff.snd.MSS to the reported MTU (RFC 1191 section 6.1, RFC 8201
    /// section 5.2, with RFC 9293 section 3.7.1's formula); Protocol and
    /// Port Unreachable abort a connection in SYN-SENT (RFC 1122 section
    /// 4.2.3.9: "These are hard error conditions, so TCP SHOULD abort the
    /// connection"; RFC 5461 section 4 keeps them soft once synchronized);
    /// every other error is soft: the connection goes on and keeps it for
    /// the application (RFC 1122 section 4.2.3.9: "TCP MUST NOT abort the
    /// connection, and it SHOULD make the information available to the
    /// application").
    pub fn icmp_error(&mut self, message: Message, seq: u32) -> Effect {
        if matches!(message, Message::Quench) {
            return Effect::Kept;
        }
        let position = lift_seq(self.send.una, seq);
        if position < self.send.una {
            return Effect::Kept;
        }
        if position >= self.send.next {
            return Effect::Kept;
        }
        if let Message::TooBig(mtu) = message {
            self.path_mtu(mtu);
            return Effect::Kept;
        }
        let hard = match message {
            Message::Unreachable(code) => (code == 2) | (code == 3),
            _ => false,
        };
        let opening = matches!(self.state, State::SynSent);
        if hard & opening {
            return Effect::Abort;
        }
        self.soft_error = Some(message);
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

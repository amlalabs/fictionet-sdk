//! Stateless SYN handshake cookies for an exhausted listener's backlog.

use fictionet_core::CookieKey;
use fictionet_core::siphash::{fold_key, siphash24};
use fictionet_proto_tcp::segment::{Decoded, Network, Outgoing, Permitted, Summary};

use crate::arrive::{ACK, FIN, RST, SYN, Seg};
use crate::conn::{DEFAULT_MSS_V4, DEFAULT_MSS_V6, State, device_mss};
use crate::{
    Arrived, Ends, Memory, NO_RESET, Owed, Syns, Tcp, be32, ends_of, mapped_source, syn_ignored_at,
};
use fictionet_core::layer::Rows;

const EPOCH_MS: u64 = 60_000;
const MSS_V4: [u16; 4] = [536, 1300, 1440, 1460];
const MSS_V6: [u16; 4] = [1220, 1420, 1440, 8940];
// The low two bits hold the authenticated MSS bucket and the high
// thirty bits hold the SipHash tag.
const MSS_BITS: u32 = 2;
const MSS_MASK: u32 = (1 << MSS_BITS) - 1;

/// Issues and validates cookies for one host, using its own entropy source.
#[derive(Clone, Copy)]
pub struct CookieCodec {
    key: [u8; 32],
}

impl CookieCodec {
    /// Takes ownership of this host's independently sourced cookie key.
    #[must_use]
    pub const fn new(key: CookieKey) -> Self {
        Self {
            key: key.into_key(),
        }
    }

    /// Returns the SYN,ACK sequence number for an eligible listener's peer.
    /// An MSS below the table floor has no encoding. Rounding it up
    /// could cause a reconstructed connection to exceed the peer's MSS.
    #[must_use]
    pub fn issue(&self, ends: &Ends, peer_isn: u32, peer_mss: u16, now: u64) -> Option<u32> {
        let table = mss_table(&ends.network);
        let index = if peer_mss >= table[3] {
            3
        } else if peer_mss >= table[2] {
            2
        } else if peer_mss >= table[1] {
            1
        } else if peer_mss >= table[0] {
            0
        } else {
            return None;
        };
        Some(self.encode(ends, peer_isn, now / EPOCH_MS, index))
    }

    /// Builds the payload-free SYN,ACK a listener can queue on overflow.
    /// Both MSS values come from the listener's current route and peer offer.
    /// The reply advertises MSS without negotiating other options, and
    /// offers window 0: no row can take text while a cookie is sent, so a
    /// conforming peer sends only segments at SEG.SEQ = IRS+1, each of
    /// which confirms the cookie.
    #[must_use]
    pub fn syn_ack(
        &self,
        ends: &Ends,
        peer_isn: u32,
        peer_mss: u16,
        advertised_mss: u16,
        now: u64,
    ) -> Option<Outgoing> {
        if advertised_mss == 0 {
            return None;
        }
        let Some(sequence) = self.issue(ends, peer_isn, peer_mss, now) else {
            return None;
        };
        let mut options = Summary::absent();
        options.mss = Some(advertised_mss);
        Some(Outgoing {
            source_port: ends.local_port,
            destination_port: ends.remote_port,
            sequence,
            acknowledgment: peer_isn.wrapping_add(1),
            flags: SYN | ACK,
            window: 0,
            urgent: 0,
            options,
        })
    }

    /// Validates the SYN,ACK sequence number and returns the peer's MSS
    /// bucket. The current and previous 60-second epochs give a lifetime
    /// of 60 to 120 seconds. The caller checks that a listener can take the peer.
    #[must_use]
    pub fn validate(&self, ends: &Ends, peer_isn: u32, token: u32, now: u64) -> Option<u16> {
        let bucket = token & MSS_MASK;
        let epoch = now / EPOCH_MS;
        if token != self.encode(ends, peer_isn, epoch, bucket)
            && (epoch == 0 || token != self.encode(ends, peer_isn, epoch - 1, bucket))
        {
            return None;
        }
        Some(mss_table(&ends.network)[bucket as usize])
    }

    fn encode(&self, ends: &Ends, peer_isn: u32, epoch: u64, bucket: u32) -> u32 {
        let mut message = [0; 49];
        let at = match ends.network {
            Network::V4 {
                source,
                destination,
            } => {
                message[..4].copy_from_slice(&source.to_be_bytes());
                message[4..8].copy_from_slice(&destination.to_be_bytes());
                8
            }
            Network::V6 {
                source,
                destination,
            } => {
                message[..16].copy_from_slice(&source.to_be_bytes());
                message[16..32].copy_from_slice(&destination.to_be_bytes());
                32
            }
        };
        message[at..at + 2].copy_from_slice(&ends.local_port.to_be_bytes());
        message[at + 2..at + 4].copy_from_slice(&ends.remote_port.to_be_bytes());
        message[at + 4..at + 8].copy_from_slice(&peer_isn.to_be_bytes());
        message[at + 8..at + 16].copy_from_slice(&epoch.to_be_bytes());
        message[at + 16] = bucket as u8;

        let (k0, k1) = fold_key(&self.key);
        ((siphash24(k0, k1, &message[..at + 17]) as u32) << MSS_BITS) | bucket
    }
}

impl<M: Memory> Tcp<M> {
    /// A bare SYN to an occupied passive binding can be answered without
    /// taking a row. A valid final ACK waits for a live listener to appear.
    #[cold]
    pub(crate) fn cookie_overflow(
        &mut self,
        network: &Network,
        decoded: &Decoded,
        seg: &Seg,
        now: u64,
        mtu: u32,
    ) -> Option<Arrived> {
        let Some(codec) = &self.cookies else {
            return None;
        };
        let source_port = decoded.fields.source_port;
        let destination_port = decoded.fields.destination_port;
        let Some(at) = self.persistent_listener_slot(network, destination_port) else {
            return None;
        };
        let ends = ends_of(network, source_port, destination_port);
        if seg.flags & (SYN | ACK | RST | FIN) != SYN {
            return if self.cookie_of(&ends, seg, now).is_some() {
                Some(Arrived::Dropped)
            } else {
                None
            };
        }
        if mapped_source(network) {
            return Some(Arrived::Dropped);
        }
        let route_mss = device_mss(network, mtu);
        if route_mss < 4 {
            return None;
        }
        let peer_mss = decoded.options.mss.unwrap_or(match network {
            Network::V4 { .. } => DEFAULT_MSS_V4 as u16,
            Network::V6 { .. } => DEFAULT_MSS_V6 as u16,
        });
        let Some(reply) = codec.syn_ack(
            &ends,
            seg.seq,
            peer_mss,
            route_mss.min(u64::from(u16::MAX)) as u16,
            now,
        ) else {
            return None;
        };
        let Some(syn_mss) = reply.options.mss else {
            return None;
        };
        let Some(listener) = self.rows.row(at) else {
            return None;
        };
        let owed = Owed {
            ends,
            seq: reply.sequence,
            ack: reply.acknowledgment,
            flags: reply.flags,
            syn_mss,
            tos: listener.settings.listener_tos,
            ..NO_RESET
        };
        Some(if self.queue_owed(owed) {
            Arrived::Cookie
        } else {
            Arrived::Untaken
        })
    }

    /// Returns the peer MSS and ISN a segment confirms under the active cookie
    /// key: first tries `SEG.SEQ - 1` (the ACK of a handshake), then `SEG.SEQ`
    /// (a zero-window probe at the IRS, as Linux's `tcp_xmit_probe_skb` sends).
    fn cookie_of(&self, ends: &Ends, seg: &Seg, now: u64) -> Option<(u16, u32)> {
        let Some(sent_at) = self.cookie_sent_at else {
            return None;
        };
        if seg.flags & (SYN | ACK | RST) != ACK || now.saturating_sub(sent_at) >= 2 * EPOCH_MS {
            return None;
        }
        let Some(codec) = &self.cookies else {
            return None;
        };
        let token = seg.ack.wrapping_sub(1);
        let after = seg.seq.wrapping_sub(1);
        if let Some(mss) = codec.validate(ends, after, token, now) {
            return Some((mss, after));
        }
        match codec.validate(ends, seg.seq, token, now) {
            Some(mss) => Some((mss, seg.seq)),
            None => None,
        }
    }

    /// Whether the row `found` for the ACK in `segment` listens and the ACK
    /// confirms a cookie: it then opens a connection (`open_cookie_listener`).
    pub(crate) fn confirms_cookie(
        &self,
        found: Option<usize>,
        ends: &Ends,
        segment: &[u8],
        now: u64,
    ) -> bool {
        let Some(at) = found else {
            return false;
        };
        let Some(row) = self.rows.row(at) else {
            return false;
        };
        if !matches!(row.incarnation.state, State::Listen) {
            return false;
        }
        let seg = Seg {
            seq: be32(segment, 4),
            ack: be32(segment, 8),
            flags: segment[13],
            window: 0,
            urgent: 0,
            at: 0,
            text: 0,
            stamps: None,
        };
        self.cookie_of(ends, &seg, now).is_some()
    }

    /// The cookie step of the general path on the row at `at`, before the
    /// row takes the segment: with a key, an ACK without SYN or RST may confirm
    /// a cookie, seated at the device MTU `mtu` or, with none, the one
    /// `take_cookie_ack` put in `cookie_ack_mtu`. Inlined, with the test made
    /// here rather than in the cold call: a call to a cold function on every
    /// segment's path would make the rest of that path cold too.
    #[allow(
        clippy::inline_always,
        reason = "the test is a few instructions on every general-path segment"
    )]
    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn confirm_cookie(
        &mut self,
        at: usize,
        network: &Network,
        decoded: &Decoded,
        seg: &Seg,
        syns: Syns,
        now: u64,
        mtu: u32,
    ) {
        if self.cookies.is_some() && seg.flags & (SYN | ACK | RST) == ACK {
            let cookie_mtu = if mtu == 0 { self.cookie_ack_mtu } else { mtu };
            self.open_cookie_listener(at, network, decoded, seg, syns, now, cookie_mtu);
        }
    }

    /// Seats the already sent SYN,ACK on the selected listener so the
    /// ordinary SYN-RECEIVED path processes the real ACK. The cookie
    /// offered window 0, so whatever the confirmation carries (text, FIN)
    /// is left untaken by the zero-window allowance; the row then owes an
    /// ACK with its real window and the peer resends. A confirmation whose
    /// rebuilt SYN TCP would ignore (`syn_ignored_at` with IP's verdicts
    /// `syns`), or one from an IPv4-mapped source, opens nothing.
    #[cold]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_cookie_listener(
        &mut self,
        at: usize,
        network: &Network,
        decoded: &Decoded,
        seg: &Seg,
        syns: Syns,
        now: u64,
        mtu: u32,
    ) {
        let Some(row) = self.rows.row(at) else {
            return;
        };
        if !matches!(row.incarnation.state, State::Listen) {
            return;
        }
        let ends = ends_of(
            network,
            decoded.fields.source_port,
            decoded.fields.destination_port,
        );
        let Some((peer_mss, peer_isn)) = self.cookie_of(&ends, seg, now) else {
            return;
        };
        if device_mss(&ends.network, mtu) == 0 {
            return;
        }
        // The SYN the cookie stood for is rebuilt from this ACK and arrives
        // as the ACK did. One TCP ignores (RFC 9293 section 3.9.2.3, MUST-57
        // and MUST-63) opens nothing, and neither does one a listener drops
        // for its IPv4-mapped source.
        if syn_ignored_at(syns, network) || mapped_source(network) {
            return;
        }
        let Some(row) = self.rows.row_mut(at) else {
            return;
        };
        let syn = Seg {
            seq: peer_isn,
            ack: 0,
            flags: SYN,
            window: seg.window,
            urgent: 0,
            at: 0,
            text: 0,
            stamps: None,
        };
        row.accept_syn_with_mtu(Some(peer_mss), None, Permitted::No, syn, ends, now, mtu);
        row.incarnation.recv.edge = row.incarnation.recv.next;
        // The SYN,ACK offered no receive room. Announce this row's window
        // now that it owns the connection.
        if row.room() != 0 {
            row.incarnation.ack_owed = true;
        }
        row.seat_iss(seg.ack.wrapping_sub(1));
        let sent = row.incarnation.send.iss + 1;
        row.incarnation.send.next = sent;
        row.incarnation.send.max = sent;
        row.set_retransmit(now.saturating_add(row.rto_ms()));
        row.incarnation.resend = crate::congestion::Resend::No;
    }
}

const fn mss_table(network: &Network) -> &'static [u16; 4] {
    match network {
        Network::V4 { .. } => &MSS_V4,
        Network::V6 { .. } => &MSS_V6,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ENDS: Ends = Ends {
        network: Network::V4 {
            source: 0x0a00_0002,
            destination: 0x0a00_0001,
        },
        local_port: 80,
        remote_port: 40000,
    };

    #[test]
    fn cookie_does_not_raise_a_small_peer_mss() {
        let codec = CookieCodec::new(CookieKey::new([7; 32]));
        let v6 = Ends {
            network: Network::V6 {
                source: 1,
                destination: 2,
            },
            ..ENDS
        };
        for (ends, floor) in [(ENDS, 536), (v6, 1220)] {
            assert!(codec.issue(&ends, 1234, floor - 1, 0).is_none());
            let cookie = codec.issue(&ends, 1234, floor, 0).unwrap();
            assert_eq!(codec.validate(&ends, 1234, cookie, 0), Some(floor));
        }
    }

    #[test]
    fn cookie_keeps_the_authenticated_mss_until_its_epoch_expires() {
        let codec = CookieCodec::new(CookieKey::new([7; 32]));
        for issued in [0, EPOCH_MS - 1] {
            let cookie = codec.issue(&ENDS, 1234, 1459, issued).unwrap();
            assert_eq!(codec.validate(&ENDS, 1234, cookie, issued), Some(1440));
            assert_eq!(
                codec.validate(&ENDS, 1234, cookie, 2 * EPOCH_MS - 1),
                Some(1440)
            );
            assert_eq!(codec.validate(&ENDS, 1234, cookie, 2 * EPOCH_MS), None);
            assert_eq!(codec.validate(&ENDS, 1234, cookie, 16 * EPOCH_MS), None);
        }
    }

    #[test]
    fn cookie_reply_offers_the_route_mss_and_no_window() {
        use fictionet_proto_tcp::segment;

        let codec = CookieCodec::new(CookieKey::new([7; 32]));
        let peer_isn = u32::MAX;
        let reply = codec.syn_ack(&ENDS, peer_isn, 1460, 960, 0).unwrap();
        let len = segment::header_len(&ENDS.network, &reply, 0, 0).unwrap();
        let mut bytes = [0; segment::FIXED_LEN + 4];
        assert_eq!(len, bytes.len());
        assert!(segment::write(&ENDS.network, &reply, &[], len, &mut bytes));
        let decoded = segment::decode_received(&ENDS.network, &bytes).unwrap();

        assert_eq!(decoded.fields.source_port, ENDS.local_port);
        assert_eq!(decoded.fields.destination_port, ENDS.remote_port);
        assert_eq!(decoded.fields.acknowledgment, 0);
        assert_eq!(decoded.fields.flags, SYN | ACK);
        assert_eq!(
            decoded.fields.window, 0,
            "a cookie SYN,ACK offers no window, whatever the listener's"
        );
        assert_eq!(decoded.options.mss, Some(960));
        assert_eq!(
            codec.validate(&ENDS, peer_isn, decoded.fields.sequence, 0),
            Some(1460)
        );
        assert!(codec.syn_ack(&ENDS, peer_isn, 1460, 0, 0).is_none());
    }

    #[test]
    fn cookie_validation_requires_the_same_peer_and_key() {
        let codec = CookieCodec::new(CookieKey::new([7; 32]));
        let other_host = CookieCodec::new(CookieKey::new([8; 32]));
        let cookie = codec.issue(&ENDS, 1234, 1460, 0).unwrap();
        let other_peer = Ends {
            remote_port: 40001,
            ..ENDS
        };
        assert_eq!(codec.validate(&other_peer, 1234, cookie, 0), None);
        assert_eq!(codec.validate(&ENDS, 1235, cookie, 0), None);
        assert_eq!(other_host.validate(&ENDS, 1234, cookie, 0), None);
    }
}

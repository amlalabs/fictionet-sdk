//! ICMP errors about a connection's segments (RFC 1122 section 4.2.3.9,
//! RFC 5461, RFC 5927, RFC 1191 and RFC 8201).

use fictionet_interface_datagrams::IcmpMessage;
#[cfg(feature = "trace")]
use fictionet_layer_tcp_trace_derive::traced;
use fictionet_proto_ip::{ipv4, ipv6};
use fictionet_proto_tcp::segment::{FIXED_LEN, Network};

use crate::arrive::TIMESTAMPS_LEN;
use crate::assemble::Run;
use crate::conn::{Conn, Opened, Stamps, State};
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
    /// Protocol or Port Unreachable (ICMP type 3, codes 2 and 3; RFC 9293
    /// section 3.9.2.2) or `ICMPv6` Destination Unreachable codes 1 and 4
    /// (RFC 5927 section 5.1): hard errors.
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
        if message.kind == 1 && ((message.code == 1) | (message.code == 4)) {
            return Reading::Hard;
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
pub const MTU_MIN_V4: u32 = ipv4::MIN_FORWARD_MTU as u32;
// The default IPv4 path MTU floor shared with the IP layer.
pub const PATH_MTU_FLOOR_V4: u64 =
    fictionet_interface_datagrams::DEFAULT_IPV4_PATH_MTU_FLOOR as u64;
/// The IPv6 minimum link MTU (RFC 8200 section 5).
///
/// A Packet Too Big reporting less than 1280 is discarded (RFC 8201
/// section 4: "If a node receives a Packet Too Big message reporting a
/// next-hop MTU that is less than the IPv6 minimum link MTU, it must
/// discard it").
pub const MTU_MIN_V6: u32 = 1280;

/// RFC 1191 §7 plateau table step-down for IPv4 Fragmentation Needed with
/// `Next-Hop MTU == 0` (old router, RFC 1191 §§3, 5).
const fn plateau_below(mtu: u64) -> u32 {
    if mtu > 17914 {
        17914
    } else if mtu > 8166 {
        8166
    } else if mtu > 4352 {
        4352
    } else if mtu > 2002 {
        2002
    } else if mtu > 1492 {
        1492
    } else if mtu > 1006 {
        1006
    } else if mtu > 508 {
        508
    } else if mtu > 296 {
        296
    } else {
        MTU_MIN_V4
    }
}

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
    /// and Port Unreachable abort an opening connection (RFC 9293 section
    /// 3.9.2.2). Other errors and hard errors after synchronization are
    /// retained for the application (RFC 1122 section 4.2.3.9: "TCP MUST NOT abort the
    /// connection, and it SHOULD make the information available to the
    /// application").
    #[cfg_attr(feature = "trace", traced(conn::icmp_error))]
    pub fn icmp_error(&mut self, message: IcmpMessage, v6: bool, quoted_seq: u32) -> Effect {
        self.icmp_error_with_quote(message, v6, quoted_seq, 0, 0)
    }

    /// Like [`Conn::icmp_error`], also carrying the quoted IPv4 header's
    /// Total Length (`quoted_total_len`) and `4 * IHL` (`quoted_ihl_bytes`)
    /// so an old-router IPv4 Fragmentation Needed notice with Next-Hop MTU 0
    /// selects the RFC 1191 section 5 plateau below the quoted datagram's
    /// size rather than walking down on every notice of a burst.
    #[cfg_attr(feature = "trace", traced(conn::icmp_error_with_quote))]
    pub fn icmp_error_with_quote(
        &mut self,
        message: IcmpMessage,
        v6: bool,
        quoted_seq: u32,
        quoted_total_len: u16,
        quoted_ihl_bytes: u16,
    ) -> Effect {
        let said = reading(message, v6);
        if matches!(said, Reading::Quench) {
            return Effect::Kept;
        }
        if !self.sent_unacknowledged(quoted_seq) {
            return Effect::Kept;
        }
        if let Reading::TooBig(mtu) = said {
            let previous_mss = self.incarnation.agreed.send_mss;
            self.path_mtu(mtu, quoted_total_len, quoted_ihl_bytes, true);
            if (self.incarnation.agreed.send_mss < previous_mss)
                & (self.incarnation.send.iss < self.incarnation.send.una)
            {
                let send = &self.incarnation.send;
                self.flight
                    .begin_retry(send.una, send.max, self.incarnation.agreed.send_mss);
                self.owes = true;
            }
            return Effect::Kept;
        }
        let abort = matches!(said, Reading::Hard)
            && matches!(self.incarnation.state, State::SynSent | State::SynReceived);
        if !abort {
            self.incarnation.soft_error = Some(message);
        }
        let enabled = self.settings.reports;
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
        if abort { Effect::Abort } else { Effect::Kept }
    }

    /// Whether `quoted_seq` is a sequence number this end sent and has not
    /// seen acknowledged: SND.UNA up to SND.MAX (RFC 5927 section 4.1;
    /// Linux `tcp_v4_err`).
    #[must_use]
    pub const fn sent_unacknowledged(&self, quoted_seq: u32) -> bool {
        let position = lift_seq(self.incarnation.send.una, quoted_seq);
        (position >= self.incarnation.send.una) & (position < self.incarnation.send.max)
    }

    /// A hard error aborting SYN-SENT or SYN-RECEIVED (RFC 1122 4.2.3.9):
    /// a passive SYN-RECEIVED row goes back to LISTEN (RFC 9293 section
    /// 3.10.7.4) unless the user has called CLOSE (section 3.10.4); any
    /// other row is CLOSED. Answers whether the row is back in LISTEN.
    pub(crate) const fn hard_icmp_close(&mut self) -> bool {
        let passive = matches!(self.incarnation.opened, Opened::Passive) & !self.closed_by_user();
        if passive {
            self.passive_back_to_listen();
        } else {
            self.close_row();
            self.send_buffer.clear();
            self.recv_buffer.clear();
            self.early.clear();
        }
        self.refresh_cold_mask();
        passive
    }

    /// The path's MTU reported as `mtu`: `Eff.snd.MSS = min(SendMSS + 20,
    /// MMS_S) - TCPhdrsize - IPoptionsize` (RFC 9293 section 3.7.1), with
    /// `MMS_S` the reported MTU less the IP header, lowered only. For IPv4
    /// `mtu == 0` (old router without RFC 1191 Next-Hop MTU), selects the
    /// greatest RFC 1191 section 7 plateau strictly less than the quoted
    /// datagram's Total Length (reduced by `4 * IHL` when not below the
    /// current PMTU estimate per RFC 1191 section 5) and ignores notices
    /// that do not lower the current PMTU (RFC 1191 section 6.4). The IPv4
    /// ICMP estimate stays at or above the configured IPv4 floor. For IPv6,
    /// Packet Too Big reporting less than `MTU_MIN_V6` is discarded (RFC
    /// 8201 section 4). Also lowers `congestion.mss` to match the reduced
    /// SMSS (RFC 5681 section 2).
    pub(crate) fn path_mtu(
        &mut self,
        mtu: u32,
        quoted_total_len: u16,
        quoted_ihl_bytes: u16,
        from_icmp: bool,
    ) {
        let v6 = matches!(self.incarnation.ends.network, Network::V6 { .. });
        let (ip, floor) = if v6 {
            (ipv6::HEADER as u64, MTU_MIN_V6)
        } else {
            (ipv4::HEADER_MIN as u64, MTU_MIN_V4)
        };
        let options = match self.incarnation.agreed.stamps {
            Stamps::On => TIMESTAMPS_LEN,
            Stamps::Off => 0,
        };
        let reported = if !v6 && mtu == 0 {
            if quoted_total_len == 0 {
                return;
            }
            let cur_raw = crate::seq::min64(
                self.incarnation.send_cold.path_mss,
                self.incarnation.agreed.send_mss.saturating_add(options),
            );
            let cur_pmtu = cur_raw.saturating_add(ip + FIXED_LEN as u64);
            let total = u64::from(quoted_total_len);
            let corrected = if total >= cur_pmtu {
                total.saturating_sub(u64::from(quoted_ihl_bytes))
            } else {
                total
            };
            plateau_below(corrected)
        } else {
            mtu
        };
        if reported < floor {
            return;
        }
        let room = if from_icmp && !v6 {
            crate::seq::max64(
                u64::from(reported),
                u64::from(self.flight.ipv4_path_mtu_floor),
            )
        } else {
            u64::from(reported)
        };
        let header_len = ip + FIXED_LEN as u64;
        if room <= header_len + options {
            return;
        }
        let raw_mss = room - header_len;
        if raw_mss < self.incarnation.send_cold.path_mss {
            self.incarnation.send_cold.path_mss = raw_mss;
        }
        let mss = raw_mss - options;
        if mss < self.incarnation.agreed.send_mss {
            self.incarnation.agreed.send_mss = mss;
            self.owes = true;
        }
        let old_mss = self.incarnation.congestion.mss;
        if mss < old_mss {
            // No data goes out before our SYN is acknowledged: in SYN-RECEIVED
            // and in the states a CLOSE there leaves (SND.UNA = ISS) the
            // initial window follows the new SMSS (RFC 5681 section 3.1).
            if matches!(self.incarnation.state, State::SynReceived)
                | (self.incarnation.send.una == self.incarnation.send.iss)
            {
                self.incarnation.congestion = self.incarnation.congestion.lowered_before_data(mss);
            } else {
                self.incarnation.congestion.mss = mss;
            }
            if self.incarnation.send.una == self.incarnation.send.iss.saturating_add(1) {
                // Preserve the initial window's size in segments after a path reduction.
                self.incarnation.congestion.cwnd =
                    ((u128::from(self.incarnation.congestion.cwnd) * u128::from(mss))
                        / u128::from(old_mss)) as u64;
            }
        }
    }
}

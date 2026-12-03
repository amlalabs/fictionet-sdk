//! SYN cookies (RFC 4987 section 3.6), as Linux makes them
//! (`net/ipv4/syncookies.c`): when a listener's queue is full, the SYN,ACK's
//! sequence number carries what the connection needs, and the ACK that
//! completes the handshake gives it back.
//!
//! The cookie is `H(ends, 0) + ISN' + (count << 28) + ((H(ends, count) +
//! data) mod 2^28)`, with `ISN'` the client's initial sequence number,
//! `count` the minute counter mod 16 and `H` SipHash-2-4 under the host's
//! cookie key. Linux keeps 8 counter bits and 24 hash bits; a cookie is
//! good for two minutes, so 4 counter bits do. `data` is 6 bits, the MSS's
//! place in a table and the receive window shift this end offered, with
//! 22 bits of `H(ends, count, data)` above them, so a number off a cookie
//! by a little (an ACK past it, or a segment past the client's first) does
//! not decode to other good data (Linux's 2-bit MSS index does this for
//! small offsets); a forged ACK has 60 in 2^28 chance.

use fictionet_core::Address;
use fictionet_core::layer::Rows;
use fictionet_core::siphash::{fold_key, siphash24};
use fictionet_proto_tcp::segment::{self, Network, Permitted};

use crate::arrive::{ACK, CWR, ECE, FIN, RST, SYN, Seg, has};
use crate::conn::{Ecn, Opened, State};
use crate::memory::Memory;
use crate::seq::wire;
use crate::{
    Arrived, Cookies, Ends, FAR, Owed, SynOptions, Tcp, addresses_of, bound_to_peer, ends_of,
    ts_offset,
};

/// The bits of the cookie below the counter.
const HASH_BITS: u32 = 28;
/// Their mask.
const HASH_MASK: u32 = (1 << HASH_BITS) - 1;
/// The bits of `data` (the MSS place and the window shift).
const DATA_BITS: u32 = 6;
/// Their mask.
const DATA_MASK: u32 = (1 << DATA_BITS) - 1;
/// The mask of the check above `data`: a hash of `data`, so a number a
/// little off a cookie (an ACK past it, or a sequence number past the
/// client's ISN) does not decode to other good data.
const CHECK_MASK: u32 = (1 << (HASH_BITS - DATA_BITS)) - 1;
/// A cookie is good for the minute it was made and the next (Linux
/// `MAX_SYNCOOKIE_AGE`).
const MAX_AGE: u32 = 2;
/// The milliseconds of one count.
const COUNT_MS: u64 = 60_000;

/// The MSS values an IPv4 cookie carries (Linux `msstab`).
pub const MSS_V4: [u16; 4] = [536, 1300, 1440, 1460];
/// The MSS values an IPv6 cookie carries (Linux `msstab`, IPv6).
pub const MSS_V6: [u16; 4] = [1220, 1420, 1440, 8940];

/// The option bits a cookie's `TSval` carries in its low 6 bits (Linux
/// `TSBITS`): the peer's window scale (15 for none), SACK-permitted and ECN.
const TS_BITS: u32 = 6;
/// No window scale option.
const TS_NO_SCALE: u32 = 0xf;
/// SACK was permitted.
const TS_SACK: u32 = 1 << 4;
/// ECN was asked for.
const TS_ECN: u32 = 1 << 5;

/// What a cookie gives back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cookie {
    /// The peer's MSS, from the table.
    pub mss: u16,
    /// The receive window shift this end offered.
    pub shift: u8,
}

/// What a cookie's echoed `TSval` gives back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TsOptions {
    /// The peer's window scale shift, if it sent one.
    pub window_scale: Option<u8>,
    /// SACK-permitted.
    pub sack: bool,
    /// ECN asked for.
    pub ecn: bool,
}

/// The table of MSS values for `network`.
const fn table(network: &Network) -> &'static [u16; 4] {
    match network {
        Network::V4 { .. } => &MSS_V4,
        Network::V6 { .. } => &MSS_V6,
    }
}

/// The place in the table of the largest MSS not above `mss`, or 0.
#[must_use]
pub const fn mss_place(network: &Network, mss: u16) -> u32 {
    let values = table(network);
    let mut at = values.len() - 1;
    while at > 0 {
        if mss >= values[at] {
            return at as u32;
        }
        at -= 1;
    }
    0
}

/// The minute counter at `now`.
const fn count_at(now: u64) -> u32 {
    (now / COUNT_MS) as u32
}

/// `H(ends, count, c)`: SipHash-2-4 under `key` over the addresses, the
/// ports, the count and `c`.
fn hash(key: &[u8; 32], ends: &Ends, count: u32, c: u8) -> u32 {
    let (local, remote) = addresses_of(&ends.network);
    let mut message = [0u8; 41];
    let mut at = 0;
    for address in [local, remote] {
        match address {
            Address::V4(octets) => {
                message[at..at + 4].copy_from_slice(&octets);
                at += 4;
            }
            Address::V6(octets) => {
                message[at..at + 16].copy_from_slice(&octets);
                at += 16;
            }
        }
    }
    message[at..at + 2].copy_from_slice(&ends.local_port.to_be_bytes());
    message[at + 2..at + 4].copy_from_slice(&ends.remote_port.to_be_bytes());
    message[at + 4..at + 8].copy_from_slice(&count.to_le_bytes());
    message[at + 8] = c;
    let (k0, k1) = fold_key(key);
    siphash24(k0, k1, &message[..at + 9]) as u32
}

/// The cookie for the connection with `ends` (this end local) whose SYN
/// carried `isn` and an MSS of `mss`, this end offering `shift`, at `now`.
#[must_use]
pub fn make(key: &[u8; 32], ends: &Ends, isn: u32, mss: u16, shift: u8, now: u64) -> u32 {
    let count = count_at(now);
    let data = mss_place(&ends.network, mss) | (u32::from(shift) << 2);
    let checked = data | ((hash(key, ends, count, 0x80 | data as u8) & CHECK_MASK) << DATA_BITS);
    hash(key, ends, 0, 0)
        .wrapping_add(isn)
        .wrapping_add(count << HASH_BITS)
        .wrapping_add(hash(key, ends, count, 1).wrapping_add(checked) & HASH_MASK)
}

/// What the cookie `cookie` (the ACK's acknowledgment number less one)
/// gives back for `ends` and the client's `isn` (its sequence number less
/// one) at `now`; `None` when it is not one this end made in the last two
/// minutes.
#[must_use]
pub fn check(key: &[u8; 32], ends: &Ends, isn: u32, number: u32, now: u64) -> Option<Cookie> {
    let count = count_at(now);
    let rest = number.wrapping_sub(hash(key, ends, 0, 0).wrapping_add(isn));
    let age = count.wrapping_sub(rest >> HASH_BITS) & 0xf;
    if age >= MAX_AGE {
        return None;
    }
    let made = count.wrapping_sub(age);
    let checked = rest.wrapping_sub(hash(key, ends, made, 1)) & HASH_MASK;
    let data = checked & DATA_MASK;
    let shift = data >> 2;
    if shift > 14 {
        return None;
    }
    if (checked >> DATA_BITS) != (hash(key, ends, made, 0x80 | data as u8) & CHECK_MASK) {
        return None;
    }
    Some(Cookie {
        mss: table(&ends.network)[(data & 3) as usize],
        shift: shift as u8,
    })
}

/// A cookie SYN,ACK's `TSval` at clock value `tsval`: its low 6 bits the
/// options, no later than `tsval` (Linux `cookie_init_timestamp`).
#[must_use]
pub const fn ts_value(tsval: u32, options: TsOptions) -> u32 {
    let mut bits = match options.window_scale {
        Some(shift) => shift as u32 & TS_NO_SCALE,
        None => TS_NO_SCALE,
    };
    if options.sack {
        bits |= TS_SACK;
    }
    if options.ecn {
        bits |= TS_ECN;
    }
    let value = ((tsval >> TS_BITS) << TS_BITS) | bits;
    if value > tsval {
        value.wrapping_sub(1 << TS_BITS)
    } else {
        value
    }
}

/// The options a cookie ACK's `TSecr` gives back (Linux
/// `cookie_timestamp_decode`).
#[must_use]
pub const fn ts_options(echo: u32) -> TsOptions {
    let scale = echo & TS_NO_SCALE;
    TsOptions {
        window_scale: if scale == TS_NO_SCALE {
            None
        } else {
            Some(scale as u8)
        },
        sack: (echo & TS_SACK) != 0,
        ecn: (echo & TS_ECN) != 0,
    }
}

/// How long after the last cookie a cookie ACK is checked (Linux
/// `TCP_SYNCOOKIE_VALIDITY`, two minutes).
const RECENT_MS: u64 = 2 * COUNT_MS;

/// Where a cookie ACK with no row in LISTEN goes.
pub enum Room {
    /// To this row, back in LISTEN for it.
    Row(usize),
    /// Nowhere yet: the listener has no row free.
    Wait,
}

impl<M: Memory> Tcp<M> {
    /// Gives the host its SYN cookie key, from its own entropy source:
    /// from then on a SYN its listener has no room for gets a cookie.
    pub const fn set_cookie_key(&mut self, key: fictionet_core::CookieKey) {
        self.cookies = Cookies::On {
            key: key.into_key(),
            sent_at: FAR,
        };
    }

    /// A row of the listener on `destination_port` over `network` whose
    /// handshake is in progress: a passive SYN-RECEIVED row, not restored
    /// from TIME-WAIT, its user still holding it. The oldest, by the time
    /// its SYN,ACK first went, or `None`.
    pub(crate) fn half_open(&self, network: &Network, destination_port: u16) -> Option<usize> {
        let count = self.rows.count();
        let mut found = None;
        let mut since = FAR;
        let mut at = 0;
        while at < count {
            if let Some(row) = self.rows.row(at)
                && matches!(row.incarnation.state, State::SynReceived)
                && matches!(row.incarnation.opened, Opened::Passive)
                && !row.reopen.from_tw
                && !row.closed_by_user()
                && (row.incarnation.ends.local_port == destination_port)
                && bound_to_peer(row.bound, network)
                && (row.incarnation.retrans.una_since < since)
            {
                since = row.incarnation.retrans.una_since;
                found = Some(at);
            }
            at += 1;
        }
        found
    }

    /// A SYN `seg` with no row in LISTEN for it, from `source_port` to
    /// `destination_port` over `network`, when its listener is kept with
    /// every row of it in a handshake or a connection (the queue is full):
    /// with a cookie key a SYN cookie's SYN,ACK is owed (RFC 4987 section
    /// 3.6; Linux `tcp_syncookies` 1), else the SYN is dropped, as Linux
    /// drops it. `None` when it is no such SYN. The caller has checked the
    /// owed queue has room.
    #[cold]
    #[inline(never)]
    pub(crate) fn overflow(
        &mut self,
        network: &Network,
        seg: &Seg,
        options: &segment::Summary,
        source_port: u16,
        destination_port: u16,
        now: u64,
    ) -> Option<Arrived> {
        if (seg.flags & (SYN | ACK | RST | FIN)) != SYN {
            return None;
        }
        let listener = self.listener_of_peer(network, destination_port)?;
        if self.owe_cookie(
            listener,
            network,
            seg,
            options,
            source_port,
            destination_port,
            now,
        ) {
            Some(Arrived::Closed)
        } else {
            Some(Arrived::Dropped)
        }
    }

    /// Owes the SYN cookie's SYN,ACK for `seg`, offering what the row
    /// `listener` of its listener offers; `false` without a cookie key.
    #[allow(clippy::too_many_arguments)]
    fn owe_cookie(
        &mut self,
        listener: usize,
        network: &Network,
        seg: &Seg,
        options: &segment::Summary,
        source_port: u16,
        destination_port: u16,
        now: u64,
    ) -> bool {
        let Cookies::On { key, .. } = self.cookies else {
            return false;
        };
        let Some(row) = self.rows.row(listener) else {
            return false;
        };
        let ends = ends_of(network, source_port, destination_port);
        let mtu = self.link_mtu_for(network);
        let owed = cookie_syn_ack(row, &key, ends, seg, options, now, mtu);
        let places = self.owed.as_mut();
        let size = places.len();
        if self.owed_len >= size {
            return false;
        }
        let mut place = self.owed_start + self.owed_len;
        if place >= size {
            place -= size;
        }
        places[place] = owed;
        self.owed_len += 1;
        self.cookies = Cookies::On { key, sent_at: now };
        true
    }

    /// The cookie an ACK `seg` with no connection carries, checked: from
    /// `source_port` to `destination_port` over `network`, at `now`.
    /// `None` without cookies, with none sent in the last two minutes, or
    /// when it is not one this host made.
    fn cookie_of(
        &self,
        network: &Network,
        seg: &Seg,
        source_port: u16,
        destination_port: u16,
        now: u64,
    ) -> Option<Cookie> {
        if (seg.flags & (SYN | ACK | RST)) != ACK {
            return None;
        }
        let Cookies::On { key, sent_at } = self.cookies else {
            return None;
        };
        if (sent_at == FAR) | (now.saturating_sub(sent_at) > RECENT_MS) {
            return None;
        }
        let ends = ends_of(network, source_port, destination_port);
        check(
            &key,
            &ends,
            seg.seq.wrapping_sub(1),
            seg.ack.wrapping_sub(1),
            now,
        )
    }

    /// An ACK `seg` that completes a cookie handshake for a listener with
    /// no row in LISTEN: the oldest half-open row goes back to LISTEN to
    /// take it, since this peer has completed its handshake and that one
    /// has not (Linux keeps such a connection in its accept queue). With
    /// none, while the listener is kept, the ACK waits: it is dropped, as
    /// Linux drops it with its accept queue full, and the peer's next
    /// segment, which carries the same cookie, opens in the next row the
    /// user sets listening. `None` when it carries no good cookie or the
    /// port no longer listens.
    #[cold]
    #[inline(never)]
    pub(crate) fn cookie_room(
        &mut self,
        network: &Network,
        seg: &Seg,
        source_port: u16,
        destination_port: u16,
        now: u64,
    ) -> Option<Room> {
        if self
            .cookie_of(network, seg, source_port, destination_port, now)
            .is_none()
        {
            return None;
        }
        let Some(at) = self.half_open(network, destination_port) else {
            if self.listener_of_peer(network, destination_port).is_none() {
                return None;
            }
            return Some(Room::Wait);
        };
        let Some(row) = self.rows.row_mut(at) else {
            return None;
        };
        row.passive_back_to_listen();
        if matches!(row.incarnation.state, State::Listen) {
            self.reports_owed |= row.reports.pending;
            Some(Room::Row(at))
        } else {
            None
        }
    }

    /// An ACK `seg` to the row `at` in LISTEN: when it carries a good
    /// cookie the row becomes the connection the cookie names, in
    /// SYN-RECEIVED with its SYN,ACK sent, so the ACK then completes it
    /// (Linux `cookie_v4_check`). `true` when it did.
    #[cold]
    #[inline(never)]
    pub(crate) fn cookie_open(
        &mut self,
        at: usize,
        network: &Network,
        seg: &Seg,
        source_port: u16,
        destination_port: u16,
        now: u64,
    ) -> bool {
        let Some(found) = self.cookie_of(network, seg, source_port, destination_port, now) else {
            return false;
        };
        let Cookies::On { key, .. } = self.cookies else {
            return false;
        };
        let mtu = self.link_mtu_for(network);
        let Some(row) = self.rows.row_mut(at) else {
            return false;
        };
        if !matches!(row.incarnation.state, State::Listen) {
            return false;
        }
        let ends = ends_of(network, source_port, destination_port);
        // The cookie's SYN,ACK carried Timestamps exactly when the ACK
        // does (its TSecr echoes them), whatever this row offers: the
        // listener that sent it offered them. As Linux (`cookie_v4_check`:
        // `tstamp_ok = saw_tstamp`), the connection uses them.
        if seg.stamps.is_some() {
            row.settings.offer_timestamps = true;
        }
        let options = match seg.stamps {
            Some((_, echo)) => ts_options(echo),
            _ => TsOptions {
                window_scale: None,
                sack: false,
                ecn: false,
            },
        };
        let syn = Seg {
            seq: seg.seq.wrapping_sub(1),
            ack: 0,
            flags: SYN | if options.ecn { ECE | CWR } else { 0 },
            window: seg.window,
            urgent: 0,
            at: 0,
            text: 0,
            stamps: match seg.stamps {
                Some((value, _)) => Some((value, 0)),
                None => None,
            },
        };
        let sack = if options.sack {
            Permitted::Yes
        } else {
            Permitted::No
        };
        row.accept_syn_with_mtu(
            Some(found.mss),
            options.window_scale,
            sack,
            syn,
            ends,
            now,
            mtu,
        );
        if options.window_scale.is_some() {
            row.incarnation.agreed.receive_shift = found.shift;
        }
        row.incarnation.send_cold.ts_offset = ts_offset(&key, &ends);
        row.seat_iss(seg.ack.wrapping_sub(1));
        let sent = row.incarnation.send.iss + 1;
        row.incarnation.send.next = sent;
        row.incarnation.send.max = sent;
        self.file(at);
        true
    }
}

/// The SYN cookie's SYN,ACK for the SYN `seg` with `options` to the
/// listener whose row `row` is, for `ends`, at `now`.
#[allow(clippy::too_many_arguments)]
fn cookie_syn_ack<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[crate::Run]> + AsMut<[crate::Run]>>(
    row: &crate::Conn<B, E>,
    key: &[u8; 32],
    ends: Ends,
    seg: &Seg,
    options: &segment::Summary,
    now: u64,
    mtu: u32,
) -> Owed {
    let stamps = match seg.stamps {
        Some((value, _)) if row.settings.offer_timestamps => Some(value),
        _ => None,
    };
    let capacity = row.recv_buffer.capacity();
    let ours = crate::conn::device_mss(&ends.network, mtu);
    let offer_shift = crate::output::shift_for(capacity);
    let ecn_enabled = matches!(row.incarnation.ecn.enabled, Ecn::On);
    // Without Timestamps a cookie keeps no options but the MSS (Linux
    // clears them, as no echo can carry them back).
    let (shift, sack, ecn, ts) = match stamps {
        Some(peer) => {
            let sack = matches!(options.sack_permitted, Permitted::Yes);
            let ecn = ecn_enabled & has(seg.flags, ECE) & has(seg.flags, CWR);
            let tsval = wire(now).wrapping_add(ts_offset(key, &ends));
            let bits = TsOptions {
                window_scale: options.window_scale,
                sack,
                ecn,
            };
            (
                options.window_scale.map(|_| offer_shift),
                sack,
                ecn,
                Some((ts_value(tsval, bits), peer)),
            )
        }
        None => (None, false, false, None),
    };
    let peer_mss = match options.mss {
        Some(m) => m,
        None => 536,
    };
    let number = make(
        key,
        &ends,
        seg.seq,
        peer_mss,
        match shift {
            Some(s) => s,
            None => 0,
        },
        now,
    );
    let (ts_present, ts_val, ts_ecr) = match ts {
        Some((v, e)) => (true, v, e),
        None => (false, 0, 0),
    };
    Owed {
        ends,
        seq: number,
        ack: seg.seq.wrapping_add(1),
        flags: SYN | ACK | if ecn { ECE } else { 0 },
        tos: 0,
        hop_limit: None,
        ts_present,
        ts_val,
        ts_ecr,
        syn: SynOptions {
            mss: if ours > 0xffff { 0xffff } else { ours as u16 },
            shift,
            sack: if sack { Permitted::Yes } else { Permitted::No },
            window: if capacity > 0xffff {
                0xffff
            } else {
                capacity as u16
            },
        },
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
    fn a_cookie_checks_for_two_minutes_and_gives_back_its_data() {
        let key = [7; 32];
        let c = make(&key, &ENDS, 1234, 1460, 7, 59_000);
        let want = Some(Cookie {
            mss: 1460,
            shift: 7,
        });
        assert_eq!(check(&key, &ENDS, 1234, c, 59_000), want);
        assert_eq!(check(&key, &ENDS, 1234, c, 119_999), want);
        assert_eq!(check(&key, &ENDS, 1234, c, 120_000), None);
        // A cookie a little off still names a table entry, as in Linux;
        // one with other hash bits does not.
        assert_eq!(check(&key, &ENDS, 0x04d2 ^ 0x00ab_0000, c, 59_000), None);
        assert_eq!(check(&[8; 32], &ENDS, 1234, c, 59_000), None);
        let mut other = ENDS;
        other.remote_port = 40001;
        assert_eq!(check(&key, &other, 1234, c, 59_000), None);
        assert_eq!(check(&key, &ENDS, 1234, c ^ 0x00ab_cd00, 59_000), None);
        // Sixteen minutes on, the counter wraps but the hash does not.
        assert_eq!(check(&key, &ENDS, 1234, c, 59_000 + 16 * 60_000), None);
    }

    #[test]
    fn the_mss_is_the_largest_table_value_not_above_the_peers() {
        let key = [1; 32];
        for (mss, want) in [(1460, 1460), (1459, 1440), (1300, 1300), (100, 536)] {
            let c = make(&key, &ENDS, 9, mss, 0, 0);
            assert_eq!(check(&key, &ENDS, 9, c, 0).map(|c| c.mss), Some(want));
        }
    }

    #[test]
    fn timestamp_bits_carry_the_options() {
        let options = TsOptions {
            window_scale: Some(9),
            sack: true,
            ecn: false,
        };
        let v = ts_value(1_000_000, options);
        assert!(v <= 1_000_000 && 1_000_000 - v < 64);
        assert_eq!(ts_options(v), options);
        let none = TsOptions {
            window_scale: None,
            sack: false,
            ecn: true,
        };
        assert_eq!(ts_options(ts_value(77, none)), none);
    }
}

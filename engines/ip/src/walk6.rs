//! The IPv6 header walk (RFC 8200 4, 4.2-4.5 and 4.7; RFC 2675 2-3):
//! `IpSpec.walk`, `IpSpec.options`, the Jumbo Payload length
//! (`FictionetSpec.Ip.v6JumboField`, `IpSpec.payloadLength6`), the error
//! limit (`IpSpec.errorLimit6`) and the first-fragment header check
//! (`IpSpec.firstHeaderEnd`). Everything here reads the packet and the
//! configuration only.

use crate::config::{Config, Set256};
use crate::wire::{be16, be32, byte_at};

/// Where a header sits in the walk: straight after the IPv6 header, or
/// later. Hop-by-Hop is allowed only first (RFC 8200 4.1, 4.3).
#[derive(Clone, Copy)]
pub(crate) enum Order {
    First,
    Later,
}

/// What option processing decided (`IpSpec.OptionWalk`).
#[derive(Clone, Copy)]
pub(crate) enum OptionWalk {
    Ok,
    Discard,
    /// Parameter Problem code 2 at `pointer`; `exempt` for action 10, sent
    /// even to a multicast destination.
    Problem {
        pointer: usize,
        exempt: bool,
    },
    Malformed {
        pointer: usize,
    },
}

/// Where the header walk ended (`IpSpec.Walk`).
#[derive(Clone, Copy)]
pub(crate) enum Walk {
    /// An upper-layer header with this protocol starts at `position`.
    Upper {
        protocol: u8,
        position: usize,
    },
    /// Next Header 59: nothing follows.
    NoNext,
    /// A Fragment header at `position`, named by the Next Header octet at
    /// `field`.
    Fragment {
        position: usize,
        field: usize,
    },
    /// Discard and send Parameter Problem with this code and pointer.
    Problem {
        code: u8,
        pointer: usize,
        exempt: bool,
    },
    Discard,
    Truncated,
}

/// One option: go on at `next`, or the walk's result.
#[derive(Clone, Copy)]
enum OptionStep {
    Next(usize),
    Done(OptionWalk),
}

/// One header: go on with the next one, or the walk's result.
#[derive(Clone, Copy)]
enum WalkStep {
    Next {
        nh: u8,
        position: usize,
        field: usize,
    },
    Done(Walk),
}

/// Octet `k` after `at` (`byteAt p (at + k)`: zero past the end), read
/// without forming `at + k`, which could pass `usize::MAX` on a 32-bit
/// target when `at` is near the end of the address space.
fn byte_after(p: &[u8], at: usize, k: usize) -> u8 {
    if at < p.len() {
        if k < p.len() - at {
            return p[at + k];
        }
    }
    0
}

/// Octets `at .. at + 4` most significant first, those from `end` on read
/// as zero.
fn be32_before(p: &[u8], at: usize, end: usize) -> u32 {
    let mut value = 0u32;
    let mut k = 0;
    while k < 4 {
        let octet = if at + k < end { byte_at(p, at + k) } else { 0 };
        value = (value << 8) | octet as u32;
        k += 1;
    }
    value
}

/// The Jumbo Payload length of `p` (`FictionetSpec.Ip.v6JumboField`): the
/// first Jumbo option of a Hop-by-Hop header that follows the IPv6 header
/// and lies whole in the packet, read within that header's options.
pub(crate) fn jumbo_field6(p: &[u8]) -> Option<u32> {
    if byte_at(p, 6) != 0 {
        return None;
    }
    let end = 48 + 8 * byte_at(p, 41) as usize;
    if p.len() < end {
        return None;
    }
    find_jumbo(p, end)
}

/// `FictionetSpec.Ip.findJumboPayload` over the options from octet 42 to
/// `end`, which `p` holds.
fn find_jumbo(p: &[u8], end: usize) -> Option<u32> {
    let mut at = 42;
    while at < end {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if at + 1 >= end {
                return None;
            }
            let length = p[at + 1] as usize;
            if length > end - (at + 2) {
                return None;
            }
            if kind == 194 {
                return Some(be32_before(p, at + 2, end));
            }
            at += 2 + length;
        }
    }
    None
}

/// RFC 8200 3 and RFC 2675 3: the octets after the IPv6 header, from the
/// Payload Length, or from the Jumbo option when that field is zero
/// (`IpSpec.payloadLength6`; zero when there is no Jumbo option).
pub(crate) fn payload_length6(p: &[u8]) -> usize {
    let base = be16(p, 4);
    if base != 0 {
        return base as usize;
    }
    match jumbo_field6(p) {
        Some(length) => length as usize,
        None => 0,
    }
}

/// Whether the Payload Length is zero and no valid Jumbo option stands for
/// it: there is none, or its length is at most 65535, which RFC 2675 3 makes
/// an error (`IpSpec.validJumbo6` is none).
fn jumbo_unbounded(p: &[u8]) -> bool {
    if be16(p, 4) != 0 {
        return false;
    }
    match jumbo_field6(p) {
        Some(length) => length <= 65535,
        None => true,
    }
}

/// The octets an error about `p` may quote and inspect (`IpSpec.errorLimit6`):
/// with a zero Payload Length, a Hop-by-Hop header and no valid Jumbo option
/// the packet declares no bound, so all that arrived (RFC 2675 3).
pub(crate) fn error_limit6(p: &[u8], limit: usize) -> usize {
    if byte_at(p, 6) != 0 {
        return limit;
    }
    if jumbo_unbounded(p) { p.len() } else { limit }
}

/// RFC 2675 2-3: the Jumbo option, only in Hop-by-Hop, four octets long,
/// with a zero Payload Length and a length above 65535.
fn jumbo_option(p: &[u8], at: usize, next: usize, hop_by_hop: bool, multicast: bool) -> OptionStep {
    if !hop_by_hop {
        if multicast {
            return OptionStep::Done(OptionWalk::Discard);
        }
        return OptionStep::Done(OptionWalk::Problem {
            pointer: at,
            exempt: false,
        });
    }
    if byte_at(p, at + 1) != 4 {
        return OptionStep::Done(OptionWalk::Malformed { pointer: at + 1 });
    }
    if be16(p, 4) != 0 {
        return OptionStep::Done(OptionWalk::Malformed { pointer: at });
    }
    if be32(p, at + 2) <= 65535 {
        return OptionStep::Done(OptionWalk::Malformed { pointer: at + 2 });
    }
    OptionStep::Next(next)
}

/// RFC 8200 4.2: an unrecognized option acts on its two high-order bits.
fn unrecognized(kind: u8, at: usize, next: usize, multicast: bool) -> OptionStep {
    let action = kind >> 6;
    if action == 0 {
        return OptionStep::Next(next);
    }
    if action == 1 {
        return OptionStep::Done(OptionWalk::Discard);
    }
    if action == 2 {
        return OptionStep::Done(OptionWalk::Problem {
            pointer: at,
            exempt: true,
        });
    }
    if multicast {
        return OptionStep::Done(OptionWalk::Discard);
    }
    OptionStep::Done(OptionWalk::Problem {
        pointer: at,
        exempt: false,
    })
}

/// The option at `at`, in an options area ending at `finish`.
fn option_step(
    p: &[u8],
    at: usize,
    finish: usize,
    hop_by_hop: bool,
    multicast: bool,
    known: &Set256,
) -> OptionStep {
    let kind = byte_at(p, at);
    if kind == 0 {
        return OptionStep::Next(at + 1);
    }
    // `at < finish`, so `at + 1` and, once the option fits, `next` stay
    // within `finish`: the comparison is by subtraction.
    let length = byte_at(p, at + 1);
    if finish - at < 2 + length as usize {
        return OptionStep::Done(OptionWalk::Discard);
    }
    let next = at + 2 + length as usize;
    // RFC 2711 2: Router Alert carries two octets.
    if (kind == 5) & hop_by_hop {
        if length != 2 {
            return OptionStep::Done(OptionWalk::Malformed { pointer: at + 1 });
        }
        return OptionStep::Next(next);
    }
    if kind == 194 {
        return jumbo_option(p, at, next, hop_by_hop, multicast);
    }
    if kind == 1 {
        return OptionStep::Next(next);
    }
    if known.has(kind) {
        return OptionStep::Next(next);
    }
    unrecognized(kind, at, next, multicast)
}

/// RFC 8200 4.2: the options from `start` to `finish`, in order, with
/// `fuel` steps (`IpSpec.options`).
pub(crate) fn options6(
    p: &[u8],
    multicast: bool,
    hop_by_hop: bool,
    known: &Set256,
    fuel: usize,
    start: usize,
    finish: usize,
) -> OptionWalk {
    let mut left = fuel;
    let mut at = start;
    while left > 0 {
        if finish <= at {
            return OptionWalk::Ok;
        }
        left -= 1;
        match option_step(p, at, finish, hop_by_hop, multicast, known) {
            OptionStep::Next(next) => at = next,
            OptionStep::Done(result) => return result,
        }
    }
    if finish <= at {
        OptionWalk::Ok
    } else {
        OptionWalk::Discard
    }
}

/// Whether the walk's first header is a Hop-by-Hop header whose zero
/// Payload Length has no valid Jumbo option (`missingJumbo`). That header is
/// read from all that arrived, so an invalid Jumbo length reaches the option
/// check (RFC 2675 3).
fn missing_jumbo(p: &[u8], nh: u8, order: Order) -> bool {
    match order {
        Order::First => {}
        Order::Later => return false,
    }
    if nh != 0 {
        return false;
    }
    jumbo_unbounded(p)
}

/// RFC 8200 4.5 and RFC 2675 3: a Fragment header at `position`.
fn fragment_step(p: &[u8], limit: usize, position: usize, field: usize) -> WalkStep {
    if payload_length6(p) > 65535 {
        return WalkStep::Done(Walk::Problem {
            code: 0,
            pointer: position,
            exempt: false,
        });
    }
    if (position > limit) || (limit - position < 8) {
        return WalkStep::Done(Walk::Truncated);
    }
    if (be16(p, position + 2) / 8 == 0) & (byte_at(p, position) == 0) {
        return WalkStep::Done(Walk::Problem {
            code: 1,
            pointer: position,
            exempt: false,
        });
    }
    WalkStep::Done(Walk::Fragment { position, field })
}

/// What an options area decided, for the walk.
fn after_options(result: OptionWalk, missing: bool, next: WalkStep) -> WalkStep {
    match result {
        OptionWalk::Ok => {
            if missing {
                return WalkStep::Done(Walk::Problem {
                    code: 0,
                    pointer: 4,
                    exempt: false,
                });
            }
            next
        }
        OptionWalk::Discard => WalkStep::Done(Walk::Discard),
        OptionWalk::Problem { pointer, exempt } => WalkStep::Done(Walk::Problem {
            code: 2,
            pointer,
            exempt,
        }),
        OptionWalk::Malformed { pointer } => WalkStep::Done(Walk::Problem {
            code: 0,
            pointer,
            exempt: false,
        }),
    }
}

impl Config {
    /// Hop-by-Hop (0), Routing (43) or Destination Options (60) at
    /// `position`, `8 + 8 * Hdr Ext Len` octets long.
    #[allow(clippy::too_many_arguments)]
    fn extension_step(
        &self,
        p: &[u8],
        limit: usize,
        multicast: bool,
        nh: u8,
        position: usize,
        order: Order,
    ) -> WalkStep {
        let length = 8 + 8 * byte_after(p, position, 1) as usize;
        let missing = missing_jumbo(p, nh, order);
        let bound = if missing { p.len() } else { limit };
        // By subtraction: past this check `position + length` is at most
        // `bound`, so every later sum stays below it.
        if (position > bound) || (bound - position < length) {
            if missing {
                return WalkStep::Done(Walk::Problem {
                    code: 0,
                    pointer: 4,
                    exempt: false,
                });
            }
            return WalkStep::Done(Walk::Truncated);
        }
        let next = WalkStep::Next {
            nh: byte_at(p, position),
            position: position + length,
            field: position,
        };
        // RFC 8200 4.4: no Routing Type is recognized; with Segments Left
        // zero the header is ignored.
        if nh == 43 {
            if byte_at(p, position + 3) == 0 {
                return next;
            }
            return WalkStep::Done(Walk::Problem {
                code: 0,
                pointer: position + 2,
                exempt: false,
            });
        }
        let result = options6(
            p,
            multicast,
            nh == 0,
            &self.known_option6,
            length - 2,
            position + 2,
            position + length,
        );
        after_options(result, missing, next)
    }

    /// One header of the walk.
    #[allow(clippy::too_many_arguments)]
    fn walk_step(
        &self,
        p: &[u8],
        limit: usize,
        multicast: bool,
        nh: u8,
        position: usize,
        field: usize,
        order: Order,
    ) -> WalkStep {
        if nh == 59 {
            return WalkStep::Done(Walk::NoNext);
        }
        if nh == 0 {
            match order {
                Order::First => {}
                Order::Later => {
                    return WalkStep::Done(Walk::Problem {
                        code: 1,
                        pointer: field,
                        exempt: false,
                    });
                }
            }
        }
        if nh == 44 {
            return fragment_step(p, limit, position, field);
        }
        if (nh == 0) | (nh == 60) | (nh == 43) {
            return self.extension_step(p, limit, multicast, nh, position, order);
        }
        if (nh == 50) | (nh == 51) | (nh == 58) | self.upper6.has(nh) {
            return WalkStep::Done(Walk::Upper {
                protocol: nh,
                position,
            });
        }
        // RFC 8200 4: an unrecognized Next Header.
        WalkStep::Done(Walk::Problem {
            code: 1,
            pointer: field,
            exempt: false,
        })
    }

    /// The walk of a packet of `limit` octets from Next Header `nh` at
    /// `position`, named by the octet at `field` (`IpSpec.walkFrom`).
    pub(crate) fn walk6(
        &self,
        p: &[u8],
        limit: usize,
        nh: u8,
        position: usize,
        field: usize,
        order: Order,
    ) -> Walk {
        let multicast = byte_at(p, 24) == 255;
        // `limit + 1` steps (`walkFrom`'s fuel), counted without forming
        // `limit + 1`: a step, then one of `limit` more.
        let mut left = limit;
        let mut header = nh;
        let mut at = position;
        let mut named = field;
        let mut place = order;
        loop {
            match self.walk_step(p, limit, multicast, header, at, named, place) {
                WalkStep::Next {
                    nh: next,
                    position: start,
                    field: from,
                } => {
                    header = next;
                    at = start;
                    named = from;
                    place = Order::Later;
                }
                WalkStep::Done(result) => return result,
            }
            if left == 0 {
                return Walk::Discard;
            }
            left -= 1;
        }
    }
}

/// RFC 8200 4.5, RFC 7112 5: the octets of the upper-layer header with
/// protocol `nh` at `at` that a first fragment must hold
/// (`FictionetSpec.Ip.upperHeaderSize` with the engine's sizes: TCP 20, UDP
/// and ICMPv6 8).
fn upper_header_size(area: &[u8], nh: u8, at: usize) -> usize {
    if nh == 6 {
        let offset = 4 * (byte_after(area, at, 12) >> 4) as usize;
        return if offset > 20 { offset } else { 20 };
    }
    if (nh == 17) | (nh == 50) | (nh == 58) {
        return 8;
    }
    if nh == 4 {
        let ihl = 4 * (byte_at(area, at) & 15) as usize;
        return if ihl > 20 { ihl } else { 20 };
    }
    if nh == 41 {
        return 40;
    }
    1
}

/// The length of the extension header `nh` at `at`, or zero when it is not
/// one the first-fragment walk passes through.
fn passed_header(area: &[u8], nh: u8, at: usize) -> usize {
    if nh == 44 {
        return 8;
    }
    if nh == 51 {
        return 4 * (byte_after(area, at, 1) as usize + 2);
    }
    if (nh == 0) | (nh == 43) | (nh == 60) {
        return 8 * (byte_after(area, at, 1) as usize + 1);
    }
    0
}

/// One header of the first-fragment walk: the end, the next header, or
/// none.
#[derive(Clone, Copy)]
enum HeaderStep {
    Next { nh: u8, position: usize },
    Done(bool),
}

fn header_step(p: &[u8], limit: usize, nh: u8, position: usize) -> HeaderStep {
    if position > limit {
        return HeaderStep::Done(false);
    }
    if nh == 59 {
        return HeaderStep::Done(true);
    }
    let size = passed_header(p, nh, position);
    if size == 0 {
        let area = &p[..limit];
        let upper = upper_header_size(area, nh, position);
        return HeaderStep::Done(upper <= limit - position);
    }
    // `position <= limit` here: the comparisons are by subtraction.
    if (limit - position < 2) | (limit - position < size) {
        return HeaderStep::Done(false);
    }
    if nh == 51 {
        if (size < 12) | (size % 8 != 0) {
            return HeaderStep::Done(false);
        }
    }
    HeaderStep::Next {
        nh: byte_at(p, position),
        position: position + size,
    }
}

/// RFC 8200 4.5: the offset-zero fragment whose Fragment header is at
/// `fragment` holds every header through the upper-layer header
/// (`IpSpec.headersIncluded`). `limit` is at most the packet's length.
pub(crate) fn headers_included(p: &[u8], limit: usize, fragment: usize) -> bool {
    // Past `limit` the walk finds nothing (`firstHeaderEnd`'s first test);
    // checked here so that `fragment + 8` is not formed when it would be.
    if (fragment > limit) || (limit - fragment < 8) {
        return false;
    }
    headers_end(p, limit, byte_at(p, fragment), fragment + 8)
}

/// The walk of `headers_included` from Next Header `first` at `start`
/// (`(IpSpec.firstHeaderEnd cfg p limit (limit + 1) first start).isSome`):
/// every header through the upper-layer header lies within `limit`. A
/// source checks its first fragment with it before sending (RFC 7112 5).
pub(crate) fn headers_end(p: &[u8], limit: usize, first: u8, start: usize) -> bool {
    // `limit + 1` steps, counted without forming `limit + 1`.
    let mut left = limit;
    let mut nh = first;
    let mut at = start;
    loop {
        match header_step(p, limit, nh, at) {
            HeaderStep::Next { nh: next, position } => {
                nh = next;
                at = position;
            }
            HeaderStep::Done(found) => return found,
        }
        if left == 0 {
            return false;
        }
        left -= 1;
    }
}

//! IPv6 Neighbor Discovery for a host on Ethernet (RFC 4861) and the
//! duplicate address detection of its addresses (RFC 4862 section 5.4).
//!
//! The rules that change one Neighbor Cache entry are small functions of
//! the entry and the message, each the RFC's own table: [`ns_learn`]
//! (section 7.2.3), [`na_update`] (section 7.2.5), [`ra_learn`] (section
//! 6.3.4), [`nud_step`] (sections 7.2.2 and 7.3.3, Appendix C), and the
//! advertisement a solicitation is answered with, [`na_reply`] (section
//! 7.2.4). A tentative address is tested by [`dad_on_ns`] and
//! [`dad_done`] (RFC 4862 sections 5.4.3 and 5.4.5). [`Nd`] keeps the
//! state they change: the Neighbor Cache with each entry's timer, the
//! interface's addresses under test, the Default Router List and the host
//! variables of section 6.3.2.
//!
//! No packet waits here for an address to be resolved: the layer above
//! keeps its unit until the link can frame it (core's `want`), so the
//! queue section 7.2.2 asks for ("MUST hold at least one packet") is the
//! upper layer's own, and it holds every packet, not only the latest.

use fictionet_core::{DadSource, NdSource, Stream};
use fictionet_proto_link::ndp;

use crate::When;
use crate::memory::Memory;
use crate::unheld::Unheld;

/// How many neighbours the IPv6 Neighbor Cache holds by default
/// (`Config::neighbours6`).
pub const NEIGHBOURS6: usize = 8;
/// How many IPv6 addresses the interface holds by default
/// (`Config::addresses6`).
pub const ADDRESSES6: usize = 4;
/// How many default routers are kept by default (`Config::routers6`): "A
/// host MUST retain at least two router addresses" (RFC 4861 section
/// 6.3.4).
pub const ROUTERS6: usize = 2;

/// `MAX_RTR_SOLICITATION_DELAY`, 1 second (RFC 4861 section 10).
pub const MAX_RTR_SOLICITATION_DELAY_MS: u64 = 1000;
/// `RTR_SOLICITATION_INTERVAL`, 4 seconds.
pub const RTR_SOLICITATION_INTERVAL_MS: u64 = 4000;
/// `MAX_RTR_SOLICITATIONS`, 3 transmissions.
pub const MAX_RTR_SOLICITATIONS: u8 = 3;
/// `MAX_MULTICAST_SOLICIT`, 3 transmissions.
pub const MAX_MULTICAST_SOLICIT: u8 = 3;
/// `MAX_UNICAST_SOLICIT`, 3 transmissions.
pub const MAX_UNICAST_SOLICIT: u8 = 3;
/// `REACHABLE_TIME`, 30,000 milliseconds.
pub const REACHABLE_TIME_MS: u64 = 30_000;
/// `RETRANS_TIMER`, 1,000 milliseconds.
pub const RETRANS_TIMER_MS: u64 = 1_000;
/// `DELAY_FIRST_PROBE_TIME`, 5 seconds.
pub const DELAY_FIRST_PROBE_TIME_MS: u64 = 5_000;
/// The least IPv6 link MTU (RFC 8200 section 5).
pub const MIN_LINK_MTU: u32 = 1280;
/// Ethernet's largest IPv6 MTU (RFC 2464 section 2).
pub const MAX_ETHERNET_MTU: u32 = 1500;
/// `DupAddrDetectTransmits`' default, 1 (RFC 4862 section 5.1).
pub const DUP_ADDR_DETECT_TRANSMITS: u8 = 1;

/// The all-nodes group (RFC 4291 section 2.7.1).
pub const ALL_NODES: u128 = ndp::ALL_NODES;
/// The all-routers group.
pub const ALL_ROUTERS: u128 = ndp::ALL_ROUTERS;

/// `Nd::router_told` while the parameters found no place among the notices to
/// IP: a multicast address, so never a router's (RFC 4861 section 6.1.2).
pub const PARAMETERS_UNTOLD: u128 = u128::MAX;

/// The solicited-node group of `address`: `FF02::1:FF00:0/104` and the
/// address's low 24 bits (RFC 4291 section 2.7.1).
#[must_use]
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0x00ff_ffff)
}

/// Whether `address` is multicast (RFC 4291 section 2.7).
#[must_use]
pub const fn is_multicast(address: u128) -> bool {
    address >> 120 == 0xff
}

/// The Ethernet address of the IPv6 group `group`: 33-33 and its last four
/// octets (RFC 2464 section 7).
#[must_use]
pub const fn group_link(group: u128) -> [u8; 6] {
    let g = group.to_be_bytes();
    [0x33, 0x33, g[12], g[13], g[14], g[15]]
}

/// Whether two link addresses are the same.
#[must_use]
pub const fn same_link(a: [u8; 6], b: [u8; 6]) -> bool {
    (a[0] == b[0])
        & (a[1] == b[1])
        & (a[2] == b[2])
        & (a[3] == b[3])
        & (a[4] == b[4])
        & (a[5] == b[5])
}

/// The five reachability states of a Neighbor Cache entry (RFC 4861
/// section 7.3.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reach {
    /// Address resolution is being performed.
    Incomplete,
    /// Confirmed within the last `ReachableTime`.
    Reachable,
    /// Not confirmed lately; nothing happens until a packet is sent.
    Stale,
    /// A packet was sent lately; a probe follows unless confirmed.
    Delay,
    /// Probed by unicast solicitations.
    Probe,
}

/// An entry's `IsRouter` flag (RFC 4861 section 5.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IsRouter {
    /// A host.
    No,
    /// A router.
    Yes,
}

/// A Neighbor Cache entry: its state, its link-layer address (none, and
/// not read, while `Incomplete`) and its `IsRouter` flag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The reachability state.
    pub reach: Reach,
    /// The link-layer address, read only when not `Incomplete`.
    pub link: [u8; 6],
    /// The `IsRouter` flag.
    pub router: IsRouter,
}

/// What a step makes the node send: a solicitation, and nothing else
/// (RFC 4861 Appendix C).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Solicit {
    /// Nothing.
    Nothing,
    /// A Neighbor Solicitation to the target's solicited-node group.
    Multicast,
    /// A Neighbor Solicitation to the cached link-layer address.
    Unicast,
}

/// What a step does with the packets waiting for the neighbour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Queued {
    /// Nothing.
    Keep,
    /// They may go: the address is resolved.
    Send,
    /// Resolution failed: Destination Unreachable, code 3, for each.
    Unreachable,
}

/// What a step does with the Default Router List.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Routers {
    /// Nothing.
    Keep,
    /// The neighbour is no longer a router: it leaves the list.
    Remove,
}

/// What a step makes the node do besides changing the entry (RFC 4861
/// section 7, Appendix C).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Actions {
    /// The Default Router List.
    pub routers: Routers,
    /// A solicitation to send.
    pub solicit: Solicit,
    /// The waiting packets.
    pub queued: Queued,
}

/// Nothing to do.
pub const NO_ACTIONS: Actions = Actions {
    routers: Routers::Keep,
    solicit: Solicit::Nothing,
    queued: Queued::Keep,
};

/// Whether an entry holds the link-layer address `link`.
#[must_use]
pub const fn holds(en: Entry, link: [u8; 6]) -> bool {
    !matches!(en.reach, Reach::Incomplete) & same_link(en.link, link)
}

/// The effect of a valid Neighbor Solicitation from `source`, whose target
/// is assigned, on the entry for `source` (RFC 4861 section 7.2.3).
///
/// `slla` is the solicitation's Source Link-Layer Address. From the
/// unspecified address nothing; with an address, a new entry is STALE with
/// `IsRouter` FALSE, and a changed address is replaced and the entry made
/// STALE, its `IsRouter` flag kept.
#[must_use]
pub const fn ns_learn(source: u128, slla: Option<[u8; 6]>, e: Option<Entry>) -> Option<Entry> {
    if source == 0 {
        return e;
    }
    let Some(link) = slla else {
        return e;
    };
    match e {
        None => Some(Entry {
            reach: Reach::Stale,
            link,
            router: IsRouter::No,
        }),
        Some(en) => {
            if holds(en, link) {
                Some(en)
            } else {
                Some(Entry {
                    reach: Reach::Stale,
                    link,
                    router: en.router,
                })
            }
        }
    }
}

/// The router flag of an advertisement as an entry keeps it.
#[must_use]
pub const fn router_of(router: bool) -> IsRouter {
    if router { IsRouter::Yes } else { IsRouter::No }
}

/// The effect of a valid Neighbor Advertisement on the target's entry, with
/// what the node then does (RFC 4861 sections 7.2.5 and 7.3.3).
///
/// The advertisement has the flags `router`, `solicited` and `overrides`
/// and the Target Link-Layer Address `tlla`.
/// No entry: discarded. INCOMPLETE: without an address
/// discarded, else the address recorded, REACHABLE if solicited else
/// STALE, and the waiting packets sent. Otherwise section 7.2.5's I and
/// II. A router that becomes a host leaves the Default Router List.
#[must_use]
pub const fn na_update(
    router: bool,
    solicited: bool,
    overrides: bool,
    tlla: Option<[u8; 6]>,
    e: Option<Entry>,
) -> (Option<Entry>, Actions) {
    let Some(en) = e else {
        return (None, NO_ACTIONS);
    };
    let demoted = matches!(en.router, IsRouter::Yes) & !router;
    let routers = if demoted {
        Routers::Remove
    } else {
        Routers::Keep
    };
    if matches!(en.reach, Reach::Incomplete) {
        return na_incomplete(router, solicited, tlla, en, routers);
    }
    na_complete(router, solicited, overrides, tlla, en, routers)
}

/// `na_update` on an INCOMPLETE entry.
const fn na_incomplete(
    router: bool,
    solicited: bool,
    tlla: Option<[u8; 6]>,
    en: Entry,
    routers: Routers,
) -> (Option<Entry>, Actions) {
    let Some(link) = tlla else {
        return (Some(en), NO_ACTIONS);
    };
    let reach = if solicited {
        Reach::Reachable
    } else {
        Reach::Stale
    };
    (
        Some(Entry {
            reach,
            link,
            router: router_of(router),
        }),
        Actions {
            routers,
            solicit: Solicit::Nothing,
            queued: Queued::Send,
        },
    )
}

/// `na_update` on an entry that is not INCOMPLETE: section 7.2.5's I
/// (Override clear and a different address: REACHABLE becomes STALE,
/// nothing else changes, and IsRouter/Default Router List are not changed)
/// and II (the entry updated).
const fn na_complete(
    router: bool,
    solicited: bool,
    overrides: bool,
    tlla: Option<[u8; 6]>,
    en: Entry,
    routers: Routers,
) -> (Option<Entry>, Actions) {
    let changed = match tlla {
        Some(link) => !same_link(link, en.link),
        None => false,
    };
    let link = match tlla {
        Some(link) => link,
        None => en.link,
    };
    // I: Override clear and a different address: nothing changes, but a
    // REACHABLE entry turns STALE. II: the entry is updated.
    let ignored = !overrides & changed;
    let actions = if ignored {
        NO_ACTIONS
    } else {
        Actions {
            routers,
            solicit: Solicit::Nothing,
            queued: Queued::Keep,
        }
    };
    let reach = if ignored {
        if matches!(en.reach, Reach::Reachable) {
            Reach::Stale
        } else {
            en.reach
        }
    } else if solicited {
        Reach::Reachable
    } else if changed {
        Reach::Stale
    } else {
        en.reach
    };
    let kept = if ignored { en.link } else { link };
    let flag = if ignored {
        en.router
    } else {
        router_of(router)
    };
    (
        Some(Entry {
            reach,
            link: kept,
            router: flag,
        }),
        actions,
    )
}

/// The effect of a valid Router Advertisement with Source Link-Layer
/// Address `slla` on the entry for its source (RFC 4861 section 6.3.4):
/// `IsRouter` set, a new or changed address recorded STALE.
#[must_use]
pub const fn ra_learn(slla: Option<[u8; 6]>, e: Option<Entry>) -> Option<Entry> {
    match e {
        None => match slla {
            Some(link) => Some(Entry {
                reach: Reach::Stale,
                link,
                router: IsRouter::Yes,
            }),
            None => None,
        },
        Some(en) => match slla {
            None => Some(Entry {
                reach: en.reach,
                link: en.link,
                router: IsRouter::Yes,
            }),
            Some(link) => {
                if holds(en, link) {
                    Some(Entry {
                        reach: en.reach,
                        link: en.link,
                        router: IsRouter::Yes,
                    })
                } else {
                    Some(Entry {
                        reach: Reach::Stale,
                        link,
                        router: IsRouter::Yes,
                    })
                }
            }
        },
    }
}

/// An event of Neighbor Unreachability Detection for one neighbour (RFC
/// 4861 section 7.3.3, Appendix C).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// A unicast packet to send; a created entry takes this `IsRouter`.
    Send(IsRouter),
    /// Reachability confirmed from above (section 7.3.1).
    UpperConfirm,
    /// `ReachableTime` passed since the last confirmation.
    ReachableTimeout,
    /// `DELAY_FIRST_PROBE_TIME` passed in DELAY.
    DelayTimeout,
    /// The retransmit timer expired after this many solicitations.
    RetransTimeout(u8),
    /// Link-specific information says the path failed.
    LinkFailure,
}

/// The entry `e` unchanged, nothing done.
const fn same(e: Option<Entry>) -> (Option<Entry>, Actions) {
    (e, NO_ACTIONS)
}

/// `en` in state `reach`.
const fn in_state(en: Entry, reach: Reach) -> Entry {
    Entry {
        reach,
        link: en.link,
        router: en.router,
    }
}

/// `actions` that only solicit.
const fn soliciting(solicit: Solicit) -> Actions {
    Actions {
        routers: Routers::Keep,
        solicit,
        queued: Queued::Keep,
    }
}

/// The effect of an event on the entry, with what the node does (RFC 4861
/// sections 7.2.2, 7.3.1 and 7.3.3, summarised in Appendix C).
///
/// Resolution
/// and probing fail after `MAX_MULTICAST_SOLICIT` and
/// `MAX_UNICAST_SOLICIT` solicitations: the entry is deleted.
#[must_use]
pub const fn nud_step(e: Option<Entry>, ev: Event) -> (Option<Entry>, Actions) {
    let Some(en) = e else {
        return match ev {
            Event::Send(router) => (
                Some(Entry {
                    reach: Reach::Incomplete,
                    link: [0; 6],
                    router,
                }),
                soliciting(Solicit::Multicast),
            ),
            _ => (None, NO_ACTIONS),
        };
    };
    match ev {
        Event::Send(_) => {
            if matches!(en.reach, Reach::Stale) {
                (Some(in_state(en, Reach::Delay)), NO_ACTIONS)
            } else {
                same(e)
            }
        }
        Event::UpperConfirm => {
            if matches!(en.reach, Reach::Incomplete) {
                same(e)
            } else {
                (Some(in_state(en, Reach::Reachable)), NO_ACTIONS)
            }
        }
        Event::ReachableTimeout => {
            if matches!(en.reach, Reach::Reachable) {
                (Some(in_state(en, Reach::Stale)), NO_ACTIONS)
            } else {
                same(e)
            }
        }
        Event::DelayTimeout => {
            if matches!(en.reach, Reach::Delay) {
                (
                    Some(in_state(en, Reach::Probe)),
                    soliciting(Solicit::Unicast),
                )
            } else {
                same(e)
            }
        }
        Event::RetransTimeout(sent) => retrans_timeout(en, sent),
        Event::LinkFailure => (None, NO_ACTIONS),
    }
}

/// `nud_step` on a retransmit timeout after `sent` solicitations.
const fn retrans_timeout(en: Entry, sent: u8) -> (Option<Entry>, Actions) {
    match en.reach {
        Reach::Incomplete => {
            if sent < MAX_MULTICAST_SOLICIT {
                (Some(en), soliciting(Solicit::Multicast))
            } else {
                (
                    None,
                    Actions {
                        routers: Routers::Keep,
                        solicit: Solicit::Nothing,
                        queued: Queued::Unreachable,
                    },
                )
            }
        }
        Reach::Probe => {
            if sent < MAX_UNICAST_SOLICIT {
                (Some(en), soliciting(Solicit::Unicast))
            } else {
                (None, NO_ACTIONS)
            }
        }
        _ => (Some(en), NO_ACTIONS),
    }
}

/// A Neighbor Advertisement a node sends.
#[derive(Clone, Copy, Debug)]
pub struct Reply {
    /// Its IP destination.
    pub destination: u128,
    /// The Router flag.
    pub router: bool,
    /// The Solicited flag.
    pub solicited: bool,
    /// The Override flag.
    pub overrides: bool,
    /// The Target Address.
    pub target: u128,
    /// The Target Link-Layer Address option, if included.
    pub tlla: Option<[u8; 6]>,
}

/// The advertisement answering a valid Neighbor Solicitation from `source`
/// to `destination` for `target` (RFC 4861 section 7.2.4).
///
/// The node is a router or not and has the link-layer address `link`; `anycast` and
/// `proxied` say what the target is to the node. The Target Link-Layer
/// Address option is included when the solicitation went to a multicast
/// address, and when `include` says so; the Override flag is set unless
/// the target is anycast or proxied or the option is left out; to the
/// unspecified source the answer goes to all-nodes with Solicited clear,
/// else back to the source with Solicited set.
#[must_use]
#[allow(
    clippy::too_many_arguments,
    clippy::fn_params_excessive_bools,
    reason = "the section's own inputs, one each"
)]
pub const fn na_reply(
    router: bool,
    link: [u8; 6],
    source: u128,
    destination: u128,
    target: u128,
    anycast: bool,
    proxied: bool,
    include: bool,
) -> Reply {
    let included = is_multicast(destination) | include;
    let tlla = if included { Some(link) } else { None };
    let unspecified = source == 0;
    Reply {
        destination: if unspecified { ALL_NODES } else { source },
        router,
        solicited: !unspecified,
        overrides: !(anycast | proxied | !included),
        target,
        tlla,
    }
}

/// One tentative address's test: the solicitations sent for it (RFC 4862
/// section 5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dad {
    /// Solicitations sent.
    pub sent: u32,
}

/// How a test stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Not decided.
    Pending,
    /// Another node uses the address.
    Duplicate,
    /// No other node answered.
    Unique,
}

/// Whether the interface is enabled: an address was installed on it
/// (RFC 4861 section 6.3.7: Router Solicitations start when it is).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Enabled {
    /// Not yet.
    No,
    /// Since its first address.
    Yes,
}

/// A valid Neighbor Solicitation for the tentative address (RFC 4862
/// section 5.4.3, RFC 7527 section 4.2).
///
/// It comes from `source` with the nonce `nonce` (zero for none), while
/// the address's test sent `d`'s solicitations, each with the nonce `ours`
/// (zero when no nonce was drawn).
///
/// From a unicast source, address resolution, ignored. From the
/// unspecified source, our own probe looped back when at least one probe
/// was sent and it carries the nonzero nonce we sent, ignored; any other
/// is another node's test, and the address a duplicate (Linux
/// `ndisc_recv_ns` with enhanced duplicate address detection).
#[must_use]
pub const fn dad_on_ns(source: u128, nonce: u64, ours: u64, d: Dad) -> Verdict {
    if source != 0 {
        return Verdict::Pending;
    }
    if (d.sent != 0) & (nonce != 0) & (nonce == ours) {
        return Verdict::Pending;
    }
    Verdict::Duplicate
}

/// The test's end (RFC 4862 section 5.4): unique once `transmits`
/// solicitations are sent and `retrans_ms` passed after the last, at
/// `last_ms`, with no duplicate found.
#[must_use]
pub const fn dad_done(transmits: u32, retrans_ms: u64, last_ms: u64, now: u64, d: Dad) -> Verdict {
    if d.sent != transmits {
        return Verdict::Pending;
    }
    if now < last_ms {
        return Verdict::Pending;
    }
    if now - last_ms >= retrans_ms {
        Verdict::Unique
    } else {
        Verdict::Pending
    }
}

/// Whether an address is tested (RFC 4862 section 5.4): every unicast
/// address, unless `DupAddrDetectTransmits` is zero; never an anycast one.
#[must_use]
pub const fn needs_dad(transmits: u8, anycast: bool) -> bool {
    (transmits != 0) & !anycast
}

/// What became of an address the interface holds (RFC 4862 section 5.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OwnState {
    /// Under test: not yet assigned.
    Tentative,
    /// Unique: assigned.
    Assigned,
    /// Another node uses it: never assigned.
    Duplicate,
}

/// One of the interface's IPv6 addresses.
#[derive(Clone, Copy, Debug)]
pub struct Own {
    /// The address.
    pub address: u128,
    /// Whether it is an anycast address (RFC 4861 section 7.2.4, RFC 4862
    /// section 5.4).
    pub anycast: bool,
    /// What became of it.
    pub state: OwnState,
    /// Its test.
    pub dad: Dad,
    /// When its test next acts.
    pub deadline: u64,
    /// When its last solicitation went.
    pub last: u64,
    /// When the layer below last refused one of its solicitations since the
    /// last one sent: the next goes `RetransTimer` after it.
    pub refused: When,
    /// The nonce its test's solicitations carry (RFC 7527 section 4.1);
    /// zero for none (absent).
    pub nonce: u64,
}

/// No address.
pub const NO_OWN: Own = Own {
    address: 0,
    anycast: false,
    state: OwnState::Duplicate,
    dad: Dad { sent: 0 },
    deadline: u64::MAX,
    last: 0,
    refused: When::Never,
    nonce: 0,
};

/// One Neighbor Cache place: the neighbour (zero for an empty place), its
/// entry, when its timer runs out and the solicitations sent since its
/// state last changed.
#[derive(Clone, Copy, Debug)]
pub struct Neighbour6 {
    /// The neighbour's address; zero for an empty place.
    pub address: u128,
    /// The entry.
    pub entry: Entry,
    /// When the entry's current state timer was set.
    pub since: u64,
    /// When its timer runs out; `u64::MAX` for none.
    pub deadline: u64,
    /// Solicitations sent in INCOMPLETE or PROBE.
    pub sent: u8,
    /// Resolution failed. What waited for it is refused until the entry's
    /// timer ends, a millisecond later, and the entry goes.
    pub failed: bool,
    /// Solicitation owed for this neighbour, emitted on demand.
    pub want_ns: Solicit,
    /// The time this neighbour's next solicitation is spaced from (RFC 4861
    /// section 7.3.3): when its last solicitation went, or, for an entry
    /// created since, what `Nd::ns_unheld` had for it, which is no earlier
    /// than any solicitation to the same address from an entry evicted or
    /// deleted before.
    pub ns_spaced_from: When,
    /// When the neighbour was last confirmed reachable (RFC 4861 section
    /// 7.3.1), kept while its entry is probed.
    pub confirmed: When,
}

/// An empty Neighbor Cache place.
pub const NO_NEIGHBOUR6: Neighbour6 = Neighbour6 {
    address: 0,
    entry: Entry {
        reach: Reach::Incomplete,
        link: [0; 6],
        router: IsRouter::No,
    },
    since: 0,
    deadline: u64::MAX,
    sent: 0,
    failed: false,
    want_ns: Solicit::Nothing,
    ns_spaced_from: When::Never,
    confirmed: When::Never,
};

/// One Default Router List entry: the router and when its lifetime ends.
#[derive(Clone, Copy, Debug)]
pub struct Router6 {
    /// The router's address; zero for an empty place.
    pub address: u128,
    /// When the router's lifetime was last set.
    pub since: u64,
    /// The router's lifetime in milliseconds.
    pub lifetime_ms: u64,
    /// When its lifetime ends (saturated for wake scheduling).
    pub until: u64,
}

/// An empty router place.
pub const NO_ROUTER6: Router6 = Router6 {
    address: 0,
    since: 0,
    lifetime_ms: 0,
    until: 0,
};

/// How many Destination Cache entries the link keeps.
pub const DESTS6: usize = 8;

/// One Destination Cache entry (RFC 4861 section 5.1): a destination and
/// the next hop its packets went to, or a Redirect set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dest6 {
    /// The destination; zero, the unspecified address, which is never a
    /// destination (RFC 4291 section 2.5.2), for an empty place.
    pub destination: u128,
    /// Its next hop.
    pub hop: u128,
}

/// An empty Destination Cache place.
pub const NO_DEST6: Dest6 = Dest6 {
    destination: 0,
    hop: 0,
};

/// A Redirect's effect on its target's entry (RFC 4861 section 8.3).
///
/// With a Target Link-Layer Address `tlla`, an entry is created STALE, or
/// updated, STALE when the address changed; `IsRouter` is TRUE when the
/// target is not the destination, else FALSE for a new entry and unchanged
/// for one there.
#[must_use]
pub const fn redirect_learn(
    target: u128,
    destination: u128,
    tlla: Option<[u8; 6]>,
    e: Option<Entry>,
) -> Option<Entry> {
    let on_link = target == destination;
    match e {
        None => match tlla {
            Some(link) => Some(Entry {
                reach: Reach::Stale,
                link,
                router: if on_link { IsRouter::No } else { IsRouter::Yes },
            }),
            None => None,
        },
        Some(en) => {
            let router = if on_link { en.router } else { IsRouter::Yes };
            match tlla {
                None => Some(Entry {
                    reach: en.reach,
                    link: en.link,
                    router,
                }),
                Some(link) => {
                    if holds(en, link) {
                        Some(Entry {
                            reach: en.reach,
                            link: en.link,
                            router,
                        })
                    } else {
                        Some(Entry {
                            reach: Reach::Stale,
                            link,
                            router,
                        })
                    }
                }
            }
        }
    }
}

/// Where `destination` is in `dests`, or `dests.len()`.
#[must_use]
pub const fn dest_place_in(dests: &[Dest6], destination: u128) -> usize {
    let mut at = 0;
    while at < dests.len() {
        if dests[at].destination == destination {
            return at;
        }
        at += 1;
    }
    dests.len()
}

/// The first hop `dests` holds for `destination`.
#[must_use]
pub const fn first_hop_in(dests: &[Dest6], destination: u128) -> Option<u128> {
    if destination == 0 {
        return None;
    }
    let at = dest_place_in(dests, destination);
    if at == dests.len() {
        return None;
    }
    Some(dests[at].hop)
}

/// Whether `address` is on the Default Router List `routers`.
#[must_use]
pub const fn router_in(routers: &[Router6], address: u128) -> bool {
    if address == 0 {
        return false;
    }
    let mut at = 0;
    while at < routers.len() {
        if routers[at].address == address {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether a live Neighbor Cache entry for `address` has `IsRouter` set.
#[must_use]
pub const fn cache_is_router_in(cache: &[Neighbour6], address: u128) -> bool {
    if address == 0 {
        return false;
    }
    let mut at = 0;
    while at < cache.len() {
        let entry = cache[at];
        if (entry.address == address) & !entry.failed & matches!(entry.entry.router, IsRouter::Yes)
        {
            return true;
        }
        at += 1;
    }
    false
}

/// The current first-hop router for `destination` (RFC 4861 section 8.1).
///
/// Returns a Destination Cache hop distinct from `destination` that is known
/// to be a router (on the Default Router List or with `IsRouter` set).
#[must_use]
pub const fn first_hop_router_in(
    dests: &[Dest6],
    cache: &[Neighbour6],
    routers: &[Router6],
    destination: u128,
) -> Option<u128> {
    let Some(hop) = first_hop_in(dests, destination) else {
        return None;
    };
    if hop == destination {
        return None;
    }
    if router_in(routers, hop) | cache_is_router_in(cache, hop) {
        Some(hop)
    } else {
        None
    }
}

/// Who a new Neighbor Cache entry is for, which says what places it may
/// take (RFC 4861 section 5.3 leaves the choice to the host). Each may take
/// an empty place or a failed resolution's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    /// A peer's message (a solicitation's or advertisement's source, a
    /// Redirect's target): a STALE one that is no listed router's.
    Peer,
    /// A packet of this host's to a neighbour: any place but a listed
    /// router's and one whose resolution is under way.
    Send,
    /// A packet of this host's to a router on the Default Router List:
    /// any place but another listed router's.
    Router,
}

/// How many ranks [`place_rank`] gives.
const PLACE_RANKS: u8 = 5;

/// The rank of a taken place, lower given up first.
///
/// A failed resolution's 0 (Linux's `neigh_forced_gc` frees one at once),
/// STALE with nothing to send 1, INCOMPLETE 2, REACHABLE 3, DELAY, PROBE or
/// STALE with a solicitation owed 4.
#[must_use]
pub const fn place_rank(n: Neighbour6) -> u8 {
    if n.failed {
        return 0;
    }
    let idle = matches!(n.want_ns, Solicit::Nothing);
    match n.entry.reach {
        Reach::Stale => {
            if idle {
                1
            } else {
                4
            }
        }
        Reach::Incomplete => 2,
        Reach::Reachable => 3,
        Reach::Delay | Reach::Probe => 4,
    }
}

/// Whether `claim` may take a place of rank `rank` ([`place_rank`]).
///
/// A send takes no INCOMPLETE place: RFC 4861 section 7.2.2 has a lookup end
/// when its solicitations are used up, and two sends to two new neighbours
/// would take one place from each other at every call, neither ever found.
/// With no place it may take, the send waits until a lookup ends.
const fn may_take(claim: Claim, rank: u8) -> bool {
    match claim {
        Claim::Peer => rank <= 1,
        Claim::Send => rank != 2,
        Claim::Router => true,
    }
}

/// What the age of a taken place is counted from: when its neighbour was last
/// confirmed reachable, else when its state began.
const fn place_age(n: Neighbour6) -> u64 {
    match n.entry.reach {
        Reach::Reachable | Reach::Delay | Reach::Probe => match n.confirmed {
            When::At(at) => at,
            When::Never => 0,
        },
        Reach::Stale | Reach::Incomplete => n.since,
    }
}

/// A host's Neighbor Discovery state on one interface, its tables in the
/// arenas `M` names.
#[derive(Clone)]
pub struct Nd<M: Memory> {
    /// The interface's addresses, first `own_len`.
    pub own: M::Own,
    /// How many.
    pub own_len: usize,
    /// The Neighbor Cache.
    pub cache: M::Neighbours6,
    /// The Default Router List.
    pub routers: M::Routers6,
    /// `BaseReachableTime` (section 6.3.2).
    pub base_reachable_ms: u64,
    /// `ReachableTime`.
    pub reachable_ms: u64,
    /// `RetransTimer`.
    pub retrans_ms: u64,
    /// `CurHopLimit`; zero while no advertisement gave one.
    pub cur_hop_limit: u8,
    /// `LinkMTU`.
    pub link_mtu: u32,
    /// `DupAddrDetectTransmits` (RFC 4862 section 5.1).
    pub dad_transmits: u8,
    /// Router Solicitations sent.
    pub solicitations: u8,
    /// When the next goes; `u64::MAX` for never.
    pub solicit_at: u64,
    /// The keystream of the random draws, from the interface's
    /// [`NdSource`].
    pub random: Stream,
    /// The keystream of duplicate address detection's nonces, from the
    /// interface's [`DadSource`].
    pub nonces: Stream,
    /// Counts the changes to the addresses' states and the routers.
    pub generation: u64,
    /// The default router last queued for IP in
    /// [`LinkParameters`](fictionet_interface_packets::LinkParameters), zero
    /// for none, [`PARAMETERS_UNTOLD`] while parameters wait for a place.
    pub router_told: u128,
    /// The Default Router List place the choice among routers not known
    /// reachable starts at, so they are chosen in turn (RFC 4861 section
    /// 6.3.6: "in a round-robin fashion").
    pub router_next: usize,
    /// The Destination Cache.
    pub dests: M::Destinations6,
    /// Whether the interface was enabled. A router's always was, so it never
    /// starts to solicit routers.
    pub enabled: Enabled,
    /// When the interface was enabled (its first address installed).
    pub enabled_at: u64,
    /// Random delay drawn for the first Router Solicitation.
    pub rs_delay: u64,
    /// When the last Router Solicitation went; while none has, when the last
    /// advertisement with a nonzero Router Lifetime came.
    pub last_rs: When,
    /// When the neighbours without an entry were last asked for: a new entry's
    /// solicitations are spaced from it (RFC 4861 section 7.3.3).
    pub ns_unheld: Unheld,
    /// The place the next new destination takes when none is empty: old
    /// entries are collected in turn (RFC 4861 section 5.3).
    pub dest_next: usize,
}

/// The least Retrans Timer or Reachable Time an advertisement sets, in
/// milliseconds (Linux `ndisc_router_discovery`: HZ/10).
pub const MIN_ADVERTISED_MS: u64 = 100;
/// The most Reachable Time an advertisement sets (RFC 4861 section 6.2.1:
/// "MUST be no greater than 3,600,000 milliseconds").
pub const MAX_REACHABLE_TIME_MS: u64 = 3_600_000;

/// The octets one draw takes from the stream: one 64-bit word.
const DRAW_OCTETS: u64 = 8;

/// A random draw between zero and `most`, both included, from the
/// `ChaCha20` stream `random`: one 64-bit word mapped into the range by a
/// multiply (the high half of `word * (most + 1)`), with no redraw, so the
/// draw always ends. Its bias is below `(most + 1) / 2^64`. When the
/// stream cannot give a word (its keystream has ended), it takes nothing
/// and the draw is `otherwise`, a value the caller picks in the range.
fn draw_from(random: &mut Stream, most: u64, otherwise: u64) -> u64 {
    if !random.can_draw(DRAW_OCTETS) {
        return otherwise;
    }
    let word = random.random_u64();
    ((u128::from(word) * (u128::from(most) + 1)) >> 64) as u64
}

/// A random `ReachableTime` for `base` from the stream `random`: between
/// 0.5 and 1.5 times it (RFC 4861 section 6.3.2). When the stream cannot
/// draw, it is `base` itself, which is in that range.
fn sample_from(random: &mut Stream, base: u64) -> u64 {
    let least = base.div_ceil(2);
    let most = (base / 2).saturating_add(base);
    least + draw_from(random, most - least, base - least)
}

/// Six random octets for a duplicate address detection test, not all zero
/// (RFC 7527 section 4.1; Linux `addrconf_dad_kick` draws one per test).
///
/// Returns zero (absent) when the stream cannot draw, so the test runs
/// conservatively without a Nonce option or nonce-based loopback
/// suppression. A zero 48-bit draw maps to `1` so a healthy stream always
/// yields a nonzero six-octet nonce in one draw without looping.
pub(crate) fn draw_nonce_from(nonces: &mut Stream) -> u64 {
    if !nonces.can_draw(DRAW_OCTETS) {
        return 0;
    }
    let word = nonces.random_u64() & 0xffff_ffff_ffff;
    if word == 0 { 1 } else { word }
}

/// Where the address `address` is among `own`, or `own.len()`.
#[must_use]
pub const fn own_place_in(own: &[Own], address: u128) -> usize {
    let mut at = 0;
    while at < own.len() {
        if own[at].address == address {
            return at;
        }
        at += 1;
    }
    own.len()
}

/// Whether `address` is among `own` in `state`.
#[must_use]
pub const fn own_in(own: &[Own], address: u128, state: OwnState) -> bool {
    let at = own_place_in(own, address);
    if at == own.len() {
        return false;
    }
    let kept = own[at].state;
    matches!(
        (kept, state),
        (OwnState::Tentative, OwnState::Tentative)
            | (OwnState::Assigned, OwnState::Assigned)
            | (OwnState::Duplicate, OwnState::Duplicate)
    )
}

impl<M: Memory> Nd<M> {
    /// No addresses, no neighbours, the protocol's default variables, and
    /// random draws from `source` and nonces from `dad`, with all entries in the supplied arenas
    /// initialized as empty and `LinkMTU` set to `link_mtu`.
    #[must_use]
    pub fn new(
        source: NdSource,
        dad: DadSource,
        own: M::Own,
        cache: M::Neighbours6,
        routers: M::Routers6,
        dests: M::Destinations6,
        link_mtu: u32,
    ) -> Self {
        let mut random = source.into_stream();
        let reachable_ms = sample_from(&mut random, REACHABLE_TIME_MS);
        let mut nd = Self {
            own,
            own_len: 0,
            cache,
            routers,
            dests,
            enabled: if M::IS_ROUTER {
                Enabled::Yes
            } else {
                Enabled::No
            },
            enabled_at: 0,
            rs_delay: 0,
            last_rs: When::Never,
            ns_unheld: Unheld::NONE,
            dest_next: 0,
            base_reachable_ms: REACHABLE_TIME_MS,
            reachable_ms,
            retrans_ms: RETRANS_TIMER_MS,
            cur_hop_limit: 0,
            link_mtu,
            dad_transmits: DUP_ADDR_DETECT_TRANSMITS,
            solicitations: 0,
            solicit_at: u64::MAX,
            random,
            nonces: dad.into_stream(),
            generation: 0,
            router_told: 0,
            router_next: 0,
        };
        nd.own.as_mut().fill(NO_OWN);
        nd.cache.as_mut().fill(NO_NEIGHBOUR6);
        nd.routers.as_mut().fill(NO_ROUTER6);
        nd.dests.as_mut().fill(NO_DEST6);
        nd
    }

    /// A nonce for a test's solicitations: six random octets, not all zero
    /// (RFC 7527 section 4.1), or zero (absent) when the stream cannot draw.
    pub fn draw_nonce(&mut self) -> u64 {
        draw_nonce_from(&mut self.nonces)
    }

    /// A random draw between zero and `most`, both included; zero when the
    /// stream cannot draw.
    pub fn draw(&mut self, most: u64) -> u64 {
        draw_from(&mut self.random, most, 0)
    }

    /// A random `ReachableTime` for `base`: between 0.5 and 1.5 times it
    /// (RFC 4861 section 6.3.2).
    pub fn sample_reachable(&mut self, base: u64) -> u64 {
        sample_from(&mut self.random, base)
    }

    /// The interface's addresses held.
    #[must_use]
    pub fn owned(&self) -> &[Own] {
        &self.own.as_ref()[..self.own_len]
    }

    /// The places for the interface's addresses.
    #[must_use]
    pub fn own_capacity(&self) -> usize {
        self.own.as_ref().len()
    }

    /// The places of the Neighbor Cache.
    #[must_use]
    pub fn cache_len(&self) -> usize {
        self.cache.as_ref().len()
    }

    /// The places of the Default Router List.
    #[must_use]
    pub fn routers_len(&self) -> usize {
        self.routers.as_ref().len()
    }

    /// Where the interface's address `address` is, or `own_len`.
    #[must_use]
    pub fn own_place(&self, address: u128) -> usize {
        own_place_in(self.owned(), address)
    }

    /// Whether `address` is one of the interface's addresses in `state`.
    #[must_use]
    pub fn own_in(&self, address: u128, state: OwnState) -> bool {
        own_in(self.owned(), address, state)
    }

    /// Whether a packet to `destination` is for this interface's Neighbor
    /// Discovery: all-nodes, an assigned address, or the solicited-node
    /// group of an address it holds or tests (RFC 4861 section 7.2.1).
    #[must_use]
    pub fn listens(&self, destination: u128) -> bool {
        if destination == ALL_NODES {
            return true;
        }
        let owned = self.owned();
        let mut at = 0;
        while at < owned.len() {
            let own = owned[at];
            let kept = !matches!(own.state, OwnState::Duplicate);
            if kept & (solicited_node(own.address) == destination) {
                return true;
            }
            if matches!(own.state, OwnState::Assigned) & (own.address == destination) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// The first assigned unicast address, or zero.
    #[must_use]
    pub fn assigned_source(&self) -> u128 {
        let owned = self.owned();
        let mut at = 0;
        while at < owned.len() {
            if matches!(owned[at].state, OwnState::Assigned) & !owned[at].anycast {
                return owned[at].address;
            }
            at += 1;
        }
        0
    }

    /// Whether the interface has any tentative IPv6 address undergoing DAD.
    #[must_use]
    pub fn has_tentative(&self) -> bool {
        let owned = self.owned();
        let mut at = 0;
        while at < owned.len() {
            if matches!(owned[at].state, OwnState::Tentative) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// Where the neighbour `address` is kept, or `cache_len()`.
    #[must_use]
    pub fn place(&self, address: u128) -> usize {
        let cache = self.cache.as_ref();
        if address == 0 {
            return cache.len();
        }
        let mut at = 0;
        while at < cache.len() {
            if cache[at].address == address {
                return at;
            }
            at += 1;
        }
        cache.len()
    }

    /// The entry for `address`, if any.
    #[must_use]
    pub fn entry(&self, address: u128) -> Option<Entry> {
        let at = self.place(address);
        let cache = self.cache.as_ref();
        if at == cache.len() || cache[at].failed {
            return None;
        }
        Some(cache[at].entry)
    }

    /// The link-layer address of the neighbour `address`, when its entry
    /// has one: any state but INCOMPLETE (RFC 4861 section 7.3.3:
    /// "While reasserting a neighbor's reachability, a node continues
    /// sending packets to that neighbor using the cached link-layer
    /// address").
    #[must_use]
    #[inline(never)]
    pub fn resolved(&self, address: u128) -> Option<[u8; 6]> {
        match self.entry(address) {
            Some(en) => {
                if matches!(en.reach, Reach::Incomplete) {
                    None
                } else {
                    Some(en.link)
                }
            }
            None => None,
        }
    }

    /// The place a new neighbour takes for `claim`: an empty one, else the
    /// lowest ranked ([`place_rank`]) that `claim` may take, the oldest of
    /// equals; `cache_len()` for none. The entry of a router on the
    /// Default Router List is taken only once its resolution failed.
    #[must_use]
    pub fn victim(&self, claim: Claim) -> usize {
        let count = self.cache_len();
        let empty = self.first_empty();
        if empty < count {
            return empty;
        }
        let cache = self.cache.as_ref();
        let mut best = count;
        let mut best_rank = PLACE_RANKS;
        let mut best_age = u64::MAX;
        let mut at = 0;
        while at < count {
            let n = cache[at];
            let rank = place_rank(n);
            let kept = self.is_router(n.address) & !n.failed;
            let age = place_age(n);
            let better = (rank < best_rank) | ((rank == best_rank) & (age < best_age));
            if !kept & may_take(claim, rank) & better {
                best = at;
                best_rank = rank;
                best_age = age;
            }
            at += 1;
        }
        best
    }

    /// The first empty place, or `cache_len()`.
    #[must_use]
    pub fn first_empty(&self) -> usize {
        let cache = self.cache.as_ref();
        let mut at = 0;
        while at < cache.len() {
            if cache[at].address == 0 {
                return at;
            }
            at += 1;
        }
        cache.len()
    }

    /// Whether `address` is on the Default Router List.
    #[must_use]
    pub fn is_router(&self, address: u128) -> bool {
        let routers = self.routers.as_ref();
        let mut at = 0;
        while at < routers.len() {
            if (routers[at].address == address) & (address != 0) {
                return true;
            }
            at += 1;
        }
        false
    }

    /// A default router (RFC 4861 section 6.3.6): one whose entry is not
    /// INCOMPLETE (known reachable or probably reachable) first, else any;
    /// zero for none.
    #[must_use]
    pub fn default_router(&self) -> u128 {
        let reachable = self.reachable_router();
        if reachable != 0 {
            return reachable;
        }
        self.any_router()
    }

    /// A router whose entry is not INCOMPLETE, or zero.
    #[must_use]
    pub fn reachable_router(&self) -> u128 {
        let count = self.routers_len();
        let mut at = 0;
        while at < count {
            let r = self.routers.as_ref()[at].address;
            if (r != 0) & self.resolved(r).is_some() {
                return r;
            }
            at += 1;
        }
        0
    }

    /// Any router, the first from place `router_next` on, wrapping; zero
    /// for none.
    #[must_use]
    pub fn any_router(&self) -> u128 {
        let routers = self.routers.as_ref();
        let count = routers.len();
        let mut step = 0;
        while step < count {
            let mut at = self.router_next + step;
            if at >= count {
                at -= count;
            }
            let r = routers[at].address;
            if r != 0 {
                return r;
            }
            step += 1;
        }
        0
    }

    /// Where `destination` is in the Destination Cache, or the cache's length.
    #[must_use]
    pub fn dest_place(&self, destination: u128) -> usize {
        dest_place_in(self.dests.as_ref(), destination)
    }

    /// The first hop the Destination Cache holds for `destination`.
    #[must_use]
    pub fn first_hop(&self, destination: u128) -> Option<u128> {
        first_hop_in(self.dests.as_ref(), destination)
    }

    /// `destination`'s next hop becomes `hop`: in its place, an empty one,
    /// or the next old one collected (RFC 4861 section 5.3).
    pub fn set_dest(&mut self, destination: u128, hop: u128) {
        let capacity = self.dests.as_ref().len();
        if destination == 0 || capacity == 0 {
            return;
        }
        let mut at = self.dest_place(destination);
        if at == capacity {
            at = self.dest_place(0);
        }
        if at == capacity {
            at = self.dest_next;
            self.dest_next = (self.dest_next + 1) % capacity;
        }
        self.dests.as_mut()[at] = Dest6 { destination, hop };
    }

    /// Drops every Destination Cache entry whose next hop is `router`
    /// (RFC 4861 sections 6.3.5 and 7.3.3).
    pub fn drop_router(&mut self, router: u128) {
        if router == 0 {
            return;
        }
        let mut at = 0;
        let dests = self.dests.as_mut();
        while at < dests.len() {
            if dests[at].hop == router {
                dests[at] = NO_DEST6;
            }
            at += 1;
        }
    }
}

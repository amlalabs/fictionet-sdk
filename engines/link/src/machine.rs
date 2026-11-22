//! The link as a machine: what it holds, how it is built, its timers, and
//! its four sides.
//!
//! What the link owes goes in two rings of the caller's memory: the frames
//! for the wire and the items for IP, each the shared record itself. A
//! frame's packet is in the pool from the moment the frame is owed (a
//! datagram IP gave, or a message the link wrote into the slot it took), so
//! `holds` says exactly what `next` gives. Nothing owed moves through the
//! rows.
//!
//! Nothing owed is ever dropped. A timer runs, and an input is taken, only
//! when the rings have room for everything it may make ([`Need`]). A timer
//! whose outputs do not fit stays due, and the link waits, its clock at
//! that timer's moment, until a neighbor pulls and the room is there; the
//! options of a Router Advertisement wait the same way, the advertisement's
//! packet kept until they are done.

use fictionet_core::pool::{Id, Packets};
use fictionet_core::{Down, Holds, Room, SM, Source, Stream, Time, Up, Wake};
use fictionet_interface_frames::Payload;
use fictionet_interface_packets as packets;
use fictionet_proto_link::ndp;

use crate::discovery::Advert;
use crate::memory::{Memory, Pools, Ring, pop, push};
use crate::rows::Body;
use crate::setup::{Config, Mac};
use crate::table::Table;
use crate::{Frame, FromIp, ToIp};

/// Rows a received frame may need: a table entry and one more.
const FRAME_ROWS: usize = 2;
/// Rows a request from IP may need: a table entry, the packet waiting in
/// it, and an address.
const REQUEST_ROWS: usize = 4;

/// Whether IPv6 runs on the interface (RFC 4862 5.4.5: "IP operation on
/// the interface SHOULD be disabled" when a hardware-derived link-local
/// address is a duplicate).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ipv6 {
    Enabled,
    Disabled,
}

/// The places in each ring that a piece of owed work may fill: what it
/// needs free before it runs.
#[derive(Clone, Copy, Debug)]
pub struct Need {
    pub(crate) down: usize,
    pub(crate) up: usize,
}

impl Need {
    /// Work that makes nothing.
    pub(crate) const NOTHING: Self = Self { down: 0, up: 0 };
    /// One frame for the wire: a solicitation, a request, a poll or a
    /// delayed answer.
    pub(crate) const FRAME: Self = Self { down: 1, up: 0 };
    /// One item for IP: the report of new link parameters.
    pub(crate) const REPORT: Self = Self { down: 0, up: 1 };
    /// A Prefix Information option: an address formed and assigned at once
    /// is reported assigned and maybe deprecated, a refreshed one deprecated
    /// or preferred again.
    pub(crate) const PREFIX: Self = Self { down: 0, up: 2 };
    /// Whether the work needs any place: work that needs none never waits,
    /// so the stall of nothing is no stall.
    pub(crate) const fn any(self) -> bool {
        self.down + self.up > 0
    }

    /// An address assigned: reported assigned, and deprecated when its
    /// preferred lifetime is over.
    pub(crate) const ASSIGNED: Self = Self { down: 0, up: 2 };
}

/// The next timer due by a moment.
#[derive(Clone, Copy)]
enum Work {
    /// The next Router Solicitation, due then.
    Solicit(u64),
    /// The timer of a row, due then.
    Timer(u64, Id),
    /// None is due.
    Done,
}

/// Whether a Router Advertisement has been heard (RFC 4861 6.3.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heard {
    Nothing,
    Advertisement,
}

/// The Ethernet link of one host interface, on the memory `M` names
/// ([`Memory`]).
pub struct Link<M: Memory> {
    pub(crate) config: Config,
    pub(crate) now: u64,
    pub(crate) table: Table<M::Packet, M::Rows, M::Buckets, M::Timers>,
    pub(crate) packets: M::Packets,
    pub(crate) random: Stream,
    /// The station's first IPv4 address, the sender of its polls.
    pub(crate) ipv4: Option<u32>,
    pub(crate) ipv6: Ipv6,
    /// The frames owed to the wire and the items owed to IP: the shared
    /// records, each made when it became owed, in their rings.
    pub(crate) down_places: M::Down,
    pub(crate) down: Ring,
    pub(crate) up_places: M::Up,
    pub(crate) up: Ring,
    /// The interface's IPv6 addresses, newest first, and their count.
    pub(crate) addresses: Option<Id>,
    pub(crate) address_count: u16,
    /// Addresses formed from prefixes, link-local aside.
    pub(crate) formed: u16,
    /// The Default Router List and the Prefix List, and their sizes.
    pub(crate) routers: Option<Id>,
    pub(crate) router_count: u16,
    pub(crate) prefixes: Option<Id>,
    pub(crate) prefix_count: u16,
    /// `LinkMTU`, `CurHopLimit`, `BaseReachableTime`, `ReachableTime` and
    /// `RetransTimer` (RFC 4861 6.3.2).
    pub(crate) mtu: u16,
    pub(crate) hop_limit: u8,
    pub(crate) base_reachable_ms: u64,
    pub(crate) reachable_ms: u64,
    /// When `ReachableTime` is drawn again (RFC 4861 6.3.4: "at least once
    /// every few hours").
    pub(crate) redraw_at: u64,
    pub(crate) retrans_ms: u64,
    /// Router Solicitations sent, and when the next is due; `None` once
    /// they have stopped (RFC 4861 6.3.7).
    pub(crate) solicitations: u8,
    pub(crate) solicit_at: Option<u64>,
    pub(crate) heard: Heard,
    /// The M and O flags of the last Router Advertisement (RFC 4861 4.2).
    pub(crate) managed: bool,
    pub(crate) other: bool,
    /// The room owed work waits for: a timer due at `now`, or the rest of
    /// `advert`. `Need::NOTHING` when nothing waits.
    pub(crate) stall: Need,
    /// A Router Advertisement whose options wait for room.
    pub(crate) advert: Option<Advert<M::Packet>>,
}

/// The rows the link answers a timer of, and what it holds.
pub enum Kind {
    Neighbor,
    Arp,
    Destination,
    Address,
    Delayed,
    Other,
}

impl<M: Memory> Link<M> {
    /// A link on the caller's memory, at moment zero, starting its
    /// link-local address (RFC 4862 5.3) and its Router Solicitations (RFC
    /// 4861 6.3.7). `None` when the configuration is not
    /// [valid](Config::valid) or the memory is not as [`Memory`] says.
    pub fn new(config: Config, pools: Pools<M>) -> Option<Self> {
        if !config.valid() {
            return None;
        }
        let down_size = pools.down.as_ref().len();
        let up_size = pools.up.as_ref().len();
        let queue = usize::from(config.queue_packets_max);
        if down_size <= queue || up_size < 4 || up_size < queue {
            return None;
        }
        let mut random = Stream::new(config.seed);
        let keys = [
            random.random_u64(),
            random.random_u64(),
            random.random_u64(),
            random.random_u64(),
        ];
        let Some(store) = Table::new(pools.rows, pools.buckets, pools.timers, keys) else {
            return None;
        };
        let mut link = Self {
            config,
            now: 0,
            table: store,
            packets: pools.packets,
            random,
            ipv4: None,
            ipv6: Ipv6::Enabled,
            down_places: pools.down,
            down: Ring::EMPTY,
            up_places: pools.up,
            up: Ring::EMPTY,
            addresses: None,
            address_count: 0,
            formed: 0,
            routers: None,
            router_count: 0,
            prefixes: None,
            prefix_count: 0,
            mtu: config.mtu(),
            hop_limit: config.hop_limit,
            base_reachable_ms: 30_000,
            reachable_ms: 30_000,
            redraw_at: 7_200_000,
            retrans_ms: 1000,
            solicitations: 0,
            solicit_at: None,
            heard: Heard::Nothing,
            managed: false,
            other: false,
            stall: Need::NOTHING,
            advert: None,
        };
        link.reachable_ms = link.draw_reachable(30_000);
        link.solicit_at = Some(link.random.random_below(1001));
        link.start_link_local();
        Some(link)
    }

    /// Gives the station `address` as one of its own IPv4 addresses: it
    /// answers ARP requests for it and sends from it (RFC 826). `false`
    /// when there is no row for it.
    pub fn add_ipv4(&mut self, address: u32) -> bool {
        if self.table.find(crate::table::Key::Own4(address)).is_some() {
            return true;
        }
        if self.table.add_keyed(Body::Own4(address)).is_none() {
            return false;
        }
        if self.ipv4.is_none() {
            self.ipv4 = Some(address);
        }
        true
    }

    /// The moment the link was last brought to.
    #[must_use]
    pub const fn now(&self) -> u64 {
        self.now
    }

    /// `LinkMTU` (RFC 4861 6.3.2, 6.3.4; RFC 2464 2).
    #[must_use]
    pub const fn mtu(&self) -> u16 {
        self.mtu
    }

    /// `CurHopLimit` (RFC 4861 6.3.2, 6.3.4).
    #[must_use]
    pub const fn hop_limit(&self) -> u8 {
        self.hop_limit
    }

    /// `ReachableTime` and `RetransTimer`, in milliseconds (RFC 4861 6.3.2).
    #[must_use]
    pub const fn neighbor_timers(&self) -> (u64, u64) {
        (self.reachable_ms, self.retrans_ms)
    }

    /// The Managed and Other flags of the last Router Advertisement (RFC
    /// 4861 4.2).
    #[must_use]
    pub const fn configuration_flags(&self) -> (bool, bool) {
        (self.managed, self.other)
    }

    /// Whether IPv6 runs on the interface (RFC 4862 5.4.5).
    #[must_use]
    pub const fn ipv6_enabled(&self) -> bool {
        matches!(self.ipv6, Ipv6::Enabled)
    }

    /// A value drawn from `0..=bound`.
    pub(crate) fn draw(&mut self, bound: u64) -> u64 {
        self.random.random_below(bound.saturating_add(1))
    }

    /// `ReachableTime`: "a uniformly distributed random value between
    /// `MIN_RANDOM_FACTOR` and `MAX_RANDOM_FACTOR` times `BaseReachableTime`"
    /// (RFC 4861 6.3.2).
    pub(crate) fn draw_reachable(&mut self, base: u64) -> u64 {
        let low = base.div_ceil(2);
        let high = base / 2 * 3 + base % 2;
        low + self.draw(high - low)
    }

    fn down_free(&self) -> usize {
        self.down_size() - self.down.len
    }

    fn down_size(&self) -> usize {
        self.down_places.as_ref().len()
    }

    fn up_free(&self) -> usize {
        self.up_places.as_ref().len() - self.up.len
    }

    /// Whether the rings have the places `need` names free.
    #[inline]
    pub(crate) fn fits(&self, need: Need) -> bool {
        self.down_free() >= need.down && self.up_free() >= need.up
    }

    /// Whether no owed work waits for room it does not have.
    #[inline]
    fn unstalled(&self) -> bool {
        self.fits(self.stall)
    }

    /// The places a request from IP may fill above: its address reports
    /// (two for an address installed at once), or an Address Unreachable
    /// report for each packet waiting for a neighbor it says is failing.
    #[inline]
    fn request_up(&self) -> usize {
        let queue = usize::from(self.config.queue_packets_max);
        if queue > 2 { queue } else { 2 }
    }

    /// Whether the link has room for a received frame: nothing owed waits,
    /// there are rows for a table entry, places for its answer and the
    /// packets it may release, and a place for IP. A Router
    /// Advertisement's options ask for their own room as they are read.
    #[must_use]
    #[inline]
    pub fn frame_room(&self) -> bool {
        self.unstalled()
            && self.table.free() > FRAME_ROWS
            && self.down_free() > usize::from(self.config.queue_packets_max)
            && self.up_free() > 0
    }

    /// Whether the link has room for a request from IP.
    #[must_use]
    #[inline]
    pub fn request_room(&self) -> bool {
        self.unstalled()
            && self.table.free() > REQUEST_ROWS
            && self.down_free() > usize::from(self.config.queue_packets_max)
            && self.up_free() >= self.request_up()
    }

    /// A packet of `len` octets from the pool for a frame the link makes.
    pub(crate) fn packet(&mut self, len: usize) -> Option<M::Packet> {
        self.packets.take(len)
    }

    /// Owes the wire a frame from the station to `dst` carrying `data` of
    /// `ether_type`. The work that sends it was run only with a place for
    /// it ([`Need`]).
    pub(crate) fn send(&mut self, dst: Mac, ether_type: u16, data: M::Packet) {
        let src = self.config.mac;
        self.send_from(dst, src, ether_type, data);
    }

    /// Owes the wire a frame from `src` to `dst` carrying `data` of
    /// `ether_type`, as [`Link::send`] does.
    pub(crate) fn send_from(&mut self, dst: Mac, src: Mac, ether_type: u16, data: M::Packet) {
        let frame = fictionet_interface_frames::Frame {
            dst,
            src,
            tag: None,
            payload: Payload::Typed { ether_type, data },
        };
        let _ = push(self.down_places.as_mut(), &mut self.down, frame);
    }

    /// Owes IP an item. The work that gives it was run only with a place
    /// for it ([`Need`]).
    pub(crate) fn give_up(&mut self, item: ToIp<M>) {
        let _ = push(self.up_places.as_mut(), &mut self.up, item);
    }

    /// Takes the body out of the row `id`, leaving a placeholder.
    pub(crate) fn take_body(&mut self, id: Id) -> Option<Body<M::Packet>> {
        match self.table.get_mut(id) {
            Some(row) => Some(core::mem::replace(&mut row.body, Body::Own4(0))),
            None => None,
        }
    }

    pub(crate) fn kind(&self, id: Id) -> Kind {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Neighbor(_) => Kind::Neighbor,
                Body::Arp(_) => Kind::Arp,
                Body::Destination(_) => Kind::Destination,
                Body::Address(_) => Kind::Address,
                Body::Delayed(_) => Kind::Delayed,
                _ => Kind::Other,
            },
            None => Kind::Other,
        }
    }

    /// The places the timer of row `id` may fill.
    fn timer_need(&self, id: Id) -> Need {
        match self.kind(id) {
            Kind::Neighbor => self.neighbor_need(id),
            Kind::Arp | Kind::Delayed => Need::FRAME,
            Kind::Address => self.address_need(id),
            Kind::Destination | Kind::Other => Need::NOTHING,
        }
    }

    /// Runs the timer of row `id`.
    fn fire(&mut self, id: Id) {
        match self.kind(id) {
            Kind::Neighbor => self.neighbor_timer(id),
            Kind::Arp => self.arp_timer(id),
            Kind::Destination => self.destination_timer(id),
            Kind::Address => self.address_timer(id),
            Kind::Delayed => self.delayed_timer(id),
            Kind::Other => {}
        }
    }

    /// Moves the clock to `at`, never back.
    const fn reach(&mut self, at: u64) {
        if at > self.now {
            self.now = at;
        }
    }

    /// The next timer due by `now`: a Router Solicitation, or the first
    /// row's, whichever is earlier (the solicitation first at one moment).
    fn next_work(&self, now: u64) -> Work {
        let pending = self.table.first();
        let solicit = self.solicit_at;
        if let Some(at) = solicit
            && at <= now
        {
            let first = match pending {
                Some((due, _)) => at <= due,
                None => true,
            };
            if first {
                return Work::Solicit(at);
            }
        }
        match pending {
            Some((due, id)) => {
                if due <= now {
                    Work::Timer(due, id)
                } else {
                    Work::Done
                }
            }
            None => Work::Done,
        }
    }

    /// The places `work` may fill.
    fn work_need(&self, work: Work) -> Need {
        match work {
            Work::Solicit(_) => Need::FRAME,
            Work::Timer(_, id) => self.timer_need(id),
            Work::Done => Need::NOTHING,
        }
    }

    /// Runs `work`, due now.
    fn run(&mut self, work: Work, now: u64) {
        match work {
            Work::Solicit(_) => self.solicit_router(),
            Work::Timer(_, id) => {
                let _ = self.table.due(now);
                self.fire(id);
            }
            Work::Done => {}
        }
    }

    /// Runs every timer due by `now` at its own moment, in order, while
    /// the rings have room for what it may make. A timer without room
    /// stays due, the clock at its moment, and the link stalls until a
    /// neighbor pulls. Whether one ran.
    fn run_due(&mut self, now: u64) -> bool {
        let mut ran = false;
        loop {
            self.table.settle();
            let work = self.next_work(now);
            let at = match work {
                Work::Solicit(at) => at,
                Work::Timer(due, _) => due,
                Work::Done => return ran,
            };
            self.reach(at);
            let need = self.work_need(work);
            if !self.fits(need) {
                self.stall = need;
                return ran;
            }
            self.run(work, now);
            ran = true;
        }
    }

    /// Whether no timer is due by `now` and `ReachableTime` need not be
    /// drawn again: the clock alone moves.
    #[inline]
    fn idle_until(&self, now: u64) -> bool {
        let timer = match self.table.next() {
            Some(due) => due > now,
            None => true,
        };
        let solicit = match self.solicit_at {
            Some(due) => due > now,
            None => true,
        };
        timer && solicit && now < self.redraw_at
    }

    /// Brings the link to `now`: the owed work that stalled first, then
    /// every timer due by then at its own moment, in order. The link
    /// stops at work it has no room for. Whether work ran.
    #[allow(
        clippy::inline_always,
        reason = "Measured: as a call, every step pays for the stall check and the idle test (536 against 554 instructions per received IPv4 frame)."
    )]
    #[inline(always)]
    fn advance(&mut self, now: u64) -> bool {
        let stall = self.stall;
        if !stall.any() {
            if self.idle_until(now) {
                self.reach(now);
                return false;
            }
            return self.advance_timers(now, false);
        }
        self.resume(stall, now)
    }

    /// Resumes the owed work that stalled, once the rings have the room
    /// `need` names: the rest of a Router Advertisement now, a timer with
    /// the timers. Whether work ran.
    fn resume(&mut self, need: Need, now: u64) -> bool {
        if !self.fits(need) {
            return false;
        }
        self.stall = Need::NOTHING;
        let resumed = self.resume_advert();
        if self.stalled() {
            return resumed;
        }
        self.advance_timers(now, resumed)
    }

    /// Runs the timers due by `now` and brings the clock there, unless one
    /// stalls. Whether work ran, `ran` included.
    fn advance_timers(&mut self, now: u64, ran: bool) -> bool {
        if self.idle_until(now) {
            self.reach(now);
            return ran;
        }
        let fired = self.run_due(now);
        if self.stalled() {
            return ran | fired;
        }
        self.reach(now);
        if self.now >= self.redraw_at {
            self.reachable_ms = self.draw_reachable(self.base_reachable_ms);
            self.redraw_at = self.now.saturating_add(7_200_000);
        }
        ran | fired
    }

    /// Whether owed work waits for room.
    const fn stalled(&self) -> bool {
        self.stall.any()
    }

    /// The interface's view of an address, for checking received Neighbor
    /// Discovery (RFC 4861 7.1.1, 8.1).
    pub(crate) const fn view(&self) -> View<'_, M> {
        View { link: self }
    }

    /// What IP asked for.
    fn request(&mut self, request: FromIp<M>) {
        match request {
            packets::FromIp::Send(frame) => self.send_ip(frame),
            packets::FromIp::Confirm(advice) => self.confirm(advice.neighbor),
            packets::FromIp::Address(change) => self.change_address(change),
            packets::FromIp::Problem(advice) => self.delivery_problem(advice.neighbor),
            packets::FromIp::Membership(change) => self.membership(change),
        }
    }
}

/// The interface as the Neighbor Discovery codec asks about it.
pub struct View<'a, M: Memory> {
    link: &'a Link<M>,
}

impl<M: Memory> ndp::ReceiverView for View<'_, M> {
    fn role(&self) -> ndp::Role {
        ndp::Role::Host
    }
    fn valid(&self, target: u128) -> bool {
        self.link.assigned(target)
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, target: u128) -> bool {
        self.link.tentative(target)
    }
    fn first_hop(&self, destination: u128) -> Option<u128> {
        self.link.first_hop(destination)
    }
    fn configured_mtu(&self) -> Option<u32> {
        match self.link.config.mtu_max {
            Some(mtu) => Some(u32::from(mtu)),
            None => None,
        }
    }
}

impl<M: Memory> SM<Up<Frame<M>>> for Link<M> {
    fn step<I: Source<Up<Frame<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now.0);
        while self.frame_room() {
            let Some(Up(frame)) = inputs.next() else {
                break;
            };
            self.receive(frame);
            did = true;
        }
        self.table.settle();
        if did { Some(now) } else { self.wake() }
    }
}

impl<M: Memory> SM<Down<FromIp<M>>> for Link<M> {
    fn step<I: Source<Down<FromIp<M>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.advance(now.0);
        while self.request_room() {
            let Some(Down(request)) = inputs.next() else {
                break;
            };
            self.request(request);
            did = true;
        }
        self.table.settle();
        if did { Some(now) } else { self.wake() }
    }
}

/// Downward: the oldest frame owed, as the wire pulls it.
impl<M: Memory> Source<Down<Frame<M>>> for Link<M> {
    fn next(&mut self) -> Option<Down<Frame<M>>> {
        match pop(self.down_places.as_mut(), &mut self.down) {
            Some(frame) => Some(Down(frame)),
            None => None,
        }
    }
}

/// Upward: the oldest item owed to IP, as IP pulls it.
impl<M: Memory> Source<Up<ToIp<M>>> for Link<M> {
    fn next(&mut self) -> Option<Up<ToIp<M>>> {
        match pop(self.up_places.as_mut(), &mut self.up) {
            Some(item) => Some(Up(item)),
            None => None,
        }
    }
}

impl<M: Memory> Holds<Down<Frame<M>>> for Link<M> {
    fn holds(&self) -> bool {
        self.down.len > 0
    }
}

impl<M: Memory> Holds<Up<ToIp<M>>> for Link<M> {
    fn holds(&self) -> bool {
        self.up.len > 0
    }
}

impl<M: Memory> Room<Up<Frame<M>>> for Link<M> {
    fn room(&self) -> bool {
        self.frame_room()
    }
}

impl<M: Memory> Room<Down<FromIp<M>>> for Link<M> {
    fn room(&self) -> bool {
        self.request_room()
    }
}

/// While owed work waits for room, the link wakes only once a neighbor has
/// pulled enough: at the moment it stalled, which has passed.
impl<M: Memory> Wake for Link<M> {
    #[inline]
    fn wake(&self) -> Option<Time> {
        let stall = self.stall;
        if stall.any() {
            if self.fits(stall) {
                return Some(Time(self.now));
            }
            return None;
        }
        let pending = match self.table.next() {
            Some(due) => Some(Time(due)),
            None => None,
        };
        let solicit = match self.solicit_at {
            Some(due) => Some(Time(due)),
            None => None,
        };
        Time::earliest(pending, solicit)
    }
}

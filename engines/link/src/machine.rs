//! The link as a machine: what it holds, how it is built, its timers, and
//! its four sides.

use fictionet_core::pool::{Id, Packet, Packets, Slot};
use fictionet_core::{Down, Holds, Room, SM, Source, Stream, Time, Up, Wake};
use fictionet_interface_frames::{Frame, Payload};
use fictionet_proto_link::ndp;

use crate::rows::{Body, Queue, Row};
use crate::setup::{Config, Mac};
use crate::table::{Table, Timer};
use crate::{FromIp, ToIp};

/// Rows a received frame may need beyond the reserve: a table entry and a
/// frame in answer.
const FRAME_ROWS: usize = 2;
/// Rows a request from IP may need beyond the reserve: a table entry, the
/// packet waiting in it, and a solicitation; or an address and its report.
const REQUEST_ROWS: usize = 4;

/// Whether IPv6 runs on the interface (RFC 4862 5.4.5: "IP operation on
/// the interface SHOULD be disabled" when a hardware-derived link-local
/// address is a duplicate).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ipv6 {
    Enabled,
    Disabled,
}

/// Whether a Router Advertisement has been heard (RFC 4861 6.3.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heard {
    Nothing,
    Advertisement,
}

/// The Ethernet link of one host interface.
///
/// - `P`: a packet, a handle into the network's packet pool.
/// - `K`: the packet pool, as the link takes the packets it makes from it.
/// - `R`: the rows: the slots of the caller's memory, `[Row::slot(); n]`
///   or a slice of them. Neighbors, ARP entries, the station's addresses,
///   routers, prefixes, waiting packets and the items waiting to go up or
///   down each take one.
/// - `X`: the index's buckets, `[None; m]`, a power of two of them and at
///   least one per row.
/// - `T`: the timer heap, `[None; t]`, at least two per row.
pub struct Link<P, K, R, X, T> {
    pub(crate) config: Config,
    pub(crate) now: u64,
    pub(crate) table: Table<P, R, X, T>,
    pub(crate) packets: K,
    pub(crate) random: Stream,
    /// The station's first IPv4 address, the sender of its polls.
    pub(crate) ipv4: Option<u32>,
    pub(crate) ipv6: Ipv6,
    pub(crate) down: Queue,
    pub(crate) up: Queue,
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

impl<P, K, R, X, T> Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    /// A link on the caller's memory, with its packets from `packets`, at
    /// moment zero, starting its link-local address (RFC 4862 5.3) and its
    /// Router Solicitations (RFC 4861 6.3.7). `None` when the configuration
    /// is not [valid](Config::valid) or the memory is not as [`Link`]
    /// describes.
    pub fn new(config: Config, slots: R, buckets: X, timers: T, packets: K) -> Option<Self> {
        if !config.valid() {
            return None;
        }
        let mut random = Stream::new(config.seed);
        let keys = [
            random.random_u64(),
            random.random_u64(),
            random.random_u64(),
            random.random_u64(),
        ];
        let Some(store) = Table::new(slots, buckets, timers, keys) else {
            return None;
        };
        let mut link = Self {
            config,
            now: 0,
            table: store,
            packets,
            random,
            ipv4: None,
            ipv6: Ipv6::Enabled,
            down: Queue::EMPTY,
            up: Queue::EMPTY,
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

    /// Rows kept for reports to IP: two for each address, and two more.
    pub(crate) const fn reserve(&self) -> usize {
        2 * self.address_count as usize + 2
    }

    /// Whether the link has room for a received frame.
    #[must_use]
    pub const fn frame_room(&self) -> bool {
        self.table.free() > self.reserve() + FRAME_ROWS
    }

    /// Whether the link has room for a request from IP.
    #[must_use]
    pub const fn request_room(&self) -> bool {
        self.table.free() > self.reserve() + REQUEST_ROWS
    }

    /// A frame from the station to `dst` carrying `data` of `ether_type`.
    pub(crate) const fn frame(&self, dst: Mac, ether_type: u16, data: P) -> Frame<P> {
        Frame {
            dst,
            src: self.config.mac,
            tag: None,
            payload: Payload::Typed { ether_type, data },
        }
    }

    /// A packet of `len` octets from the pool, when there is a row to send
    /// it in.
    pub(crate) fn packet(&mut self, len: usize) -> Option<P> {
        if self.table.free() <= self.reserve() {
            return None;
        }
        self.packets.take(len)
    }

    fn push(&mut self, queue: Queue, body: Body<P>) -> Queue {
        let Some(id) = self.table.add(body) else {
            return queue;
        };
        self.append(queue, id)
    }

    /// Puts row `id` at the tail of `queue`.
    pub(crate) fn append(&mut self, mut queue: Queue, id: Id) -> Queue {
        if let Some(row) = self.table.get_mut(id) {
            row.chain = None;
        }
        match queue.tail {
            Some(tail) => {
                if let Some(row) = self.table.get_mut(tail) {
                    row.chain = Some(id);
                }
            }
            None => queue.head = Some(id),
        }
        queue.tail = Some(id);
        queue.len += 1;
        queue
    }

    /// Takes the head row of `queue` out of it.
    pub(crate) fn shift(&self, mut queue: Queue) -> (Queue, Option<Id>) {
        let Some(head) = queue.head else {
            return (queue, None);
        };
        queue.head = match self.table.get(head) {
            Some(row) => row.chain,
            None => None,
        };
        if queue.head.is_none() {
            queue.tail = None;
        }
        queue.len -= 1;
        (queue, Some(head))
    }

    /// Sends a frame, when there is a row for it.
    pub(crate) fn send(&mut self, frame: Frame<P>) {
        if self.table.free() > self.reserve() {
            self.down = self.push(self.down, Body::Down(Down(frame)));
        }
    }

    /// Hands IP an item. A report may use the reserve.
    pub(crate) fn give_up(&mut self, item: ToIp<P>) {
        let reserved = match &item {
            ToIp::Address(_) | ToIp::Parameters(_) => 0,
            ToIp::Packet(_) | ToIp::Unreachable(_) => self.reserve(),
        };
        if self.table.free() > reserved {
            self.up = self.push(self.up, Body::Up(Up(item)));
        }
    }

    /// Turns the row `id` into `body` and puts it at the tail of the
    /// queue going down.
    pub(crate) fn send_row(&mut self, id: Id, body: Body<P>) {
        if let Some(row) = self.table.get_mut(id) {
            row.body = body;
        }
        self.down = self.append(self.down, id);
    }

    /// Turns the row `id` into `body` and puts it at the tail of the
    /// queue going up.
    pub(crate) fn give_row(&mut self, id: Id, body: Body<P>) {
        if let Some(row) = self.table.get_mut(id) {
            row.body = body;
        }
        self.up = self.append(self.up, id);
    }

    /// Takes the body out of the row `id`, leaving a placeholder.
    pub(crate) fn take_body(&mut self, id: Id) -> Option<Body<P>> {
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

    /// Brings the link to `now`: every timer due by then runs at its own
    /// moment, in order. Whether one ran.
    fn advance(&mut self, now: u64) -> bool {
        let mut ran = false;
        loop {
            let pending = self.table.next();
            let solicit = match self.solicit_at {
                Some(at) => {
                    at <= now
                        && match pending {
                            Some(due) => at <= due,
                            None => true,
                        }
                }
                None => false,
            };
            if solicit {
                if let Some(at) = self.solicit_at {
                    self.reach(at);
                }
                self.solicit_router();
                ran = true;
                continue;
            }
            let Some((due, id)) = self.table.due(now) else {
                break;
            };
            self.reach(due);
            self.fire(id);
            self.table.settle();
            ran = true;
        }
        self.reach(now);
        if self.now >= self.redraw_at {
            self.reachable_ms = self.draw_reachable(self.base_reachable_ms);
            self.redraw_at = self.now.saturating_add(7_200_000);
        }
        ran
    }

    /// The interface's view of an address, for checking received Neighbor
    /// Discovery (RFC 4861 7.1.1, 8.1).
    pub(crate) const fn view(&self) -> View<'_, P, K, R, X, T> {
        View { link: self }
    }
}

/// The interface as the Neighbor Discovery codec asks about it.
pub struct View<'a, P, K, R, X, T> {
    link: &'a Link<P, K, R, X, T>,
}

impl<P, K, R, X, T> ndp::ReceiverView for View<'_, P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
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

impl<P, K, R, X, T> SM<Up<Frame<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn step<I: Source<Up<Frame<P>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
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

impl<P, K, R, X, T> SM<Down<FromIp<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn step<I: Source<Down<FromIp<P>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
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

impl<P, K, R, X, T> Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    /// What IP asked for.
    fn request(&mut self, request: FromIp<P>) {
        match request {
            FromIp::Send(frame) => self.send_ip(frame),
            FromIp::Confirm(advice) => self.confirm(advice.neighbor),
            FromIp::Address(change) => self.change_address(change),
            FromIp::Problem(advice) => self.delivery_problem(advice.neighbor),
            FromIp::Membership(change) => self.membership(change),
        }
    }

    /// The row at the head of `queue`, read in place.
    fn head(&self, queue: Queue) -> Option<&Body<P>> {
        let Some(head) = queue.head else {
            return None;
        };
        match self.table.get(head) {
            Some(row) => Some(&row.body),
            None => None,
        }
    }

    fn next_down(&mut self) -> Option<Down<Frame<P>>> {
        let (queue, head) = self.shift(self.down);
        self.down = queue;
        let Some(id) = head else {
            return None;
        };
        let taken = match self.table.remove(id) {
            Some(Body::Down(frame)) => Some(frame),
            _ => None,
        };
        self.table.settle();
        taken
    }

    fn next_up(&mut self) -> Option<Up<ToIp<P>>> {
        let (queue, head) = self.shift(self.up);
        self.up = queue;
        let Some(id) = head else {
            return None;
        };
        let taken = match self.table.remove(id) {
            Some(Body::Up(item)) => Some(item),
            _ => None,
        };
        self.table.settle();
        taken
    }
}

impl<P, K, R, X, T> Source<Down<Frame<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn next(&mut self) -> Option<Down<Frame<P>>> {
        self.next_down()
    }

    fn front(&self) -> Option<&Down<Frame<P>>> {
        match self.head(self.down) {
            Some(Body::Down(frame)) => Some(frame),
            _ => None,
        }
    }

    fn discard(&mut self) {
        let _ = self.next_down();
    }
}

impl<P, K, R, X, T> Source<Up<ToIp<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn next(&mut self) -> Option<Up<ToIp<P>>> {
        self.next_up()
    }

    fn front(&self) -> Option<&Up<ToIp<P>>> {
        match self.head(self.up) {
            Some(Body::Up(item)) => Some(item),
            _ => None,
        }
    }

    fn discard(&mut self) {
        let _ = self.next_up();
    }
}

impl<P, K, R, X, T> Holds<Down<Frame<P>>> for Link<P, K, R, X, T> {
    fn holds(&self) -> bool {
        self.down.len > 0
    }
}

impl<P, K, R, X, T> Holds<Up<ToIp<P>>> for Link<P, K, R, X, T> {
    fn holds(&self) -> bool {
        self.up.len > 0
    }
}

impl<P, K, R, X, T> Room<Up<Frame<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn room(&self) -> bool {
        self.frame_room()
    }
}

impl<P, K, R, X, T> Room<Down<FromIp<P>>> for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn room(&self) -> bool {
        self.request_room()
    }
}

impl<P, K, R, X, T> Wake for Link<P, K, R, X, T>
where
    P: Packet,
    K: Packets<Packet = P>,
    R: AsRef<[Slot<Row<P>>]> + AsMut<[Slot<Row<P>>]>,
    X: AsRef<[Option<Id>]> + AsMut<[Option<Id>]>,
    T: AsRef<[Option<Timer>]> + AsMut<[Option<Timer>]>,
{
    fn wake(&self) -> Option<Time> {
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

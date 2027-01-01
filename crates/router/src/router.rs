//! The router: its public calls, and a packet's way through it.

use fictionet_core::layer::{Arrival, Layer, Sending, Takes};
use fictionet_core::{Address, Cidr};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Frame, IpInput, LinkCast, ToIp, UnreachableReason};
use fictionet_layer_ip::Limit;
use fictionet_net::Route;
use fictionet_net::phy::Device;
use fictionet_net::time::Instant;

use crate::cuts;
use crate::flows::Flow;
use crate::header;
use crate::interface::Port;
use crate::memory::{Held, Slot};
use crate::message::{self, Neighbor, Report};
use crate::order::RouteIndex;
use crate::queue::{Place, Queue};
use crate::room::Room;
use crate::table::{self, End, Fate, Table};
use crate::view::Packet;
use crate::{Counts, Error, Hop, Origin, Refusal, Rule};

mod builder;

pub use builder::Builder;

/// A router between networks. The [page of the crate](crate) has whole programs.
///
/// Call [`poll`](Self::poll) with the present time when a device has a packet, and at the
/// time that [`poll_at`](Self::poll_at) names. The router keeps its devices, so you hand
/// them in once, inside the [`Port`]s.
///
/// # Memory
///
/// `Ports`, `Routes` and `Slots` are arrays, `&mut` slices or `Vec`s of [`Port`], of
/// `(port number, Route)` and of [`Slot`]. The router allocates nothing itself.
///
/// A slot holds one packet. One is always in use for the packet the router works on. In the
/// others packets wait: while the router asks for the hardware address of the next
/// machine, or while a device can take no more. Two are the least, and 64 are a good
/// start for a few networks. When all are taken, a new packet takes the place of an old
/// one, and [`Counts::full`] grows.
///
/// # Sockets on the router
///
/// A router is itself a [`Device`], for a `Net` that makes the router a computer with
/// sockets: see [`attach`](Self::attach).
pub struct Router<Ports, Routes, Slots, R = ()> {
    pub(crate) table: Table<Ports, Routes>,
    pub(crate) queue: Queue<Slots>,
    pub(crate) rule: R,
    /// Whether the slot at hand is lent to the `Net` to write a packet in.
    pub(crate) is_lent: bool,
    /// The slot of the packet the `Net` reads, if it reads one.
    pub(crate) read_by_net: Option<usize>,
}

impl<Ports: Clone, Routes: Clone, Slots: Clone, R: Clone> Clone
    for Router<Ports, Routes, Slots, R>
{
    fn clone(&self) -> Self {
        Self {
            table: self.table.clone(),
            queue: self.queue.clone(),
            rule: self.rule.clone(),
            is_lent: self.is_lent,
            read_by_net: self.read_by_net,
        }
    }
}

impl<Ports, Routes, Slots, R> core::fmt::Debug for Router<Ports, Routes, Slots, R> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Router").finish_non_exhaustive()
    }
}

/// A [`Router`] whose ports, routes and slots are `Vec`s, so their number is chosen when
/// the program runs. `D` is the type of its devices, `R` its [`Rule`].
#[cfg(feature = "alloc")]
pub type OwnedRouter<D, R = (), const MTU: usize = 1500> = Router<
    alloc::vec::Vec<Port<D>>,
    alloc::vec::Vec<(usize, Route)>,
    alloc::vec::Vec<Slot<MTU>>,
    R,
>;

/// The last millisecond an [`Instant`] can say.
const LAST_MS: u64 = (i64::MAX / 1000) as u64;

/// What came in with a frame.
enum Came {
    /// The device has no frame.
    NoFrame,
    /// Nothing for the router to pass on.
    Nothing,
    /// A packet whose header is wrong.
    Malformed,
    /// A packet, now at hand. The link may have brought it to many machines.
    Packet { is_for_one: bool },
}

/// When a packet may be sent.
enum Turn {
    Now,
    /// After those that wait, some of which may be able to go.
    AfterOthers,
    /// In the next round over those that wait.
    Later,
}

/// How far a packet got.
enum Sent {
    /// It went, or never will.
    Ended(End),
    /// Its next hop's hardware address is not known yet.
    Waits,
    /// A fresh neighbor lookup is needed before it waits.
    Ask,
    /// The device takes no frame now.
    Blocked,
}

/// Whether each port in use takes packets of at most `len` octets.
const fn all_fit<D>(ports: &[Port<D>], len: usize) -> bool {
    let mut at = 0;
    while at < ports.len() {
        if !fits(&ports[at], len) {
            return false;
        }
        at += 1;
    }
    true
}

const fn fits<D>(port: &Port<D>, len: usize) -> bool {
    match &port.used {
        Some(used) => used.device_mtu() <= len,
        None => true,
    }
}

/// What becomes of a packet that a rule refused.
const fn refused(refusal: Refusal) -> Fate {
    match refusal {
        Refusal::Drop => Fate::Drop(End::Refused),
        Refusal::Reject => Fate::Tell(End::Refused, Report::Refused),
    }
}

impl<Ports, Routes, Slots, R, D, const MTU: usize> Router<Ports, Routes, Slots, R>
where
    Ports: Room<Item = Port<D>>,
    Routes: Room<Item = (usize, Route)>,
    Slots: Room<Item = Slot<MTU>>,
    R: Rule,
    D: Device,
{
    /// The router of [`Builder::build`], whose page has the errors.
    fn new(ports: Ports, routes: Routes, rule: R, slots: Slots) -> Result<Self, Error> {
        table::are_sound(routes.all(), ports.all().len())?;
        if slots.all().len() < 2 || !all_fit(ports.all(), MTU) {
            return Err(Error::Slots);
        }
        let mut built = Table {
            ports,
            routes,
            index: RouteIndex::EMPTY,
            now: Instant::from_micros(0),
            expiry: i64::MAX,
            has_net: false,
            waiting: 0,
            limit: Limit::new(),
            identification: 0,
        };
        built.prepare_routes();
        built.find_expiry();
        Ok(Self {
            table: built,
            queue: Queue::new(slots),
            rule,
            is_lent: false,
            read_by_net: None,
        })
    }

    /// Takes the packets that have arrived at every port and sends them on.
    ///
    /// `now` is the present time of any clock that starts when you like and never goes back.
    /// One call takes at most as many packets of a port as there are slots, so that a busy
    /// network can't hold up the others. [`poll_at`](Self::poll_at) then says to call again at
    /// once.
    pub fn poll(&mut self, now: Instant) {
        self.is_lent = false;
        self.free_read();
        self.advance(now);
        let ports = self.table.ports.all().len();
        let mut port = 0;
        while port < ports {
            self.run_timers(port);
            port += 1;
        }
        let mut port = 0;
        while port < ports {
            self.take_all(port);
            port += 1;
        }
        let mut port = 0;
        while port < ports {
            self.serve(port);
            port += 1;
        }
    }

    /// When to call [`poll`](Self::poll) again if no packet arrives before: `now` when there is
    /// more to do at once, `None` when there is nothing to wait for but a packet.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// let now = Instant::from_millis(20);
    /// router.poll(now);
    /// let sleep_until = router.poll_at(now);
    /// assert!(sleep_until.is_none_or(|t| t >= now));
    /// # Ok(())
    /// # }
    /// ```
    #[must_use]
    pub fn poll_at(&self, now: Instant) -> Option<Instant> {
        let ports = self.table.ports.all();
        let mut earliest = u64::MAX;
        let mut at = 0;
        while at < ports.len() {
            if let Some(used) = &ports[at].used {
                earliest = earliest.min(used.next_poll());
            }
            at += 1;
        }
        if earliest > LAST_MS {
            return None;
        }
        if earliest <= fictionet_core::micros_to_ms(now.total_micros()) {
            return Some(now);
        }
        Some(Instant::from_millis(earliest as i64))
    }

    /// Puts a new port in the place of an old one, for a network that comes or goes while the
    /// router runs. [`Port::UNUSED`] takes a port away and drops its device.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// // A machine starts: it gets the free port 2.
    /// router.set_port(2, port([10, 0, 3, 1])?)?;
    /// // It stops.
    /// router.set_port(2, Port::UNUSED)?;
    /// assert!(router.device_mut(2).is_none());
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// The number of ports is fixed by the list given to [`builder`](Router::builder), so put as
    /// many [`Port::UNUSED`] there as you may need. Packets that came in at the old port or were
    /// to leave by it are dropped.
    ///
    /// # Errors
    ///
    /// - [`Error::NoPort`]: the list has no place with that number.
    /// - [`Error::Slots`]: the new device has larger packets than a slot has room for.
    pub fn set_port(&mut self, port: usize, new: Port<D>) -> Result<(), Error> {
        if port >= self.table.ports.all().len() {
            return Err(Error::NoPort);
        }
        if !fits(&new, MTU) {
            return Err(Error::Slots);
        }
        self.empty(port);
        self.table.ports.all_mut()[port] = new;
        self.drop_changed();
        Ok(())
    }

    /// Replaces the router's addresses on a port, and with them the networks that are there.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// let address = Cidr::new(Address::V4([10, 0, 7, 1]), 24)?;
    /// router.set_ip_addrs(0, &[address])?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// - [`Error::NoPort`]: no port in use has that number.
    /// - [`Error::Address`]: an address is not one that a router can have, or there are more
    ///   than four IPv4 or four IPv6 addresses.
    pub fn set_ip_addrs(&mut self, port: usize, ip_addrs: &[Cidr]) -> Result<(), Error> {
        let now = self.table.now_ms();
        let Some(used) = self.table.port_mut(port) else {
            return Err(Error::NoPort);
        };
        if !used.set_ip_addrs(now, ip_addrs) {
            return Err(Error::Address);
        }
        self.drop_changed();
        Ok(())
    }

    /// Replaces all routes. Each stands with the number of the port it leaves by.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// use fictionet_net::Route;
    ///
    /// // Everything but the router's own networks goes to 10.0.1.2, out of port 0.
    /// router.set_routes(vec![(0, Route::new_ipv4_gateway([10, 0, 1, 2].into()))])?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// Where several routes lead to an address, the most specific one is taken, and the first in
    /// the given order among equals. The network of a port wins over a route that is just as
    /// specific. If `routes` is a borrowed `&mut [(usize, Route)]` slice, the router sorts that
    /// slice in place, keeping the relative order of routes for the same prefix.
    ///
    /// # Errors
    ///
    /// - [`Error::NoPort`]: a route names a port that the router does not have.
    /// - [`Error::Address`]: a route leads to an address that is not one machine's.
    pub fn set_routes(&mut self, routes: Routes) -> Result<(), Error> {
        table::are_sound(routes.all(), self.table.ports.all().len())?;
        self.table.routes = routes;
        self.table.prepare_routes();
        self.table.find_expiry();
        self.drop_changed();
        Ok(())
    }

    /// Replaces the rule. The new one is of the same type, such as the same struct with other
    /// values. To change a rule without a new one, let it share what it reads with your
    /// program, in an `Rc<Cell<..>>` for example.
    ///
    /// The packets that wait are dropped, since the new rule has not seen them.
    pub fn set_rule(&mut self, rule: R) {
        self.rule = rule;
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            next = self.drop_for(place, End::Changed);
            steps += 1;
        }
    }

    /// The rule, to read what it has counted or remembered.
    #[must_use]
    pub const fn rule(&self) -> &R {
        &self.rule
    }

    /// The device of a port, or `None` when no port in use has that number.
    ///
    /// Use it to reach the device you handed in, for example to put a packet into its queue.
    pub fn device_mut(&mut self, port: usize) -> Option<&mut D> {
        match self.table.port_mut(port) {
            Some(used) => Some(&mut used.device),
            None => None,
        }
    }

    /// How many packets that came in at this port were sent on, and how many were dropped for
    /// which reason. `None` when no port in use has that number.
    ///
    /// ```
    /// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
    /// # fn main() -> Result<(), Box<dyn std::error::Error>> {
    /// # let mut router = router()?;
    /// let counts = router.counts(0).ok_or("port 0 is not in use")?;
    /// println!("{} sent on, {} refused by the rule", counts.forwarded, counts.refused);
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// The counts start again at 0 when [`set_port`](Self::set_port) replaces the port.
    #[must_use]
    pub fn counts(&self, port: usize) -> Option<Counts> {
        match self.table.port(port) {
            Some(used) => Some(used.counts),
            None => None,
        }
    }

    /// Moves the clock to `now`. An expired route is a change of the routes.
    pub(crate) fn advance(&mut self, now: Instant) {
        if self.table.advance(now) {
            self.table.find_expiry();
            self.drop_changed();
        }
    }

    /// Takes the frames of `port`, and sends each packet on at once if it can
    /// go.
    fn take_all(&mut self, port: usize) {
        let most = self.queue.len();
        let mut taken = 0;
        let mut has_more = true;
        while taken < most && has_more {
            has_more = self.take(port);
            taken += 1;
        }
        if let Some(used) = self.table.port_mut(port) {
            used.has_more = has_more;
        }
    }

    /// Takes a frame of `port`, if there is one.
    fn take(&mut self, port: usize) -> bool {
        match self.receive_frame(port) {
            Came::NoFrame => return false,
            Came::Nothing => self.may_go(port),
            Came::Malformed => self.table.count(Origin::Port(port), End::Malformed),
            Came::Packet { is_for_one } => {
                if is_for_one || self.is_for_many() {
                    self.pass(true);
                } else {
                    self.table.count(Origin::Port(port), End::Unrouted);
                }
            }
        }
        true
    }

    /// Whether the packet at hand is for a group or a broadcast address.
    fn is_for_many(&self) -> bool {
        match header::read(self.queue.at_hand().octets()) {
            Some(seen) => self.table.is_for_many(&seen),
            None => false,
        }
    }

    /// Reads the next frame of `port`, and copies the packet in it, if it has
    /// one, into the slot at hand. ARP and Neighbor Discovery end in the
    /// port's link.
    fn receive_frame(&mut self, port: usize) -> Came {
        let now = self.table.now;
        let ms = self.table.now_ms();
        let Some(used) = self.table.port_mut(port) else {
            return Came::NoFrame;
        };
        let Some(bytes) = used.device.receive(now) else {
            return Came::NoFrame;
        };
        let slot = self.queue.at_hand_mut();
        let came = keep(slot, used.link.arrive(ms, Wire { bytes }));
        used.device.release();
        slot.begin(Origin::Port(port), now);
        came
    }

    /// Does with the packet at hand, which came in or which the `Net` sent,
    /// as the rule, the addresses and the routes say. What goes on is sent
    /// `at_once` if it can go, and waits for the next poll otherwise.
    pub(crate) fn pass(&mut self, at_once: bool) {
        let from = self.queue.at_hand().origin;
        match self.judge(false) {
            Fate::Pass(held) => match self.better_hop(from, held.hop) {
                Some(better) => self.leave_and_tell(from, held, better, at_once),
                None => self.leave(from, held, at_once),
            },
            Fate::Answer(me) => {
                self.table.identification = self.table.identification.wrapping_add(1);
                let id = self.table.identification;
                message::answer_echo(self.queue.at_hand_mut().octets_mut(), me, id);
                self.send_made(at_once);
            }
            Fate::Tell(end, report) => {
                self.table.count(from, end);
                let mut out = message::NOTHING;
                if let Some(len) = self.report(from, report, &mut out) {
                    self.pass_made(from, &out[..len], at_once);
                }
            }
            Fate::Drop(end) => self.table.count(from, end),
        }
    }

    /// Sends the message `octets` of the router's own, about a packet from
    /// `from`, as [`pass`](Self::pass) does a packet. When it can't go, that
    /// is told to no one.
    fn pass_made(&mut self, from: Origin, octets: &[u8], at_once: bool) {
        let slot = self.queue.at_hand_mut();
        slot.fill(octets);
        slot.origin = from;
        self.send_made(at_once);
    }

    /// [`pass_made`](Self::pass_made) for the message at hand.
    fn send_made(&mut self, at_once: bool) {
        self.queue.at_hand_mut().time = self.table.now;
        if let Fate::Pass(held) = self.judge(true) {
            self.go(held, at_once);
        }
    }

    /// Asks the rule about the packet at hand, and finds its hop. The router
    /// wrote it when `is_made`.
    fn judge(&mut self, is_made: bool) -> Fate {
        let from = self.queue.at_hand().origin;
        if let Err(refusal) = self.ask_received() {
            return refused(refusal);
        }
        let Some(seen) = header::read(self.queue.at_hand().octets()) else {
            return Fate::Drop(End::Malformed);
        };
        let found = match self.table.find(from, is_made, &seen) {
            Ok(found) => found,
            Err(fate) => return fate,
        };
        let mut hop = found.hop;
        if let Err(refusal) = self.ask_routed(&mut hop) {
            return refused(refusal);
        }
        match header::read(self.queue.at_hand().octets()) {
            Some(seen) => self.table.settle(from, is_made, &seen, found, hop),
            None => Fate::Drop(End::Malformed),
        }
    }

    /// Shows the rule the packet at hand before its hop is looked up, and
    /// writes the flow the rule gave it into it.
    fn ask_received(&mut self) -> Result<(), Refusal> {
        let mut packet = Packet::of(self.queue.at_hand());
        self.rule.received(&mut packet)?;
        match packet.changed() {
            Some(flow) => self.change(flow),
            None => Ok(()),
        }
    }

    /// Makes the packet at hand part of `flow`.
    fn change(&mut self, flow: Flow) -> Result<(), Refusal> {
        let may_be_told = match header::read(self.queue.at_hand().octets()) {
            Some(seen) => self.table.may_be_told(&seen),
            None => false,
        };
        let slot = self.queue.at_hand_mut();
        slot.is_silent |= !may_be_told;
        slot.set_flow(flow)
    }

    /// Shows the rule the packet at hand and its hop, and writes the flow the
    /// rule gave it into it.
    fn ask_routed(&mut self, hop: &mut Hop) -> Result<(), Refusal> {
        let mut packet = Packet::of(self.queue.at_hand());
        self.rule.routed(&mut packet, hop)?;
        match packet.changed() {
            Some(flow) => self.change(flow),
            None => Ok(()),
        }
    }

    /// The better first hop of the sender of the packet at hand, which goes
    /// to `hop`.
    fn better_hop(&self, from: Origin, hop: Hop) -> Option<Neighbor> {
        match header::read(self.queue.at_hand().octets()) {
            Some(seen) => self.table.better_hop(from, &seen, hop),
            None => None,
        }
    }

    /// Sends the packet at hand to its hop, with one hop less when it is
    /// passing through.
    fn leave(&mut self, from: Origin, held: Held, at_once: bool) {
        if matches!((from, held.hop), (Origin::Port(_), Hop::Port { .. })) {
            self.go_a_hop(from, held.hop);
        }
        self.go(held, at_once);
    }

    /// [`leave`](Self::leave), and tells the sender of its `better` first
    /// hop, which is on the same port.
    fn leave_and_tell(&mut self, from: Origin, held: Held, better: Neighbor, at_once: bool) {
        let mut out = message::NOTHING;
        let told = self.report(from, Report::Redirect(better), &mut out);
        self.leave(from, held, at_once);
        if let Some(len) = told {
            self.pass_made(from, &out[..len], at_once);
        }
    }

    /// Writes the message `report` about the packet at hand into `out`, and
    /// gives its length, if one may go.
    fn report(&mut self, from: Origin, report: Report, out: &mut message::Buffer) -> Option<usize> {
        if self.queue.at_hand().is_silent {
            return None;
        }
        match header::read(self.queue.at_hand().octets()) {
            Some(seen) => self.table.report(from, &seen, report, MTU, out),
            None => None,
        }
    }

    /// Takes a hop off the packet at hand, from `from`, which leaves by
    /// `hop`, and writes what its options ask for.
    fn go_a_hop(&mut self, from: Origin, hop: Hop) {
        let octets = self.queue.at_hand_mut().octets_mut();
        if octets[0] >> 4 != 4 {
            octets[7] = octets[7].saturating_sub(1);
            return;
        }
        octets[8] = octets[8].saturating_sub(1);
        let len = header::ipv4_header_len(octets);
        if len > 20 {
            self.table.write_options(&mut octets[..len], from, hop);
        }
        cuts::seal(&mut octets[..len]);
    }

    /// Sends the packet at hand, held as `held`, `at_once` if it can go and
    /// none that waits is to go before it. Otherwise it waits.
    fn go(&mut self, held: Held, at_once: bool) {
        self.queue.at_hand_mut().held = held;
        let Hop::Port { port, .. } = held.hop else {
            self.enter();
            return;
        };
        match self.turn(port, at_once) {
            Turn::Now => match self.send_from(self.queue.at_hand, held, false) {
                Sent::Ended(end) => {
                    if !held.is_made {
                        let from = self.queue.at_hand().origin;
                        self.table.count(from, end);
                    }
                }
                Sent::Ask => {
                    if self.send_waiting_for(port, true)
                        && let Sent::Ended(end) = self.send_from(self.queue.at_hand, held, true)
                    {
                        if !held.is_made {
                            let from = self.queue.at_hand().origin;
                            self.table.count(from, end);
                        }
                        return;
                    }
                    self.enter();
                }
                Sent::Waits | Sent::Blocked => self.enter(),
            },
            Turn::AfterOthers => {
                self.enter();
                self.send_waiting(port);
            }
            Turn::Later => {
                self.enter();
                self.may_go(port);
            }
        }
    }

    /// When a new packet for `port` may be sent.
    fn turn(&self, port: usize, at_once: bool) -> Turn {
        match self.table.port(port) {
            Some(used) if at_once & !used.is_blocked & (used.link.owed_up_len == 0) => {
                if used.wake <= self.table.now_ms() {
                    Turn::AfterOthers
                } else {
                    Turn::Now
                }
            }
            _ => Turn::Later,
        }
    }

    /// Notes that a packet that waits for `port` may be able to go.
    fn may_go(&mut self, port: usize) {
        if let Some(used) = self.table.port_mut(port) {
            used.wake = 0;
        }
    }

    /// Puts the packet at hand at the end of the queue.
    fn enter(&mut self) {
        let from = self.queue.at_hand().origin;
        if let Some(at) = self.make_room(from) {
            self.queue.append(at);
            self.table.one_waits(from);
        }
    }

    /// A free slot: that of the oldest packet of the port with the most, when
    /// there is no other, and of `from` among equals. The `Net` counts as one
    /// more port.
    fn make_room(&mut self, from: Origin) -> Option<usize> {
        if let Some(at) = self.queue.take_free() {
            return Some(at);
        }
        let busiest = self.table.busiest(from);
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            if is_same(self.queue.slot(place.at).origin, busiest) {
                let _ = self.drop_for(place, End::Full);
                return self.queue.take_free();
            }
            next = self.queue.after(place);
            steps += 1;
        }
        None
    }

    /// Drops the packet in `place`, counts it as ended so if it came
    /// in, and gives the one after it.
    fn drop_for(&mut self, place: Place, end: End) -> Option<Place> {
        let slot = self.queue.slot(place.at);
        let (from, is_made) = (slot.origin, slot.held.is_made);
        if !is_made {
            self.table.count(from, end);
        }
        self.drop_packet(place)
    }

    /// Frees the slot of the packet the `Net` read.
    pub(crate) fn free_read(&mut self) {
        if let Some(at) = self.read_by_net {
            self.queue.give_back(at);
        }
        self.read_by_net = None;
    }

    /// Drops the packet in `place`, and gives the one after it.
    pub(crate) fn drop_packet(&mut self, place: Place) -> Option<Place> {
        let from = self.queue.slot(place.at).origin;
        self.table.one_goes(from);
        let next = self.queue.remove(place);
        self.queue.give_back(place.at);
        next
    }

    /// Drops what waits from or for `port`.
    fn empty(&mut self, port: usize) {
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            let slot = self.queue.slot(place.at);
            let (from, hop) = (slot.origin, slot.held.hop);
            next = if leaves_by(hop, port) || is_same(from, Origin::Port(port)) {
                self.drop_for(place, End::Changed)
            } else {
                self.queue.after(place)
            };
            steps += 1;
        }
    }

    /// Drops the packets that wait whose hop the addresses and routes as they
    /// are now no longer give.
    fn drop_changed(&mut self) {
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            let slot = self.queue.slot(place.at);
            next = if self.table.still_finds(slot.origin, &slot.held) {
                self.queue.after(place)
            } else {
                self.drop_for(place, End::Changed)
            };
            steps += 1;
        }
    }

    /// Runs the timers of `port`, before a new packet can join a lookup that
    /// is over.
    fn run_timers(&mut self, port: usize) {
        let ms = self.table.now_ms();
        let known6 = match self.table.port_mut(port) {
            Some(used) => {
                if used.is_blocked {
                    used.is_blocked = false;
                    used.wake = 0;
                }
                if used.link.owed_up_len != 0 {
                    used.known6()
                } else {
                    [0; 8]
                }
            }
            None => [0; 8],
        };
        while let Some((hop, reason)) = self.unanswered(port, ms) {
            if matches!(reason, UnreachableReason::NoSource) && has6(&known6, hop) {
                continue;
            }
            self.end_waits(port, hop, reason);
        }
    }

    /// The next hop of `port` of one more lookup that ended, with why it ended.
    fn unanswered(&mut self, port: usize, ms: u64) -> Option<(Address, UnreachableReason)> {
        match self.table.port_mut(port) {
            Some(used) => used.unanswered(ms),
            None => None,
        }
    }

    /// Whether `port` has an address to ask for the next hop `hop` from.
    fn may_ask(&self, port: usize, hop: Address) -> bool {
        match self.table.port(port) {
            Some(used) => used.may_ask(hop),
            None => false,
        }
    }

    /// Whether `port` has neither a usable nor a tentative IPv6 source.
    fn no_source6(&self, port: usize) -> bool {
        match self.table.port(port) {
            Some(used) => used.no_source6(),
            None => false,
        }
    }

    /// Ends the packets that wait for the lookup of the next hop `lost` of
    /// `port`. A sender is told when solicitations went unanswered or when
    /// the port has no usable IPv6 source, and not when the link gave up the
    /// lookup's place for another neighbor.
    fn end_waits(&mut self, port: usize, lost: Address, reason: UnreachableReason) {
        let tell = match reason {
            UnreachableReason::NoAnswer => self.may_ask(port, lost),
            UnreachableReason::NoSource => self.no_source6(port),
            UnreachableReason::PlaceNeeded => false,
        };
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            let held = self.queue.slot(place.at).held;
            next = if held.is_asked & leaves_by(held.hop, port) && table::leads_to(held.hop, lost) {
                self.fail(place, tell)
            } else {
                self.queue.after(place)
            };
            steps += 1;
        }
    }

    /// Sends what waits for `port` and the frames of its link.
    fn serve(&mut self, port: usize) {
        let Some(used) = self.table.port_mut(port) else {
            return;
        };
        used.link.unblocked();
        self.send_waiting(port);
        self.send_own(port);
    }

    /// Sends what waits for `port`, oldest first, until its device takes no
    /// more. Packets already waiting on a lookup go first so any stale wait
    /// is dropped before an unasked packet starts a fresh lookup.
    fn send_waiting(&mut self, port: usize) {
        if let Some(used) = self.table.port_mut(port) {
            used.wake = u64::MAX;
            used.is_blocked = false;
        }
        if self.send_waiting_for(port, true) {
            let _ = self.send_waiting_for(port, false);
        }
    }

    /// Sends what waits for `port` whose `is_asked` equals `asked`, returning
    /// `false` when its device takes no more.
    fn send_waiting_for(&mut self, port: usize, asked: bool) -> bool {
        let mut next = self.queue.first();
        let mut steps = 0;
        while let Some(place) = next
            && steps < self.queue.len()
        {
            steps += 1;
            let held = self.queue.slot(place.at).held;
            if held.is_asked != asked || !leaves_by(held.hop, port) {
                next = self.queue.after(place);
                continue;
            }
            next = match self.send_from(place.at, held, !asked) {
                Sent::Ended(end) => self.drop_for(place, end),
                Sent::Waits | Sent::Ask => self.queue.after(place),
                Sent::Blocked => return false,
            };
        }
        true
    }

    /// Sends the packet in the slot `at`, or the fragments of it that are
    /// left. When `allow_fresh` is `false`, returns [`Sent::Ask`] instead of
    /// starting a new lookup.
    fn send_from(&mut self, at: usize, held: Held, allow_fresh: bool) -> Sent {
        let now = self.table.now;
        let ms = self.table.now_ms();
        let Hop::Port { port, address } = held.hop else {
            return Sent::Ended(End::NoAnswer);
        };
        let next_hop = address;
        let mut sent = held.sent;
        loop {
            let slot = self.queue.slot(at);
            let came = slot.time;
            let octets = slot.octets();
            let Some(used) = self.table.port_mut(port) else {
                return Sent::Ended(End::NoAnswer);
            };
            let piece = cuts::piece(octets, sent, used.mtu(next_hop));
            let frame = Frame {
                next_hop,
                bytes: (piece.header + piece.data) as u32,
                tos: 0,
            };
            used.link.advance(ms);
            let link = match used.link.header(&frame) {
                Sending::Now(link) => link,
                Sending::Later => {
                    if !held.is_asked {
                        if !allow_fresh && sent == 0 && !used.link.resolving(next_hop) {
                            return Sent::Ask;
                        }
                        used.link.want(ms, &frame);
                    }
                    if !used.link.resolving(next_hop) {
                        return Sent::Ended(End::Full);
                    }
                    self.queue.is_asked(at);
                    return Sent::Waits;
                }
                Sending::Never(_) => {
                    if !held.is_asked
                        && ms
                            < fictionet_core::micros_to_ms(came.total_micros())
                                .saturating_add(1_000)
                        && used.link.resolution_failed(next_hop)
                    {
                        // The next lookup starts a millisecond after the last.
                        used.wake = ms.saturating_add(1);
                        return Sent::Waits;
                    }
                    return Sent::Ended(End::NoAnswer);
                }
            };
            let end = link.len + piece.header + piece.data;
            let len = end.max(link.least);
            let out = match used.device.transmit(now, len) {
                Some(out) if out.len() >= len => out,
                _ => {
                    used.is_blocked = true;
                    used.wake = ms.saturating_add(1);
                    used.link.deferred(ms);
                    return Sent::Blocked;
                }
            };
            used.link.wrap(ms, &frame, out);
            cuts::write(octets, &piece, &mut out[link.len..end]);
            out[end..len].fill(0);
            used.device.send();
            if !piece.more {
                return Sent::Ended(End::Forwarded);
            }
            sent += piece.data;
            self.queue.has_sent(at, sent);
        }
    }

    /// Drops the packet in `place`, whose next hop does not answer, and tells
    /// its source if the next hop `was_asked`. Gives the packet after it.
    fn fail(&mut self, place: Place, was_asked: bool) -> Option<Place> {
        let slot = self.queue.slot(place.at);
        let from = slot.origin;
        let mut out = message::NOTHING;
        let told = match header::read(slot.octets()) {
            Some(seen) if was_asked & !slot.held.is_made & !slot.is_silent => {
                self.table
                    .report(from, &seen, Report::NoAnswer, MTU, &mut out)
            }
            _ => None,
        };
        let next = self.drop_for(place, End::NoAnswer);
        if let Some(len) = told {
            self.pass_made(from, &out[..len], false);
        }
        next
    }

    /// Sends the frames the link of `port` has of its own.
    fn send_own(&mut self, port: usize) {
        let now = self.table.now;
        let ms = self.table.now_ms();
        let Some(used) = self.table.port_mut(port) else {
            return;
        };
        while let Some(own) = used.link.prepare(ms) {
            match used.device.transmit(now, own.len) {
                Some(out) if out.len() >= own.len => used.link.emit(ms, &mut out[..own.len]),
                _ => {
                    used.link.deferred(ms);
                    return;
                }
            }
            used.device.send();
        }
    }
}

/// Copies the packet that a link hands up, if it does, into `slot`.
#[allow(
    clippy::needless_pass_by_value,
    reason = "Aeneas reads no field through a reference that holds a borrow"
)]
fn keep<const MTU: usize, R>(slot: &mut Slot<MTU>, arrival: Arrival<ToIp<&[u8]>, R>) -> Came {
    match arrival {
        Arrival::Up(ToIp::Packet(IpInput::Ipv4 { bytes, link })) => {
            copy(slot, bytes, 4, is_to_one(link))
        }
        Arrival::Up(ToIp::Packet(IpInput::Ipv6 { bytes, multicast })) => {
            copy(slot, bytes, 6, !multicast)
        }
        _ => Came::Nothing,
    }
}

/// Copies the packet of `version` at the front of `bytes` into `slot`.
fn copy<const MTU: usize>(
    slot: &mut Slot<MTU>,
    bytes: &[u8],
    version: u8,
    is_for_one: bool,
) -> Came {
    match header::read(bytes) {
        Some(seen) if (bytes[0] >> 4 == version) & (seen.octets.len() <= MTU) => {
            slot.fill(seen.octets);
            Came::Packet { is_for_one }
        }
        _ => Came::Malformed,
    }
}

const fn is_to_one(link: LinkCast) -> bool {
    matches!(link, LinkCast::Unicast)
}

/// Whether a packet that takes `hop` leaves by `port`.
const fn leaves_by(hop: Hop, port: usize) -> bool {
    match hop {
        Hop::Host => false,
        Hop::Port { port: by, .. } => by == port,
    }
}

const fn is_same(a: Origin, b: Origin) -> bool {
    match (a, b) {
        (Origin::Host, Origin::Host) => true,
        (Origin::Port(a), Origin::Port(b)) => a == b,
        _ => false,
    }
}

/// Whether `hop` is a nonzero IPv6 address present in `known`.
const fn has6(known: &[u128; 8], hop: Address) -> bool {
    let Address::V6(a) = hop else {
        return false;
    };
    let addr = u128::from_be_bytes(a);
    if addr == 0 {
        return false;
    }
    let mut i = 0;
    while i < 8 {
        if known[i] == addr {
            return true;
        }
        i += 1;
    }
    false
}

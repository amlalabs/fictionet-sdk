//! Forwarding packets between interfaces by destination address.
//!
//! Use a [`router`] when a world has more than one machine, or more than
//! one sandbox. You give it a list of routes, each an address [`Prefix`]
//! and the [`Interface`] that leads there. It forwards every packet that
//! arrives on any of those interfaces out of the one whose prefix best
//! matches the packet's destination. The [`router`] docs show a sandbox and
//! two machines wired together.
//!
//! Use a [`lan`] when real or simulated machines share one IP subnet. It
//! forwards unicast by exact address and floods IP broadcast and multicast
//! packets to the other members, including the NBNS and LLMNR traffic common
//! on Windows networks.
//!
//! To build a whole network of websites, routes and all, use
//! [`web::Sites`](fictionet::stdlib::web::Sites) instead.

use fictionet::sync::Mutex;
use std::collections::{BTreeMap, HashMap};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::str::FromStr;
use std::sync::Arc;
use std::task::{Poll, Waker};

use fictionet::stdlib::network::{
    ip,
    ports::{self, Ports},
};
use fictionet::{Budget, Cx, Error, Interface, Packet};

/// An address prefix, such as `104.18.32.7/32` or `::/0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Prefix {
    /// The network address.
    pub addr: IpAddr,
    /// How many leading bits must match.
    pub len: u8,
}

impl std::fmt::Display for Prefix {
    /// `10.0.0.0/8` or `::/0`, the form [`Prefix::from_str`] reads.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.addr, self.len)
    }
}

impl FromStr for Prefix {
    type Err = Error;

    /// Parses `"10.0.0.0/8"` or `"::/0"`.
    ///
    /// The length may be left out for a single address: `"1.1.1.1"` is
    /// `1.1.1.1/32`. Bits of the address past the length are cleared, so
    /// `"10.1.2.3/8"` is `10.0.0.0/8`. A length longer than the address
    /// (33 or more for IPv4, 129 or more for IPv6) is an error.
    fn from_str(s: &str) -> Result<Prefix, Error> {
        let (addr, len) = match s.split_once('/') {
            Some((a, l)) => (a, Some(l)),
            None => (s, None),
        };
        let addr: IpAddr = addr
            .parse()
            .map_err(|_| fictionet::Error::msg(format!("{s:?} is not an address prefix")))?;
        let max = if addr.is_ipv4() { 32 } else { 128 };
        let len = match len {
            None => max,
            Some(l) => match l.parse::<u8>() {
                Ok(n) if n <= max && !l.starts_with('+') => n,
                _ => {
                    return Err(fictionet::Error::msg(format!(
                        "{s:?}: the length must be 0 to {max}"
                    )));
                }
            },
        };
        Ok(Prefix { addr, len }.canonical())
    }
}

impl Prefix {
    /// The same prefix with the bits past its length cleared. A length
    /// longer than the address, in a `Prefix` built by hand, counts as the
    /// whole address.
    pub fn canonical(self) -> Prefix {
        let len = self.len.min(if self.addr.is_ipv4() { 32 } else { 128 });
        Prefix {
            addr: self.network(),
            len,
        }
    }

    /// Whether `addr` is in this prefix. An address of the other family
    /// never is.
    pub fn contains(self, addr: IpAddr) -> bool {
        self.addr.is_ipv4() == addr.is_ipv4()
            && Prefix {
                addr,
                len: self.len,
            }
            .network()
                == self.network()
    }

    /// The network address, with every host bit cleared.
    /// Lengths past the address width count as the whole address.
    pub fn network(self) -> IpAddr {
        match (self.addr, self.mask()) {
            (IpAddr::V4(a), IpAddr::V4(m)) => Ipv4Addr::from(u32::from(a) & u32::from(m)).into(),
            (IpAddr::V6(a), IpAddr::V6(m)) => Ipv6Addr::from(u128::from(a) & u128::from(m)).into(),
            _ => unreachable!("the mask has the prefix's family"),
        }
    }

    /// The netmask, in this prefix's address family. A `/0` has a zero
    /// mask. Lengths past the address width count as the whole address.
    pub fn mask(self) -> IpAddr {
        match self.addr {
            IpAddr::V4(_) => Ipv4Addr::from(
                u32::MAX
                    .checked_shl(32 - u32::from(self.len.min(32)))
                    .unwrap_or(0),
            )
            .into(),
            IpAddr::V6(_) => Ipv6Addr::from(
                u128::MAX
                    .checked_shl(128 - u32::from(self.len.min(128)))
                    .unwrap_or(0),
            )
            .into(),
        }
    }

    /// The last address in this prefix, with every host bit set.
    /// This is an address bound, regardless of whether a caller may use it.
    pub fn last(self) -> IpAddr {
        match (self.addr, self.mask()) {
            (IpAddr::V4(a), IpAddr::V4(m)) => Ipv4Addr::from(u32::from(a) | !u32::from(m)).into(),
            (IpAddr::V6(a), IpAddr::V6(m)) => Ipv6Addr::from(u128::from(a) | !u128::from(m)).into(),
            _ => unreachable!("the mask has the prefix's family"),
        }
    }

    /// The IPv4 directed broadcast address. IPv4 `/31` and `/32` prefixes
    /// and all IPv6 prefixes have none.
    pub fn broadcast(self) -> Option<Ipv4Addr> {
        match self.last() {
            IpAddr::V4(a) if self.len < 31 => Some(a),
            _ => None,
        }
    }

    /// Whether this prefix and `other` share any address. Prefixes of
    /// different families never overlap. Host bits need not be cleared.
    pub fn overlaps(self, other: Prefix) -> bool {
        self.contains(other.addr) || other.contains(self.addr)
    }

    /// The number of addresses, including the network and last addresses.
    /// IPv6 `/0` returns `None`: its size, 2^128, does not fit in `u128`.
    /// Lengths past the address width count as a single address.
    pub fn size(self) -> Option<u128> {
        let width = if self.addr.is_ipv4() { 32 } else { 128 };
        1u128.checked_shl(u32::from(width - self.len.min(width)))
    }

    /// The address at zero-based offset `n` from the network address.
    /// Returns `None` if the offset is outside this prefix. Host bits in
    /// `addr` are ignored, and arithmetic never wraps.
    /// This does not decide whether the address is usable by a caller.
    pub fn nth(self, n: u128) -> Option<IpAddr> {
        if self.size().is_some_and(|size| n >= size) {
            return None;
        }
        match self.network() {
            IpAddr::V4(a) => u32::from(a)
                .checked_add(n as u32)
                .map(|a| Ipv4Addr::from(a).into()),
            IpAddr::V6(a) => u128::from(a)
                .checked_add(n)
                .map(|a| Ipv6Addr::from(a).into()),
        }
    }
}

/// Forwards packets between `routes`, by destination address.
///
/// Starts a background task and returns immediately with a [`Router`]
/// handle, which can add more routes while the router runs.
///
/// A packet that arrives on any interface goes out on the interface whose
/// prefix best matches its destination address (the longest prefix wins).
/// A packet with no matching prefix goes to the [fallback](Router::fallback)
/// interface, if set, or is dropped.
///
/// When one route's interface closes, the router drops that route and keeps
/// running. Packets for its prefix then match the next-best route, use the
/// fallback, or are dropped. The router's task stops when the caller's
/// [region](fictionet::Cx#regions) is
/// cancelled, or when all route interfaces and the fallback have closed and
/// every [`Router`] handle has been dropped.
///
/// Each route needs an interface whose other end is held by whatever lies
/// in that direction. Make the two ends with [`pair`](fictionet::pair), give
/// one to the router, and build a machine on the other. Here the sandbox
/// gets the default route, and two machines each get one address:
///
/// ```
/// # use fictionet::{Cx, End, Interface, Result, pair};
/// # use fictionet::stdlib::network::{ip, route, tcp};
/// # fn wire(fcx: Cx, toward_sandbox: End) -> Result {
/// let (router_side, stripe_side) = pair();
/// let (router_side_dns, dns_side) = pair();
/// route::router(&fcx, vec![
///     ("0.0.0.0/0".parse()?, Box::new(toward_sandbox) as Box<dyn Interface>),
///     ("104.18.32.7/32".parse()?, Box::new(router_side)),
///     ("1.1.1.1/32".parse()?, Box::new(router_side_dns)),
/// ]);
/// let (tcp, _udp, _icmp, _other) = ip::split_protocols(&fcx, stripe_side);
/// let stripe = tcp::endpoint(&fcx, tcp, "104.18.32.7".parse()?);
/// # drop((dns_side, stripe));
/// # Ok(())
/// # }
/// ```
///
/// Interfaces of different types share the list as `I`.
///
/// A route's prefix is compared with its address bits past the length
/// cleared. A packet that is neither IPv4 nor IPv6, or too short to hold a
/// destination address, is dropped. A packet whose best route is the
/// interface it came in on goes back out on that interface, as on a real
/// router.
///
/// Except for the exemptions below, it lowers each packet's TTL or hop limit
/// by one and changes nothing else (the IPv4 header checksum follows the TTL). A
/// packet that arrives with a TTL or hop limit of 0 or 1 is dropped, so a
/// loop of routes, such as two routers whose default routes point at each
/// other, cannot carry such a packet forever. Once the router has an
/// [address](Router::address) of the
/// packet's family, it also answers the sender with an ICMP "time
/// exceeded" ([`icmp::time_exceeded`](fictionet::stdlib::network::icmp::time_exceeded)),
/// which is what `traceroute` reads.
///
/// Packets to or from the router's own addresses still go through route
/// lookup and out on the best matching route, like any other packet. The
/// router has no local stack; add a `/32` or `/128` route to the machine that
/// should receive packets for its address. These packets keep their TTL or
/// hop limit and are never dropped for running out. The source exemption
/// also applies to packets that spoof the router's address, so a routing
/// loop could carry them forever. A router told to
/// [`keep_ttl`](Router::keep_ttl) changes no packet.
#[track_caller]
pub fn router<I: Interface>(fcx: &Cx, routes: Vec<(Prefix, I)>) -> Router<I> {
    let (sender, changes) = Changes::channel(
        routes
            .into_iter()
            .map(|(p, i)| Edit::Route(vec![p], i))
            .collect(),
    );
    let router = Router {
        handle: Arc::new(sender),
    };
    fcx.spawn(move |fcx| async move {
        let mut ports = Ports::new(Vec::new());
        // Which port each prefix goes out on.
        let mut table = Table::default();
        let mut fallback = None;
        let mut handles_gone = false;
        let mut addrs = (None, None);
        let mut keep_ttl = false;
        // What a forwarded packet is charged to when its TTL changes and
        // another holder shares its bytes: the router keeps nothing, so
        // nothing limits it.
        let budget = Budget::unlimited();
        loop {
            let (edits, gone) = changes.drain();
            handles_gone = handles_gone || gone;
            for edit in edits {
                let (prefixes, interface) = match edit {
                    Edit::Route(prefixes, interface) => (prefixes, interface),
                    Edit::Fallback(interface) => {
                        if let Some(old) = fallback.replace(ports.add(interface)) {
                            ports.close(old);
                        }
                        continue;
                    }
                    Edit::Address(addr) => {
                        match addr {
                            IpAddr::V4(a) => addrs.0 = Some(a),
                            IpAddr::V6(a) => addrs.1 = Some(a),
                        }
                        continue;
                    }
                    Edit::KeepTtl => {
                        keep_ttl = true;
                        continue;
                    }
                };
                let mut prefixes: Vec<Prefix> =
                    prefixes.into_iter().map(Prefix::canonical).collect();
                prefixes.sort_unstable_by_key(|p| (p.addr, p.len));
                prefixes.dedup();
                if prefixes.is_empty() {
                    continue;
                }
                let i = ports.add(interface);
                for prefix in prefixes {
                    // The prefix moves to the new interface. An old one left
                    // with no prefix is dropped, which closes it.
                    if let Some(old) = table.unroute(prefix)
                        && !table.has_port(old)
                    {
                        ports.close(old);
                    }
                    table.insert(prefix, i);
                }
            }
            if table.is_empty() && fallback.is_none() && handles_gone {
                return Ok(());
            }
            let event = ports
                .next(&fcx, None, |cx| changes.poll(cx, handles_gone))
                .await?;
            match event {
                ports::Event::Packet(_, mut packet) => {
                    let Some(dst) = ip::destination(&packet) else {
                        continue;
                    };
                    if !keep_ttl
                        && !is_own(addrs, dst)
                        && !ip::source(&packet).is_some_and(|src| is_own(addrs, src))
                        && packet.header_mut(&budget).map(ip::hop) == Some(ip::Hop::Expired)
                    {
                        expired(addrs, &table, fallback, &mut ports, packet);
                        continue;
                    }
                    if let Some(i) = table.best(dst).or(fallback) {
                        ports.send(i, packet);
                    }
                }
                ports::Event::Closed(i) => {
                    table.remove_port(i);
                    if fallback == Some(i) {
                        fallback = None;
                    }
                }
                ports::Event::Extra | ports::Event::Timer => {}
            }
        }
    });
    router
}

/// Drops a packet whose TTL or hop limit ran out, records the drop, and
/// sends the "time exceeded" answer back toward its source, when the router
/// has an address of its family.
fn expired<I: Interface>(
    addrs: Addrs,
    table: &Table,
    fallback: Option<usize>,
    ports: &mut Ports<I>,
    packet: Packet,
) {
    let v4 = ip::version(&packet) == Some(4);

    let (a4, a6) = addrs;
    let from = if v4 {
        a4.map(IpAddr::V4)
    } else {
        a6.map(IpAddr::V6)
    };
    let answer =
        from.and_then(|from| fictionet::stdlib::network::icmp::time_exceeded(&packet, from));
    if let Some(answer) = answer
        && let Some(src) = ip::source(&packet)
        && let Some(i) = table.best(src).or(fallback)
    {
        ports.send(i, answer);
    }
}

/// A router's own IPv4 and IPv6 addresses.
type Addrs = (Option<Ipv4Addr>, Option<Ipv6Addr>);

/// Whether `addr` is one of the router's own.
fn is_own(addrs: Addrs, addr: IpAddr) -> bool {
    match addr {
        IpAddr::V4(a) => addrs.0 == Some(a),
        IpAddr::V6(a) => addrs.1 == Some(a),
    }
}

/// A router's routes. Finding the best route costs one hash lookup per
/// prefix length in use, however many routes there are.
#[derive(Default)]
struct Table {
    /// Prefix to port.
    routes: HashMap<Prefix, usize>,
    /// Port to its prefixes.
    by_port: HashMap<usize, Vec<Prefix>>,
    /// How many routes have each (IPv4?, length), longest last.
    lengths: BTreeMap<(bool, u8), usize>,
}

impl Table {
    fn is_empty(&self) -> bool {
        self.routes.is_empty()
    }

    /// Adds a route for a prefix that has none.
    fn insert(&mut self, prefix: Prefix, port: usize) {
        self.routes.insert(prefix, port);
        self.by_port.entry(port).or_default().push(prefix);
        *self
            .lengths
            .entry((prefix.addr.is_ipv4(), prefix.len))
            .or_default() += 1;
    }

    /// Whether any route goes out on `port`.
    fn has_port(&self, port: usize) -> bool {
        self.by_port.contains_key(&port)
    }

    /// Drops the route for `prefix`, and returns the port it went out on.
    fn unroute(&mut self, prefix: Prefix) -> Option<usize> {
        let port = self.routes.remove(&prefix)?;
        if let Some(prefixes) = self.by_port.get_mut(&port) {
            prefixes.retain(|p| *p != prefix);
            if prefixes.is_empty() {
                self.by_port.remove(&port);
            }
        }
        let key = (prefix.addr.is_ipv4(), prefix.len);
        if let Some(n) = self.lengths.get_mut(&key) {
            *n -= 1;
            if *n == 0 {
                self.lengths.remove(&key);
            }
        }
        Some(port)
    }

    /// Drops every route that goes out on `port`.
    fn remove_port(&mut self, port: usize) {
        for prefix in self.by_port.get(&port).cloned().unwrap_or_default() {
            self.unroute(prefix);
        }
    }

    /// The port of the longest prefix that holds `dst`.
    fn best(&self, dst: IpAddr) -> Option<usize> {
        let v4 = dst.is_ipv4();
        self.lengths
            .range((v4, 0)..=(v4, u8::MAX))
            .rev()
            .find_map(|(&(_, len), _)| {
                self.routes
                    .get(&Prefix { addr: dst, len }.canonical())
                    .copied()
            })
    }
}

/// Pending changes and the task waiting for them.
struct Changes<C> {
    queue: Vec<C>,
    waker: Option<Waker>,
    closed: bool,
    stopped: bool,
}

struct Sender<C>(Arc<Mutex<Changes<C>>>);
struct Receiver<C>(Arc<Mutex<Changes<C>>>);

impl<C> Changes<C> {
    fn channel(queue: Vec<C>) -> (Sender<C>, Receiver<C>) {
        let shared = Arc::new(Mutex::new(Self {
            queue,
            waker: None,
            closed: false,
            stopped: false,
        }));
        (Sender(shared.clone()), Receiver(shared))
    }
}

impl<C> Sender<C> {
    fn send(&self, change: C) -> Result<(), C> {
        let waker = {
            let mut s = self.0.lock();
            if s.stopped {
                return Err(change);
            }
            s.queue.push(change);
            s.waker.take()
        };
        if let Some(w) = waker {
            w.wake();
        }
        Ok(())
    }
}

impl<C> Drop for Sender<C> {
    fn drop(&mut self) {
        let waker = {
            let mut s = self.0.lock();
            s.closed = true;
            s.waker.take()
        };
        if let Some(w) = waker {
            w.wake();
        }
    }
}

impl<C> Receiver<C> {
    fn drain(&self) -> (Vec<C>, bool) {
        let mut s = self.0.lock();
        (std::mem::take(&mut s.queue), s.closed)
    }

    fn poll(&self, cx: &mut std::task::Context<'_>, closed: bool) -> Poll<()> {
        let mut s = self.0.lock();
        if !s.queue.is_empty() || (s.closed && !closed) {
            return Poll::Ready(());
        }
        let old = match &s.waker {
            Some(w) if w.will_wake(cx.waker()) => None,
            _ => s.waker.replace(cx.waker().clone()),
        };
        drop(s);
        drop(old);
        Poll::Pending
    }
}

impl<C> Drop for Receiver<C> {
    fn drop(&mut self) {
        let queued = {
            let mut s = self.0.lock();
            s.stopped = true;
            std::mem::take(&mut s.queue)
        };
        drop(queued);
    }
}

enum Edit<I> {
    Route(Vec<Prefix>, I),
    Fallback(I),
    Address(IpAddr),
    KeepTtl,
}

/// A handle to a running [`router`], for adding routes later.
///
/// Clones share the same router. Dropping a handle does not stop the
/// router. Once every handle is dropped, no more routes can be added, and
/// the router stops when every route interface and the fallback have closed.
pub struct Router<I: Interface> {
    handle: Arc<Sender<Edit<I>>>,
}

impl<I: Interface> Clone for Router<I> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<I: Interface> Router<I> {
    /// Adds a route. Packets for `prefix` now go out on `interface`, and
    /// packets that arrive on `interface` are forwarded like any others.
    ///
    /// If a route for exactly `prefix` already exists, the new one replaces
    /// it. An old interface left with no route is dropped, which closes it.
    ///
    /// If the router has stopped, `interface` is dropped.
    pub fn add(&self, prefix: Prefix, interface: I) {
        self.add_prefixes(vec![prefix], interface);
    }

    /// Adds one interface for several prefixes, such as an IPv4 and an IPv6
    /// prefix for a machine with an address of each family. Packets for any
    /// of `prefixes` go out on `interface`, as [`add`](Router::add) says for
    /// one. With no prefixes, `interface` is dropped.
    pub fn add_prefixes(&self, prefixes: Vec<Prefix>, interface: I) {
        drop(self.handle.send(Edit::Route(prefixes, interface)));
    }

    /// Sets the interface for packets with no matching route, in either
    /// address family. Packets arriving on it are forwarded like any others.
    ///
    /// The fallback is separate from the route table: adding or closing a
    /// default route does not replace or close it. Calling this again
    /// replaces and closes the old fallback. If the router has stopped,
    /// `interface` is dropped.
    pub fn fallback(&self, interface: I) {
        drop(self.handle.send(Edit::Fallback(interface)));
    }

    /// Gives the router an address of `addr`'s family, replacing the one it
    /// had. Its ICMP "time exceeded" answers come from it. A router has no
    /// address at first, and then drops expired packets without an answer.
    ///
    /// The address only sets the ICMP source and exempts packets to or from
    /// it from TTL or hop limit handling. It does not change delivery: those
    /// packets still use the route table. The router has no local stack;
    /// add a `/32` or `/128` route to the machine that should receive them.
    pub fn address(&self, addr: IpAddr) {
        drop(self.handle.send(Edit::Address(addr)));
    }

    /// Makes the router a private one, invisible to the packets it
    /// forwards: from now on it leaves their TTL and hop limit as they are,
    /// and never drops a packet for running out. A network that should look
    /// like one hop, such as [`Net`](fictionet::stdlib::world::net::Net), uses this.
    /// Such a router can carry a packet around a loop of routes forever, so
    /// use it only where every way back to it passes something that lowers
    /// the TTL itself, such as a sandbox's kernel.
    pub fn keep_ttl(&self) {
        drop(self.handle.send(Edit::KeepTtl));
    }
}

/// Starts an IP LAN that joins real or simulated machines on one subnet.
///
/// Unlike [`router`], a LAN floods broadcast and multicast packets to every
/// other member. A unicast packet goes to the one member registered for its
/// destination address. A unicast packet for an address outside the subnet
/// goes to the [gateway](Lan::gateway), when there is one. The packets
/// themselves are unchanged: the LAN does not lower their TTL or hop limit.
///
/// A LAN carries one address family, its subnet's. On an IPv4 LAN, the
/// subnet's broadcast address, `255.255.255.255` and every multicast
/// address (`224.0.0.0/4`) are flooded. On an IPv6 LAN, every multicast
/// address (`ff00::/8`) is. Flooded packets stay among the members: they
/// do not reach the gateway. The network address of a `/30` or shorter
/// subnet is an ordinary address, and a `/31` or `/32` has no broadcast
/// address (RFC 3021). Packets of the other family are dropped, so a
/// Windows VM's IPv6 link-local traffic does not cross an IPv4 LAN. A
/// link-local address (`169.254.0.0/16`, `fe80::/10`) is on the LAN
/// whatever its subnet: a packet for one goes to the member with exactly
/// that address, or is dropped. It never goes to the gateway.
///
/// This is how virtual machines attached with `fictionet attach tap`
/// share a subnet. Attach answers each VM's ARP itself and hands the LAN
/// its IP packets, so machines configured for the same subnet reach each
/// other although every VM has a point-to-point attachment. IP broadcasts
/// such as NetBIOS Name Service, and multicast such as LLMNR over IPv4,
/// reach the other members. Ethernet-only traffic, including ARP, never
/// reaches a world and is outside this LAN.
///
/// Add members with [`Lan::add`] and the way out with [`Lan::gateway`].
/// Here two machines share a subnet, and a [`router`] carries everything
/// else:
///
/// ```
/// # use fictionet::{Cx, End, Interface, Result, pair};
/// # use fictionet::stdlib::network::route;
/// # fn wire(fcx: Cx, toward_sandbox: End, dc_side: End, pc_side: End) -> Result {
/// let lan = route::lan::<Box<dyn Interface>>(&fcx, "192.168.56.0/24".parse()?);
/// lan.add("192.168.56.10".parse()?, Box::new(dc_side))?;
/// lan.add("192.168.56.100".parse()?, Box::new(pc_side))?;
/// let (lan_side, router_side) = pair();
/// lan.gateway(Box::new(lan_side))?;
/// route::router(&fcx, vec![
///     ("192.168.56.0/24".parse()?, Box::new(router_side) as Box<dyn Interface>),
///     ("0.0.0.0/0".parse()?, Box::new(toward_sandbox)),
/// ]);
/// # Ok(())
/// # }
/// ```
///
/// An address has one member: adding it again replaces and closes the old
/// interface. The task stops when the caller's [region](fictionet::Cx#regions)
/// is cancelled, or when every member and the gateway have closed and the
/// last [`Lan`] handle has been dropped.
#[track_caller]
pub fn lan<I>(fcx: &Cx, subnet: Prefix) -> Lan<I>
where
    I: Interface,
{
    let subnet = subnet.canonical();
    let (sender, changes) = Changes::channel(Vec::new());
    let lan = Lan {
        handle: Arc::new(LanHandle { subnet, sender }),
    };
    fcx.spawn(move |fcx| async move {
        let mut ports = Ports::new(Vec::new());
        let mut members = Members::new();
        let mut handles_gone = false;
        loop {
            let (joins, gone) = changes.drain();
            handles_gone = handles_gone || gone;
            for join in joins {
                members.join(&mut ports, join);
            }
            if members.is_empty() && handles_gone {
                return Ok(());
            }
            let event = ports
                .next(&fcx, None, |cx| changes.poll(cx, handles_gone))
                .await?;
            match event {
                ports::Event::Packet(from, packet) => {
                    members.forward(&mut ports, subnet, from, packet)
                }
                ports::Event::Closed(i) => members.remove_port(i),
                ports::Event::Extra | ports::Event::Timer => {}
            }
        }
    });
    lan
}

/// Whether a packet for `dst` is flooded to every member of `subnet`: the
/// subnet's broadcast address, the limited broadcast or a multicast address
/// of the subnet's family.
fn floods(subnet: Prefix, dst: IpAddr) -> bool {
    match (subnet.addr, dst) {
        (IpAddr::V4(_), IpAddr::V4(dst)) => {
            dst.is_multicast() || dst == Ipv4Addr::BROADCAST || Some(dst) == subnet.broadcast()
        }
        (IpAddr::V6(_), IpAddr::V6(dst)) => dst.is_multicast(),
        _ => false,
    }
}

/// Whether `addr` is link-local (`169.254.0.0/16` or `fe80::/10`). Such
/// an address is on the LAN whatever its subnet, and never for the gateway.
fn link_local(addr: IpAddr) -> bool {
    match addr {
        IpAddr::V4(a) => a.is_link_local(),
        IpAddr::V6(a) => a.is_unicast_link_local(),
    }
}

/// A LAN's members: which port each address goes out on, and the gateway.
struct Members {
    /// Address to port.
    by_addr: BTreeMap<IpAddr, usize>,
    /// Port to address.
    by_port: HashMap<usize, IpAddr>,
    /// The gateway's port.
    gateway: Option<usize>,
}

/// What a [`Lan`] handle adds.
enum Join<I: Interface> {
    Member(IpAddr, I),
    Gateway(I),
}

impl Members {
    fn new() -> Self {
        Self {
            by_addr: BTreeMap::new(),
            by_port: HashMap::new(),
            gateway: None,
        }
    }

    fn is_empty(&self) -> bool {
        self.by_addr.is_empty() && self.gateway.is_none()
    }

    /// Adds a member or the gateway. One already there is replaced, which
    /// closes its interface.
    fn join<I: Interface>(&mut self, ports: &mut Ports<I>, join: Join<I>) {
        match join {
            Join::Member(addr, interface) => match self.by_addr.get(&addr).copied() {
                Some(i) => {
                    ports.replace(i, interface);
                }
                None => {
                    let i = ports.add(interface);
                    self.by_addr.insert(addr, i);
                    self.by_port.insert(i, addr);
                }
            },
            Join::Gateway(interface) => match self.gateway {
                Some(i) => {
                    ports.replace(i, interface);
                }
                None => self.gateway = Some(ports.add(interface)),
            },
        }
    }

    /// Forgets the member or gateway whose port closed.
    fn remove_port(&mut self, port: usize) {
        if let Some(addr) = self.by_port.remove(&port) {
            self.by_addr.remove(&addr);
        } else if self.gateway == Some(port) {
            self.gateway = None;
        }
    }

    /// Sends `packet`, which arrived on port `from`, where it belongs, or drops it.
    fn forward<I: Interface>(
        &self,
        ports: &mut Ports<I>,
        subnet: Prefix,
        from: usize,
        packet: Packet,
    ) {
        let Some(dst) = ip::destination(&packet) else {
            return;
        };
        if dst.is_ipv4() != subnet.addr.is_ipv4() {
            return;
        }
        if floods(subnet, dst) {
            // Every member but the sender, in address order. The gateway gets none of it.
            let mut sent = 0;
            for &i in self.by_addr.values() {
                if i != from {
                    ports.send(i, packet.clone());
                    sent += 1;
                }
            }
            ports.spend(sent);
        } else if subnet.contains(dst) || link_local(dst) {
            match self.by_addr.get(&dst) {
                Some(&to) if to == from => (),
                Some(&to) => ports.send(to, packet),
                None => (),
            }
        } else {
            match self.gateway {
                Some(to) if to != from => ports.send(to, packet),
                Some(_) => (),
                None => (),
            }
        }
    }
}

struct LanHandle<I: Interface> {
    subnet: Prefix,
    sender: Sender<Join<I>>,
}

impl<I: Interface> LanHandle<I> {
    fn join(&self, join: Join<I>) -> Result<(), Error> {
        self.sender.send(join).map_err(|join| {
            drop(join);
            fictionet::Error::msg("the LAN has stopped")
        })
    }
}

/// A handle to a running IP [`lan`], for adding members later.
///
/// Clones share the same LAN. Dropping a handle does not disconnect
/// members. Once every handle has gone, no more members can be added, and
/// the LAN stops when its last member and the gateway have closed.
pub struct Lan<I: Interface> {
    handle: Arc<LanHandle<I>>,
}

impl<I: Interface> Clone for Lan<I> {
    fn clone(&self) -> Self {
        Self {
            handle: self.handle.clone(),
        }
    }
}

impl<I: Interface> Lan<I> {
    /// Adds the member at `addr`.
    /// Packets for `addr` now go out on
    /// `interface`, and packets that arrive on it are forwarded like any
    /// others.
    ///
    /// `addr` must be a unicast address in the LAN's subnet: not its
    /// broadcast address, `255.255.255.255`, a multicast address or the
    /// unspecified address. If `addr` already has a member, the new one
    /// replaces it, and the old interface is dropped, which closes it.
    ///
    /// Fails, and drops `interface`, if `addr` is not such an address or
    /// the LAN has stopped.
    pub fn add(&self, addr: IpAddr, interface: I) -> Result<(), Error> {
        let subnet = self.handle.subnet;
        if !subnet.contains(addr) {
            return Err(fictionet::Error::msg(format!(
                "{addr} is outside the LAN's subnet {}/{}",
                subnet.addr, subnet.len
            )));
        }
        if addr.is_unspecified() || floods(subnet, addr) {
            return Err(fictionet::Error::msg(format!(
                "{addr} is not a unicast address, so no member can have it"
            )));
        }
        self.handle.join(Join::Member(addr, interface))
    }

    /// Makes `interface` the gateway: the way out of the subnet.
    ///
    /// A unicast packet from a member for an address outside the subnet
    /// goes out on `interface`, where a [`router`] can take it. Packets
    /// that arrive on it are delivered like a member's: unicast to the
    /// member at the destination, broadcast and multicast to every member.
    /// Broadcast, multicast and link-local traffic from members do not
    /// reach the gateway, and an arriving packet for an address outside
    /// the subnet is dropped.
    ///
    /// A LAN has one gateway. Calling this again replaces it, and the old
    /// interface is dropped, which closes it. Fails, and drops `interface`,
    /// if the LAN has stopped.
    pub fn gateway(&self, interface: I) -> Result<(), Error> {
        self.handle.join(Join::Gateway(interface))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::InterfaceExt;
    use std::time::Duration;

    #[cfg(kani)]
    include!("../../../verification/world-net/kani/Prefix.rs");

    #[test]
    fn stopped_changes_drop_values_outside_the_lock() {
        struct Pending(std::sync::Weak<Mutex<Changes<Pending>>>);
        impl Drop for Pending {
            fn drop(&mut self) {
                if let Some(shared) = self.0.upgrade() {
                    assert!(shared.try_lock().is_some());
                }
            }
        }
        let (sender, receiver) = Changes::channel(Vec::new());
        let pending = || Pending(Arc::downgrade(&sender.0));
        assert!(sender.send(pending()).is_ok());
        drop(receiver);
        assert!(sender.send(pending()).is_err());
        assert!(sender.0.lock().queue.is_empty());
    }

    /// A bare IPv4 header, protocol 253 (for experiments), no payload.
    fn v4(src: [u8; 4], dst: [u8; 4]) -> Packet {
        let mut p = vec![0x45, 0, 0, 20, 0, 0, 0, 0, 64, 253, 0, 0];
        p.extend_from_slice(&src);
        p.extend_from_slice(&dst);
        Packet::new(p)
    }

    /// The packet waiting on `iface`, if any, without waiting.
    fn ready(fcx: &Cx, iface: &mut fictionet::End) -> Option<Packet> {
        let mut cx = std::task::Context::from_waker(Waker::noop());
        match iface.poll_recv(fcx, &mut cx) {
            Poll::Ready(Ok(p)) => Some(p),
            _ => None,
        }
    }

    fn ip(src: &str, dst: &str, ttl: u8) -> Packet {
        let mut p = fictionet::stdlib::network::ip::packet(
            src.parse().unwrap(),
            dst.parse().unwrap(),
            17,
            &[0; 8],
        )
        .into_vec();
        if p[0] >> 4 == 4 {
            p[8] = ttl;
            ip::set_header_checksum(&mut p[..20]);
        } else {
            p[7] = ttl;
        }
        Packet::new(p)
    }

    #[test]
    fn fallback_survives_default_routes_closing() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let (source_side, mut source) = fictionet::pair();
                let (fallback_side, mut fallback) = fictionet::pair();
                let (default_side, mut default) = fictionet::pair();
                let r = router(&fcx, Vec::new());
                r.add_prefixes(
                    vec!["10.0.0.2/32".parse()?, "2001:db8::2/128".parse()?],
                    source_side,
                );
                let defaults = vec!["0.0.0.0/0".parse()?, "::/0".parse()?];
                r.fallback(fallback_side);
                let destinations = [
                    ("10.0.0.2", "203.0.113.9"),
                    ("2001:db8::2", "2001:db8:99::9"),
                ];
                for (from, to) in destinations {
                    source.send(ip(from, to, 64));
                    let packet = fallback.recv(&fcx).await?;
                    assert_eq!(ip::destination(&packet), Some(to.parse()?));
                }
                r.add_prefixes(defaults, default_side);
                for (from, to) in destinations {
                    source.send(ip(from, to, 64));
                    let packet = default.recv(&fcx).await?;
                    assert_eq!(ip::destination(&packet), Some(to.parse()?));
                }
                drop(default);
                for (from, to) in destinations {
                    source.send(ip(from, to, 64));
                    let packet = fcx
                        .race(
                            Some(fcx.now() + Duration::from_secs(1)),
                            fallback.recv(&fcx),
                        )
                        .await??;
                    assert_eq!(ip::destination(&packet), Some(to.parse()?));
                }
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    /// Two routers whose default routes point at each other: the packet
    /// dies when its TTL or hop limit runs out, the router that drops it
    /// says so, and the sender hears "time exceeded".
    #[test]
    fn a_routing_loop_ends_when_the_ttl_runs_out() {
        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let (r1_s4, mut s4) = fictionet::pair();
                let (r1_s6, mut s6) = fictionet::pair();
                let (r1_r2, r2_r1) = fictionet::pair();
                let (r1_r2_6, r2_r1_6) = fictionet::pair();
                let r1 = router(
                    &fcx,
                    vec![
                        (
                            "10.0.0.2/32".parse()?,
                            Box::new(r1_s4) as Box<dyn Interface>,
                        ),
                        ("fd00::2/128".parse()?, Box::new(r1_s6)),
                        ("0.0.0.0/0".parse()?, Box::new(r1_r2)),
                        ("::/0".parse()?, Box::new(r1_r2_6)),
                    ],
                );
                r1.address("10.0.0.1".parse()?);
                let r2 = router(
                    &fcx,
                    vec![
                        ("0.0.0.0/0".parse()?, Box::new(r2_r1) as Box<dyn Interface>),
                        ("::/0".parse()?, Box::new(r2_r1_6)),
                    ],
                );
                r2.address("fd00:1::1".parse()?);

                // TTL 5: r1 sends it on with 4, r2 with 3, r1 with 2, r2 with
                // 1, and r1 drops it.
                s4.send(ip("10.0.0.2", "192.0.2.1", 5));
                // Hop limit 4: r1, r2, r1, and r2 drops it.
                s6.send(ip("fd00::2", "2001:db8::1", 4));
                fcx.sleep(Duration::from_millis(100)).await?;

                let answer = ready(&fcx, &mut s4).expect("a time exceeded answer");
                assert_eq!(ip::source(&answer[..]), Some("10.0.0.1".parse()?));
                assert_eq!(
                    (answer[9], answer[20], answer[21]),
                    (ip::protocol::ICMP, 11, 0)
                );
                assert!(ready(&fcx, &mut s4).is_none());
                let answer = ready(&fcx, &mut s6).expect("a time exceeded answer");
                assert_eq!(ip::source(&answer[..]), Some("fd00:1::1".parse()?));
                assert_eq!(
                    (answer[6], answer[40], answer[41]),
                    (ip::protocol::ICMPV6, 3, 0)
                );
                // r1 forwarded r2's answer: one hop.
                assert_eq!(answer[7], 63);
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A forwarded packet loses one from its TTL, with a checksum that still
    /// holds. The router's own packets keep theirs.
    #[test]
    fn forwarding_lowers_the_ttl() {
        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let (ra, mut a) = fictionet::pair();
                let (rb, mut b) = fictionet::pair();
                let (rg, mut g) = fictionet::pair();
                let r = router(
                    &fcx,
                    vec![
                        ("10.0.0.2/32".parse()?, Box::new(ra) as Box<dyn Interface>),
                        ("10.0.0.3/32".parse()?, Box::new(rb)),
                        ("10.0.0.1/32".parse()?, Box::new(rg)),
                    ],
                );
                r.address("10.0.0.1".parse()?);
                a.send(ip("10.0.0.2", "10.0.0.3", 64));
                let p = b.recv(&fcx).await?;
                assert_eq!(p[8], 63);
                assert_eq!(ip::checksum(&p[..20]), 0, "the header checksum holds");
                // An expired packet for the router itself is still delivered.
                a.send(ip("10.0.0.2", "10.0.0.1", 1));
                assert_eq!(g.recv(&fcx).await?[8], 1);
                g.send(ip("10.0.0.1", "10.0.0.2", 64));
                assert_eq!(a.recv(&fcx).await?[8], 64);
                // A private router changes nothing, and forwards even TTL 1.
                r.keep_ttl();
                fcx.sleep(Duration::from_millis(1)).await?;
                a.send(ip("10.0.0.2", "10.0.0.3", 1));
                assert_eq!(b.recv(&fcx).await?[8], 1);
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn lan_floods_in_address_order() {
        struct Receiver(u8, Arc<Mutex<Vec<u8>>>);
        impl Interface for Receiver {
            fn poll_recv(
                &mut self,
                _: &Cx,
                _: &mut std::task::Context<'_>,
            ) -> Poll<Result<Packet, fictionet::RecvError>> {
                Poll::Pending
            }

            fn send(&mut self, _: Packet) {
                self.1.lock().push(self.0);
            }
        }

        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |_fcx| async move {
                for _ in 0..128 {
                    let sent = Arc::new(Mutex::new(Vec::new()));
                    let mut members = Members::new();
                    let mut ports = Ports::new(Vec::new());
                    for n in [40, 10, 30, 20, 50] {
                        members.join(
                            &mut ports,
                            Join::Member(
                                Ipv4Addr::new(10, 0, 0, n).into(),
                                Receiver(n, sent.clone()),
                            ),
                        );
                    }
                    members.join(&mut ports, Join::Gateway(Receiver(99, sent.clone())));
                    for dst in [[255; 4], [10, 0, 0, 255], [224, 0, 0, 1]] {
                        members.forward(
                            &mut ports,
                            "10.0.0.0/24".parse()?,
                            2,
                            v4([10, 0, 0, 30], dst),
                        );
                        assert_eq!(*sent.lock(), [10, 20, 40, 50]);
                        sent.lock().clear();
                    }
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn broadcast_and_multicast_addresses_flood() {
        let p = |s: &str| s.parse::<Prefix>().unwrap().canonical();
        let a = |s: &str| s.parse::<IpAddr>().unwrap();
        let lan24 = p("192.168.56.0/24");
        assert!(floods(lan24, a("192.168.56.255")));
        assert!(floods(lan24, a("255.255.255.255")));
        assert!(floods(lan24, a("224.0.0.252")));
        assert!(floods(lan24, a("239.255.255.250")));
        assert!(
            !floods(lan24, a("192.168.56.0")),
            "the network address is an ordinary address"
        );
        assert!(!floods(lan24, a("192.168.56.10")));
        assert!(
            !floods(lan24, a("192.168.57.255")),
            "another subnet's broadcast is unicast here"
        );
        assert!(
            !floods(lan24, a("ff02::1:3")),
            "the other family never floods"
        );
        // A /31 or /32 has no broadcast address.
        assert!(!floods(p("10.0.0.0/31"), a("10.0.0.1")));
        assert!(!floods(p("10.0.0.1/32"), a("10.0.0.1")));
        assert!(floods(p("10.0.0.0/31"), a("255.255.255.255")));
        assert_eq!(p("0.0.0.0/0").broadcast(), Some(Ipv4Addr::BROADCAST));
        // A length past the address is the whole address, so no shift
        // reaches 32.
        assert_eq!(
            Prefix {
                addr: a("10.0.0.1"),
                len: 40
            }
            .canonical(),
            p("10.0.0.1/32")
        );
        assert!(!floods(
            Prefix {
                addr: a("10.0.0.1"),
                len: 40
            }
            .canonical(),
            a("10.0.0.1")
        ));
        let lan6 = p("fd00::/64");
        assert!(floods(lan6, a("ff02::1:3")));
        assert!(!floods(lan6, a("fd00::1")));
        assert!(!floods(lan6, a("224.0.0.252")));
    }

    #[test]
    fn member_addresses_are_unicast_in_the_subnet() {
        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let lan = lan::<Box<dyn Interface>>(&fcx, "192.168.56.0/24".parse()?);
                for bad in [
                    "192.168.57.1",
                    "192.168.56.255",
                    "255.255.255.255",
                    "224.0.0.252",
                    "0.0.0.0",
                    "fd00::1",
                ] {
                    let (end, mut far) = fictionet::pair();
                    let err = lan
                        .add(bad.parse()?, Box::new(end))
                        .unwrap_err()
                        .to_string();
                    assert!(err.contains(bad), "{bad}: {err}");
                    assert_eq!(
                        far.recv(&fcx).await,
                        Err(fictionet::RecvError::Closed),
                        "{bad}: the interface is dropped"
                    );
                }
                let (end, _far) = fictionet::pair();
                lan.add("192.168.56.0".parse()?, Box::new(end))?;
                Ok(())
            },
        ))
        .unwrap();
    }

    /// Once the LAN's task has ended, adding fails and the interface is
    /// dropped.
    #[test]
    fn joining_a_stopped_lan_fails() {
        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let kept = Arc::new(Mutex::new(None::<Lan<Box<dyn Interface>>>));
                let k = kept.clone();
                let r = fcx
                    .region(|fcx| async move {
                        *k.lock() = Some(lan(&fcx, "10.0.0.0/24".parse()?));
                        Err(fictionet::Error::msg("stop"))
                    })
                    .await;
                assert_eq!(r.unwrap_err().to_string(), "stop");
                let lan = kept.lock().take().unwrap();
                let (end, mut far) = fictionet::pair();
                assert_eq!(
                    lan.add("10.0.0.2".parse()?, Box::new(end))
                        .unwrap_err()
                        .to_string(),
                    "the LAN has stopped"
                );
                assert_eq!(far.recv(&fcx).await, Err(fictionet::RecvError::Closed));
                let (end, mut far) = fictionet::pair();
                assert_eq!(
                    lan.gateway(Box::new(end)).unwrap_err().to_string(),
                    "the LAN has stopped"
                );
                assert_eq!(far.recv(&fcx).await, Err(fictionet::RecvError::Closed));
                Ok(())
            },
        ))
        .unwrap();
    }
}

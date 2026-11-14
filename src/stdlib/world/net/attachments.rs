use super::addresses::{Bind, Bindings};
use super::hosts::Machines;
use super::{PROTO_UDP, host_prefix};
use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::layer::Budget;
use fictionet::stdlib::network::ip::{Header, Intake, Reassembly};
use fictionet::stdlib::network::net::{Dropped, Element, ElementId, Ending, Out, Plug, Role};
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::network::{ip, udp};
use fictionet::stdlib::protocols::dhcp;
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::Room;
use fictionet::{Attachment, Cx, Packet};
use std::collections::HashMap;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// A sandbox attached to a network.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Sandbox {
    /// The attachment, numbered from 1 in the order sandboxes attached. A
    /// name and an address can be used again after a sandbox detaches; the
    /// id never is.
    pub id: u64,
    /// Its attachment's name.
    pub name: Arc<str>,
    /// Its IPv4 address, once bound.
    pub addr: Option<Ipv4Addr>,
    /// Its IPv6 address, once bound.
    pub addr_v6: Option<Ipv6Addr>,
}

/// Sandbox addresses, connection numbering and admission budgets.
pub(super) struct Hooks {
    pub(super) refused_observe: Option<super::OnRefused>,
    pub(super) tls_observe: Option<super::OnTls>,
    pub(super) attachment_observe: Option<super::OnAttachment>,
    pub(super) dns_observe: Option<super::OnDns>,

    /// The sandbox that last bound each address. An entry stays after its
    /// sandbox detaches, until another binds the address, so packets and
    /// connections still on their way name the sandbox that sent them.
    pub(super) by_addr: Mutex<HashMap<IpAddr, Sandbox>>,
    /// Each route's prefix ([`Net::route`](super::Net::route)),
    /// with the sandbox that attached there last, which every address in
    /// the prefix that no sandbox binds comes from. One entry per prefix,
    /// kept after its sandbox detaches as `by_addr` keeps its own. A route
    /// keeps nothing per source address, so sources it forwards, spoofed
    /// ones included, leave nothing behind.
    pub(super) routes: Mutex<Vec<(Prefix, Sandbox)>>,
    /// The last connection number given out.
    pub(super) conns: AtomicU64,
    /// The sandboxes attached now, by id, each with its budget.
    pub(super) attached: Mutex<HashMap<u64, Option<Budget>>>,
    /// Where the network has addresses other than at its routes, which
    /// decides what a route carries and so whose a source is.
    pub(super) destinations: Destinations,
}

impl Hooks {
    pub(super) fn refused(&self, now: Instant, packet: &[u8], reason: super::Refusal) {
        let Some(observe) = &self.refused_observe else {
            return;
        };
        let Some(header) = Header::parse(packet) else {
            return;
        };
        let payload = header.payload(packet);
        let ports = matches!(header.protocol, 6 | 17)
            .then(|| payload.get(..4))
            .flatten();
        let conn = fictionet::stdlib::network::ConnInfo {
            sandbox: self.sandbox_of(header.src),
            peer: ports.map(|p| SocketAddr::new(header.src, u16::from_be_bytes([p[0], p[1]]))),
            local: ports.map(|p| SocketAddr::new(header.dst, u16::from_be_bytes([p[2], p[3]]))),
            transport: if header.protocol == 17 {
                fictionet::stdlib::network::Transport::Udp
            } else {
                fictionet::stdlib::network::Transport::Tcp
            },
            ..Default::default()
        };
        observe(&super::RefusedPacket {
            at: now,
            conn,
            from: header.src,
            to: header.dst,
            protocol: header.protocol,
            reason,
        });
    }

    fn attachment(&self, now: Instant, sandbox: Sandbox, change: super::AttachmentChange) {
        if let Some(observe) = &self.attachment_observe {
            observe(&super::AttachmentObservation {
                at: now,
                sandbox,
                change,
            });
        }
    }

    /// The sandbox that bound the address, or the one at the route with
    /// the longest prefix that holds it, when the network routes the
    /// address there ([`Destinations::routes_to`]). `None` for an address
    /// the network has elsewhere: a machine's, a gateway's, or one of the
    /// sandboxes' subnet that no sandbox bound.
    pub(super) fn sandbox_of(&self, addr: IpAddr) -> Option<Sandbox> {
        if let Some(sandbox) = self.by_addr.lock().get(&addr).cloned() {
            return Some(sandbox);
        }
        let (prefix, mut sandbox) = {
            let routes = self.routes.lock();
            let (prefix, sandbox) = longest_route(&routes, addr)?;
            (*prefix, sandbox.clone())
        };
        if !self.destinations.routes_to(prefix, addr) {
            return None;
        }
        sandbox.addr = match addr {
            IpAddr::V4(a) => Some(a),
            _ => None,
        };
        sandbox.addr_v6 = match addr {
            IpAddr::V6(a) => Some(a),
            _ => None,
        };
        Some(sandbox)
    }

    /// The sandbox at the address, or an unnamed sandbox with id zero.
    pub(super) fn sandbox_at(&self, addr: IpAddr) -> Sandbox {
        self.sandbox_of(addr).unwrap_or_else(|| Sandbox {
            id: 0,
            name: Arc::from(""),
            addr: match addr {
                IpAddr::V4(a) => Some(a),
                _ => None,
            },
            addr_v6: match addr {
                IpAddr::V6(a) => Some(a),
                _ => None,
            },
        })
    }

    /// The budget of the sandbox with id `id`, while it is attached.
    pub(super) fn budget(&self, id: u64) -> Option<Budget> {
        self.attached.lock().get(&id).cloned().flatten()
    }

    pub(super) fn next_conn(&self) -> u64 {
        self.conns.fetch_add(1, Ordering::Relaxed) + 1
    }
}

/// Attachment ownership, identity and routing, with transport cleanup supplied
/// by the network. It cannot resolve names or install host services.
pub(super) struct Context {
    pub(super) bindings: Bindings,
    pub(super) hooks: Arc<Hooks>,
    pub(super) sandbox_budget: usize,
    pub(super) egress: Option<Arc<super::Egress>>,
    pub(super) wires: super::Wires,
    pub(super) abort_peers: Arc<PeerAbort>,
}

/// Resets every connection whose peer address the argument accepts.
pub(super) type PeerAbort = dyn Fn(&dyn Fn(IpAddr) -> bool) + Send + Sync;

/// Where the network has addresses other than at its routes: the
/// sandboxes' subnets, the gateways, the prefixes of the LANs and the
/// routes, and the machines. A route carries only sources the network has
/// nowhere else ([`routes_to`](Destinations::routes_to)), and a
/// reassembly's answers go to hosts.
pub(super) struct Destinations {
    pub(super) subnets: Vec<Prefix>,
    pub(super) gateways: Vec<IpAddr>,
    pub(super) trusted: Vec<Prefix>,
    pub(super) machines: Machines,
}

impl Context {
    /// A sandbox attached at a route of `prefixes`
    /// ([`Net::route`](super::Net::route)): its filter, an element the
    /// fabric opens, joins the router in a route for `prefixes`, and
    /// passes on only packets from addresses the network routes back to
    /// it ([`Kind::Routed`]).
    pub(super) fn attach_routed(
        self: &Arc<Self>,
        fcx: &Cx,
        sandbox: Attachment,
        prefixes: Vec<Prefix>,
    ) {
        let owner = self.bindings.new_owner();
        self.hooks.attached.lock().insert(owner, None);
        let name: Arc<str> = Arc::from(sandbox.name());
        let me = Sandbox {
            id: owner,
            name: name.clone(),
            addr: None,
            addr_v6: None,
        };
        let mut routes = self.hooks.routes.lock();
        for &prefix in &prefixes {
            match routes.iter_mut().find(|(p, _)| *p == prefix) {
                Some((_, last)) => *last = me.clone(),
                None => routes.push((prefix, me.clone())),
            }
        }
        drop(routes);
        self.hooks
            .attachment(fcx.now(), me, super::AttachmentChange::Attached);
        let filter = SandboxFilter::new(
            self,
            owner,
            name,
            fcx.now(),
            Kind::Routed {
                prefixes: prefixes.clone(),
            },
        );
        let router = self.wires.router;
        self.wires
            .sandbox(fcx, sandbox.into(), router, Role::Route(prefixes), filter);
    }

    /// A member sandbox attached, taken with `budget`: its filter, an
    /// element the fabric opens, joins its LAN at its address and passes
    /// everything ([`Kind::Member`]).
    pub(super) fn attach_member(
        self: &Arc<Self>,
        fcx: &Cx,
        name: &str,
        segment: ElementId,
        addr: IpAddr,
        sandbox: Attachment,
        budget: Budget,
    ) {
        let owner = attached(self, fcx, &sandbox, budget, Some(addr));
        let me = Sandbox {
            id: owner,
            name: Arc::from(name),
            addr: if let IpAddr::V4(a) = addr {
                Some(a)
            } else {
                None
            },
            addr_v6: if let IpAddr::V6(a) = addr {
                Some(a)
            } else {
                None
            },
        };
        self.hooks.by_addr.lock().insert(addr, me);
        let filter = SandboxFilter::new(
            self,
            owner,
            Arc::from(name),
            fcx.now(),
            Kind::Member { addr },
        );
        self.wires
            .sandbox(fcx, sandbox.into(), segment, Role::Member(addr), filter);
    }

    /// A sandbox on the sandboxes' subnet, taken with `budget`: its
    /// filter, an element the fabric opens, joins the router in a route
    /// with no prefix yet, and asks for each address the sandbox binds
    /// ([`Kind::Subnet`]).
    pub(super) fn attach_subnet(self: &Arc<Self>, fcx: &Cx, sandbox: Attachment, budget: Budget) {
        let owner = attached(self, fcx, &sandbox, budget, None);
        let name: Arc<str> = Arc::from(sandbox.name());
        let filter = SandboxFilter::new(
            self,
            owner,
            name,
            fcx.now(),
            Kind::Subnet {
                bound: None,
                bound6: None,
                reassembly: Reassembly::default(),
            },
        );
        let router = self.wires.router;
        self.wires
            .sandbox(fcx, sandbox.into(), router, Role::Route(Vec::new()), filter);
    }
}

/// The route in `routes` with the longest prefix that holds `addr`, as the
/// router picks one.
fn longest_route(routes: &[(Prefix, Sandbox)], addr: IpAddr) -> Option<&(Prefix, Sandbox)> {
    routes
        .iter()
        .filter(|(p, _)| p.contains(addr))
        .max_by_key(|(p, _)| p.len)
}

/// Whether no router forwards from or to `addr`: an IPv4 address in
/// 0.0.0.0/8, 127.0.0.0/8 or 240.0.0.0/4 (which holds the limited
/// broadcast), or an IPv6 unspecified or loopback address, none of them
/// forwardable (RFC 6890), or a multicast address, which is never a
/// source (RFC 1122 section 3.2.1.3, RFC 4291 section 2.7).
fn martian(addr: IpAddr) -> bool {
    match addr {
        IpAddr::V4(a) => {
            let first = a.octets()[0];
            first == 0 || first == 127 || first >= 224
        }
        IpAddr::V6(a) => a.is_unspecified() || a.is_loopback() || a.is_multicast(),
    }
}

/// A UDP packet with correct checksums.
pub(super) fn udp_packet(
    src: Ipv4Addr,
    sport: u16,
    dst: Ipv4Addr,
    dport: u16,
    data: &[u8],
) -> Packet {
    let len = udp::encoded_len(src.into(), dst.into(), data.len())
        .expect("a DHCP reply fits one IPv4 packet");
    let mut u = vec![0; len];
    udp::encode(
        SocketAddr::new(src.into(), sport),
        SocketAddr::new(dst.into(), dport),
        data,
        &mut u,
    )
    .expect("a checked UDP length fits");
    ip::packet(src.into(), dst.into(), PROTO_UDP, &u)
}

/// If `packet` (with header `h`) is for the DHCP server (UDP port 67 at the
/// broadcast address or the gateway), its message, or `Some(None)` if
/// its UDP envelope or message is invalid. `None` for every other packet.
fn to_dhcp_server(packet: &[u8], h: &Header, gateway: Ipv4Addr) -> Option<Option<dhcp::Message>> {
    if h.protocol != PROTO_UDP || h.fragment.is_some() {
        return None;
    }
    let dst = h.dst;
    if dst != IpAddr::V4(Ipv4Addr::BROADCAST) && dst != IpAddr::V4(gateway) {
        return None;
    }
    let u = h.payload(packet);
    if u.len() < 4 || u16::from_be_bytes([u[2], u[3]]) != dhcp::SERVER_PORT {
        return None;
    }
    let Some(u) = udp::Datagram::parse(u) else {
        return Some(None);
    };
    if !u.checksum_ok(h.src, h.dst) {
        return Some(None);
    }
    Some(dhcp::Message::parse(u.payload()).ok())
}

/// `sandbox` attached, behind a filter or as a LAN member: it gets an id,
/// and `budget`, which it was taken with and which pays for its packets,
/// goes with it, and `net.attached` is recorded. Returns its id.
fn attached(
    context: &Arc<Context>,
    fcx: &Cx,
    sandbox: &Attachment,
    budget: Budget,
    fixed: Option<IpAddr>,
) -> u64 {
    let name: Arc<str> = Arc::from(sandbox.name());
    let owner = context.bindings.new_owner();
    context.hooks.attached.lock().insert(owner, Some(budget));
    context.hooks.attachment(
        fcx.now(),
        Sandbox {
            id: owner,
            name,
            addr: fixed.and_then(|addr| match addr {
                IpAddr::V4(a) => Some(a),
                IpAddr::V6(_) => None,
            }),
            addr_v6: fixed.and_then(|addr| match addr {
                IpAddr::V6(a) => Some(a),
                IpAddr::V4(_) => None,
            }),
        },
        super::AttachmentChange::Attached,
    );
    owner
}

/// One sandbox's filter: an element of the world's network, which the
/// fabric opens as the sandbox attaches, between the sandbox's end
/// ([`Role::Attachment`]) and its way out, a router's route or a LAN's
/// member ([`Role::Gateway`] on its side). What comes in at its way out
/// goes to the sandbox as it is; what the sandbox sends is filtered as its
/// [`Kind`] says.
///
/// When the sandbox's end closes, it detaches: its connections are reset,
/// its addresses freed, and `net.detached` recorded, and the fabric drops
/// it with its route. Dropped before that, as when the fabric ends, it
/// detaches as it goes.
pub struct SandboxFilter {
    context: Arc<Context>,
    /// The attachment's id.
    owner: u64,
    /// Its attachment name.
    name: Arc<str>,
    /// Its plug to the router or the LAN.
    way_out: Option<Plug>,
    /// The plug of the sandbox's end.
    sandbox: Option<Plug>,
    kind: Kind,
    /// It has detached.
    gone: bool,
    /// The last time it was called at: when it detaches if it is dropped,
    /// which gives it no time.
    seen: Instant,
}

/// What a sandbox's filter does with what the sandbox sends.
pub(super) enum Kind {
    /// A sandbox on the sandboxes' subnet: it binds addresses by DHCP or
    /// by the first packet from each, and only packets from those reach
    /// the network, whole, as the egress policy allows; the router routes
    /// each address it binds to it.
    Subnet {
        bound: Option<Ipv4Addr>,
        bound6: Option<Ipv6Addr>,
        reassembly: Reassembly,
    },
    /// A sandbox at a route ([`Net::route`](super::Net::route)): it passes
    /// on only packets from addresses the network routes back to it, as a
    /// router with strict reverse-path forwarding does (RFC 3704 section
    /// 2.2). A route open to the internet carries packets with any source
    /// but a martian one, such as a loopback, multicast or broadcast
    /// address, which no router forwards. One that claims an address the
    /// network has elsewhere, such as a sandbox's or a host's, is dropped
    /// too: answers to it would go there. It keeps no state per source.
    Routed { prefixes: Vec<Prefix> },
    /// A LAN member at its address: everything passes.
    Member { addr: IpAddr },
}

impl SandboxFilter {
    fn new(
        context: &Arc<Context>,
        owner: u64,
        name: Arc<str>,
        now: Instant,
        kind: Kind,
    ) -> SandboxFilter {
        SandboxFilter {
            context: context.clone(),
            owner,
            name,
            way_out: None,
            sandbox: None,
            kind,
            gone: false,
            seen: now,
        }
    }

    /// The sandbox, as the network's hooks name it.
    fn me(&self) -> Sandbox {
        let (addr, addr_v6) = self.addrs();
        Sandbox {
            id: self.owner,
            name: self.name.clone(),
            addr,
            addr_v6,
        }
    }

    /// The addresses it has: those it bound, or a member's own.
    fn addrs(&self) -> (Option<Ipv4Addr>, Option<Ipv6Addr>) {
        match &self.kind {
            Kind::Subnet { bound, bound6, .. } => (*bound, *bound6),
            Kind::Routed { .. } => (None, None),
            Kind::Member {
                addr: IpAddr::V4(a),
            } => (Some(*a), None),
            Kind::Member {
                addr: IpAddr::V6(a),
            } => (None, Some(*a)),
        }
    }

    /// Detaches, once: resets its connections, frees what it held, and
    /// records `net.detached` at `now`, with the frames its sandbox sent
    /// that were `dropped` before the network could read them.
    fn detach(&mut self, now: Instant, dropped: Dropped) {
        if std::mem::replace(&mut self.gone, true) {
            return;
        }
        let context = self.context.clone();
        let hooks = &context.hooks;
        hooks.attached.lock().remove(&self.owner);
        match &mut self.kind {
            Kind::Routed { prefixes } => {
                // The connections of every peer the route carried: the
                // sources the network routes to it, as they are now.
                let sources = hooks.destinations.sources(std::mem::take(prefixes));
                (context.abort_peers)(&sources);
            }
            Kind::Subnet { .. } | Kind::Member { .. } => {
                // A subnet sandbox's addresses are its leases.
                let (bound, bound6) = match self.kind {
                    Kind::Subnet { .. } => {
                        let bound = context.bindings.bound(self.owner);
                        (bound.v4, bound.v6)
                    }
                    _ => self.addrs(),
                };
                let addrs: Vec<IpAddr> = bound
                    .map(IpAddr::V4)
                    .into_iter()
                    .chain(bound6.map(IpAddr::V6))
                    .collect();
                if !addrs.is_empty() {
                    (context.abort_peers)(&|peer| addrs.contains(&peer));
                }
                context.bindings.release(self.owner);
            }
        }
        hooks.attachment(
            now,
            self.me(),
            super::AttachmentChange::Detached { dropped },
        );
    }

    /// Takes what the sandbox sent, as its kind says.
    fn sent(&mut self, now: Instant, packet: Packet, out: &mut Out) {
        let Some(way_out) = self.way_out else { return };
        match &self.kind {
            Kind::Member { .. } => out.send(way_out, packet),
            Kind::Routed { prefixes } => {
                let destinations = &self.context.hooks.destinations;
                let passes = ip::source(&packet)
                    .is_some_and(|src| prefixes.iter().any(|p| destinations.routes_to(*p, src)));
                if passes {
                    out.send(way_out, packet);
                }
            }
            Kind::Subnet { .. } => match ip::version(&packet) {
                Some(6) => self.sent_v6(now, packet, out),
                _ => self.sent_v4(now, packet, out),
            },
        }
    }

    /// Sends `packet` back to the sandbox.
    fn back(&self, packet: Packet, out: &mut Out) {
        if let Some(sandbox) = self.sandbox {
            out.send(sandbox, packet);
        }
    }

    /// Notes that the sandbox bound `addr`, and asks the router to route
    /// it here.
    fn bound_now(&mut self, now: Instant, addr: IpAddr, by_dhcp: bool, out: &mut Out) {
        let Kind::Subnet { bound, bound6, .. } = &mut self.kind else {
            return;
        };
        match addr {
            IpAddr::V4(a) => *bound = Some(a),
            IpAddr::V6(a) => *bound6 = Some(a),
        }
        if let Some(way_out) = self.way_out {
            out.route(way_out, vec![host_prefix(addr)]);
        }
        let sandbox = self.me();
        let mut by_addr = self.context.hooks.by_addr.lock();
        for a in sandbox
            .addr
            .map(IpAddr::V4)
            .into_iter()
            .chain(sandbox.addr_v6.map(IpAddr::V6))
        {
            by_addr.insert(a, sandbox.clone());
        }
        drop(by_addr);
        self.context
            .hooks
            .attachment(now, sandbox, super::AttachmentChange::Bound { by_dhcp });
    }

    fn sent_v4(&mut self, now: Instant, packet: Packet, out: &mut Out) {
        let context = self.context.clone();
        let gateway = context.bindings.subnet.gateway;
        let Some(h) = Header::parse(&packet).filter(|h| h.src.is_ipv4()) else {
            return;
        };
        let (IpAddr::V4(src), IpAddr::V4(dst)) = (h.src, h.dst) else {
            return;
        };
        let (bound, _) = self.addrs();
        if let Some(message) = to_dhcp_server(&packet, &h, gateway) {
            let Some(message) = message else { return };
            let inform_first = bound.is_none()
                && message.message_type() == Some(dhcp::INFORM)
                && context.bindings.may_bind(self.owner, src);
            if !(src.is_unspecified() || Some(src) == bound || inform_first) {
                return;
            }
            let (reply, new) = context.bindings.dhcp(self.owner, src, &message);
            if let Some(a) = new {
                self.bound_now(now, a.into(), true, out);
            }
            if let Some(reply) = reply {
                self.back(reply, out);
            }
            return;
        }
        match bound {
            Some(a) if a == src => {}
            Some(_) => {
                return;
            }
            None => {
                if context.bindings.bind(self.owner, src) != Bind::New {
                    return;
                }
                self.bound_now(now, src.into(), false, out);
            }
        }
        if dst.is_broadcast() || dst.is_multicast() || dst.is_unspecified() {
            return;
        }
        if context.bindings.subnet.contains(dst) && dst != gateway {
            return;
        }
        self.forward(now, packet, out);
    }

    fn sent_v6(&mut self, now: Instant, packet: Packet, out: &mut Out) {
        let context = self.context.clone();
        let Some(subnet) = context.bindings.subnet6 else {
            return;
        };
        let Some(h) = Header::parse(&packet).filter(|h| h.src.is_ipv6()) else {
            return;
        };
        let (IpAddr::V6(src), IpAddr::V6(dst)) = (h.src, h.dst) else {
            return;
        };
        if dst.is_multicast() || dst.is_unspecified() {
            return;
        }
        let (_, bound6) = self.addrs();
        match bound6 {
            Some(a) if a == src => {}
            Some(_) => {
                return;
            }
            None => {
                if context.bindings.bind6(self.owner, src) != Bind::New {
                    return;
                }
                self.bound_now(now, src.into(), false, out);
            }
        }
        if subnet.contains(dst) && dst != subnet.gateway {
            return;
        }
        self.forward(now, packet, out);
    }

    /// Answers the packets whose reassembly timed out after their first
    /// fragment came, with ICMP Time Exceeded, code 1 (RFC 1122 section
    /// 3.3.2, RFC 8200 section 4.5), when they were for a host the world
    /// plays (the gateway or a machine): those hosts see their packets only
    /// whole, through this filter, so it answers for them, as it answers a
    /// refused packet for them. A packet bound anywhere else goes
    /// silently: no host there saw its fragments, and this filter is not a
    /// host. Then asks to be woken when the next reassembly expires.
    fn timed_out(&mut self, out: &mut Out) {
        let Kind::Subnet { reassembly, .. } = &mut self.kind else {
            return;
        };
        let mut answers = Vec::new();
        while let Some(first) = reassembly.take_expired() {
            if self.context.hooks.destinations.is_host(&first)
                && let Some(answer) = ip::reassembly_time_exceeded(&first)
            {
                answers.push(answer);
            }
        }
        if let Some(at) = reassembly.next_expiry() {
            out.wake_at(at);
        }
        for answer in answers {
            self.back(answer, out);
        }
    }

    /// Sends on `packet`, a bound sandbox's, once whole and as the egress
    /// policy allows.
    fn forward(&mut self, now: Instant, packet: Packet, out: &mut Out) {
        let Kind::Subnet { reassembly, .. } = &mut self.kind else {
            return;
        };
        let intake = reassembly.push(packet.into_chunk(), now);
        self.timed_out(out);
        let packet = match intake {
            Intake::Whole(p) => Packet::from_chunk(p),
            Intake::Waiting | Intake::Discarded => return,
            Intake::Refused { packet, answer } => {
                if !self.context.hooks.destinations.is_host(&packet) {
                    Packet::from_chunk(packet)
                } else {
                    if let Some(answer) = answer {
                        self.back(Packet::from_chunk(answer), out);
                    }
                    return;
                }
            }
        };
        if let Some(allow) = &self.context.egress {
            let Some(header) = Header::parse_whole(&packet) else {
                return;
            };
            let gateway = header.dst == IpAddr::V4(self.context.bindings.subnet.gateway)
                || self
                    .context
                    .bindings
                    .subnet6
                    .is_some_and(|subnet| header.dst == IpAddr::V6(subnet.gateway));
            if !gateway
                && let Some(port) = header.dst_port(&packet)
                && !allow(SocketAddr::new(header.dst, port))
            {
                self.context
                    .hooks
                    .refused(now, &packet, super::Refusal::Policy);
                return;
            }
        }
        if let Some(way_out) = self.way_out {
            out.send(way_out, packet);
        }
    }
}

impl Element for SandboxFilter {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        _: &mut Room<'_>,
        out: &mut Out,
    ) {
        self.seen = now;
        if Some(from) == self.sandbox {
            self.sent(now, packet, out);
        } else {
            self.back(packet, out);
        }
    }

    fn on_wake(&mut self, now: Instant, _: &mut Room<'_>, out: &mut Out) {
        self.seen = now;
        if let Kind::Subnet { reassembly, .. } = &mut self.kind {
            reassembly.expire(now);
        }
        self.timed_out(out);
    }

    fn plug(&mut self, plug: Plug, role: Role, _: &mut Out) -> bool {
        match role {
            Role::Gateway if self.way_out.is_none() => self.way_out = Some(plug),
            Role::Attachment if self.sandbox.is_none() => self.sandbox = Some(plug),
            _ => return false,
        }
        true
    }

    fn closed(&mut self, now: Instant, plug: Plug, ending: &Ending) {
        self.seen = now;
        if Some(plug) == self.sandbox {
            self.sandbox = None;
            self.detach(now, ending.dropped);
        }
        if Some(plug) == self.way_out {
            self.way_out = None;
        }
    }
}

impl Drop for SandboxFilter {
    /// A filter dropped before its sandbox's end closed, as when the
    /// fabric ends, detaches as it goes, at the last time it saw.
    fn drop(&mut self) {
        self.detach(self.seen, Dropped::default());
    }
}

impl Destinations {
    /// Whether the network routes `addr` to the route at `prefix`: it is in
    /// `prefix`, it is no martian, and no subnet, gateway, machine or route
    /// with a longer prefix has it.
    pub(super) fn routes_to(&self, prefix: Prefix, addr: IpAddr) -> bool {
        self.routes_to_among(prefix, addr, &|a| self.machines.contains(a))
    }

    /// [`routes_to`](Self::routes_to), with `machine` saying which
    /// addresses machines have: the machines now, or a copy of them.
    fn routes_to_among(
        &self,
        prefix: Prefix,
        addr: IpAddr,
        machine: &dyn Fn(IpAddr) -> bool,
    ) -> bool {
        prefix.contains(addr)
            && !martian(addr)
            && !self.subnets.iter().any(|s| s.contains(addr))
            && !self.is_gateway(addr)
            && !self
                .trusted
                .iter()
                .any(|p| p.len > prefix.len && p.contains(addr))
            && !machine(addr)
    }

    /// The sources a route at `prefixes` carries, decided against a copy
    /// of the machines' addresses taken now, for a caller that asks about
    /// many peers with the endpoints locked.
    pub(super) fn sources(&self, prefixes: Vec<Prefix>) -> impl Fn(IpAddr) -> bool + '_ {
        let machines = self.machines.addresses();
        move |addr| {
            prefixes
                .iter()
                .any(|p| self.routes_to_among(*p, addr, &|a| machines.contains(&a)))
        }
    }

    /// Whether `dst` is the gateway, or a LAN's DNS address.
    fn is_gateway(&self, dst: IpAddr) -> bool {
        self.gateways.contains(&dst)
    }

    /// Whether `p` is for the gateway or a machine.
    fn is_host(&self, p: &[u8]) -> bool {
        let Some(dst) = ip::destination(p) else {
            return false;
        };
        self.is_gateway(dst) || self.machines.contains(dst)
    }
}

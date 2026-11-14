//! The network proc in a world that forks, driven by its owner through
//! attachments, and in an async run, driven by tasks through pairs.

use std::net::SocketAddr;

use fictionet::stdlib::layer::{ByteStream, Datagrams};
use fictionet::stdlib::network::tcp::NoSegments;
use fictionet::stdlib::network::{Flow, MachineId, NetState, Network, Port, Protocol, ip};
use fictionet::stdlib::{NoStack, Proc, Procs};
use fictionet::world::{AttachId, Input, LinkEnd, LinkView, Turn, World};
use fictionet::{Packet, Seed};
use fictionet_buf::{Fork, Table};

use super::super::route::Prefix;
use super::*;

/// A world's state with the stdlib's network in it.
#[derive(Default, Fork)]
struct Wired {
    network: NetState,
    /// Where each test machine listens.
    listening: Table<MachineId, SocketAddr>,
    /// The connections a test machine opened.
    opened: u32,
    /// The segments its connections took.
    segments: u32,
    /// The packets a test machine's connections sent, as the machine saw
    /// them leave.
    departed: u32,
    /// A test machine keeps what its connections send from leaving.
    withhold: bool,
    /// The keys the world keeps a [`Tap`] under, for the fabric to open.
    taps: Table<ElementKey, ()>,
    /// The keys the world keeps an [`Eager`] under, for the fabric to open.
    eager: Table<ElementKey, ()>,
    /// The keys the world keeps a one-second delay under, for the fabric
    /// to open.
    shapers: Table<ElementKey, ()>,
}

impl Network for Wired {
    type Connection = ();
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

/// The procs of a world with a net, whose own procs ring it.
struct Kinds;

impl Procs for Kinds {
    type Own = Ring;
    type Stack = NoStack<ByteStream>;
    type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
    type Factory = fictionet::stdlib::network::tcp::Native;
    type Segments = NoSegments;
    type Wake = ();
    type Socket = NoStack<Datagrams<SocketAddr>>;
    type Element = Elem;
    type Machine = NoMachine;
}

impl From<Ring> for Proc<Kinds> {
    fn from(ring: Ring) -> Proc<Kinds> {
        Proc::Own(ring)
    }
}

type Wiring = World<Wired, Proc<Kinds>>;

/// A UDP packet from `src` to `dst` with a TTL or hop limit of `ttl`.
fn packet(src: &str, dst: &str, ttl: u8) -> Packet {
    let mut p = ip::packet(src.parse().unwrap(), dst.parse().unwrap(), 17, &[0; 8]).into_vec();
    if p[0] >> 4 == 4 {
        p[8] = ttl;
        ip::set_header_checksum(&mut p[..20]);
    } else {
        p[7] = ttl;
    }
    Packet::new(p)
}

/// A packet's TTL or hop limit.
fn ttl(packet: &Packet) -> u8 {
    if packet[0] >> 4 == 4 {
        packet[8]
    } else {
        packet[7]
    }
}

fn prefix(text: &str) -> Prefix {
    text.parse().unwrap()
}

/// Attaches a sandbox called `name`, and returns it and its world end.
fn attach(world: &mut Wiring, name: &str) -> (AttachId, LinkEnd) {
    let payer = world.budget(1 << 24);
    let id = world.attach(name, 1500, payer).unwrap();
    (id, world.end(id).unwrap())
}

/// Sends `frame` in from `from`, and steps the world.
fn send(world: &mut Wiring, from: AttachId, frame: Packet) {
    world
        .input(Input::Packet {
            attachment: from,
            frame,
        })
        .unwrap();
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
}

/// Every frame waiting for `id`.
fn taken(world: &mut Wiring, id: AttachId) -> Vec<Packet> {
    std::iter::from_fn(|| world.egress(id)).collect()
}

/// The destinations of every frame waiting for `id`.
fn destinations(world: &mut Wiring, id: AttachId) -> Vec<std::net::IpAddr> {
    taken(world, id)
        .iter()
        .map(|p| ip::destination(p).unwrap())
        .collect()
}

/// A world with three sandboxes on one router: `a` at 10.0.0.1, `b` for
/// the rest of 10.0.0.0/24, and `c` for everything else.
fn routed() -> (Wiring, FabricId, ElementId, [AttachId; 3]) {
    let mut world = Wiring::new(Wired::default());
    let (a, a_end) = attach(&mut world, "a");
    let (b, b_end) = attach(&mut world, "b");
    let (c, c_end) = attach(&mut world, "c");
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    assert!(net.plug(router, a_end, Role::Route(vec![prefix("10.0.0.1/32")])));
    assert!(net.plug(router, b_end, Role::Route(vec![prefix("10.0.0.0/24")])));
    assert!(net.plug(router, c_end, Role::Fallback));
    let id = start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    (world, id, router, [a, b, c])
}

/// Calls `f` with the room of a task's step in a run, for a test that
/// calls an element by hand.
pub(super) fn with_room(f: impl FnOnce(&mut Room<'_>) + Send + 'static) {
    fictionet::block_on(fictionet::run(Seed::from_u64(0), |fcx| async move {
        fcx.run
            .lend
            .borrow(|env| f(&mut env.room()))
            .expect("a task's step");
        Ok(())
    }))
    .unwrap();
}

#[test]
fn a_route_plug_with_no_prefix_yet_carries_what_comes_in_and_gets_only_its_later_prefixes() {
    with_room(|room| {
        let now = fictionet::time::Instant::ZERO;
        let mut router = Router::new().keep_ttl();
        let mut out = Out::default();
        let (early, fallback, other) = (Plug(0), Plug(1), Plug(2));
        assert!(router.plug(early, Role::Route(Vec::new()), &mut out));
        assert!(router.plug(fallback, Role::Fallback, &mut out));
        assert!(out.unplugged.is_empty());
        // What comes in at it goes on; nothing is routed to it yet.
        let p = packet("10.0.0.5", "192.0.2.1", 64);
        router.forward(now, early, p, room, &mut out);
        let p = packet("192.0.2.1", "10.0.0.5", 64);
        router.forward(now, fallback, p, room, &mut out);
        let went: Vec<Plug> = out.sent.drain(..).map(|(plug, _)| plug).collect();
        assert_eq!(went, [fallback, fallback]);
        // A later route for it gives it exactly its prefixes.
        assert!(router.plug(early, Role::Route(vec![prefix("10.0.0.5/32")]), &mut out));
        let p = packet("192.0.2.1", "10.0.0.5", 64);
        router.forward(now, fallback, p, room, &mut out);
        let p = packet("192.0.2.1", "10.0.0.6", 64);
        router.forward(now, fallback, p, room, &mut out);
        let went: Vec<Plug> = out.sent.drain(..).map(|(plug, _)| plug).collect();
        assert_eq!(went, [early, fallback]);
        // Once its routes all move away, it is unplugged.
        assert!(router.plug(other, Role::Route(vec![prefix("10.0.0.5/32")]), &mut out));
        assert_eq!(out.unplugged, [early]);
    });
}

#[test]
fn a_router_sends_each_packet_by_its_best_prefix_and_lowers_its_ttl() {
    let (mut world, _, _, [a, b, c]) = routed();
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 64));
    send(&mut world, b, packet("10.0.0.9", "10.0.0.1", 64));
    send(&mut world, a, packet("10.0.0.1", "198.51.100.7", 64));
    let to_b = taken(&mut world, b);
    assert_eq!(to_b.len(), 1);
    assert_eq!(ip::destination(&to_b[0]), Some("10.0.0.9".parse().unwrap()));
    assert_eq!(ttl(&to_b[0]), 63);
    assert_eq!(
        destinations(&mut world, a),
        ["10.0.0.1".parse::<std::net::IpAddr>().unwrap()]
    );
    assert_eq!(
        destinations(&mut world, c),
        ["198.51.100.7".parse::<std::net::IpAddr>().unwrap()]
    );
    // A packet whose TTL runs out goes nowhere, and a router with no
    // address answers nothing.
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 1));
    for id in [a, b, c] {
        assert!(taken(&mut world, id).is_empty());
    }
}

#[test]
fn a_fork_of_a_world_with_a_net_forwards_on_its_own() {
    let (mut world, _, _, [a, b, _]) = routed();
    let mut fork = world.fork();
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 64));
    assert!(
        taken(&mut fork, b).is_empty(),
        "what the original forwards stays in the original"
    );
    assert_eq!(taken(&mut world, b).len(), 1);
    send(&mut fork, a, packet("10.0.0.1", "10.0.0.8", 64));
    assert_eq!(
        destinations(&mut fork, b),
        ["10.0.0.8".parse::<std::net::IpAddr>().unwrap()]
    );
    assert!(taken(&mut world, b).is_empty());
}

#[test]
fn an_attachment_the_owner_makes_while_the_net_runs_joins_it() {
    let (mut world, id, router, [a, _, c]) = routed();
    let (d, d_end) = attach(&mut world, "d");
    change(
        &mut world,
        id,
        Change::Plug {
            element: router,
            end: d_end,
            role: Role::Route(vec![prefix("192.0.2.0/24")]),
        },
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, a, packet("10.0.0.1", "192.0.2.5", 64));
    assert_eq!(
        destinations(&mut world, d),
        ["192.0.2.5".parse::<std::net::IpAddr>().unwrap()]
    );
    assert!(taken(&mut world, c).is_empty(), "the new route is better");
}

#[test]
fn an_end_a_proc_rings_in_joins_the_net() {
    let (mut world, id, router, [a, _, _]) = routed();
    let (d, d_end) = attach(&mut world, "d");
    world.spawn(
        None,
        Ring::new(
            id,
            Change::Plug {
                element: router,
                end: d_end,
                role: Role::Route(vec![prefix("2001:db8::/32")]),
            },
        ),
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, a, packet("2001:db8:1::1", "2001:db8::5", 64));
    assert_eq!(
        destinations(&mut world, d),
        ["2001:db8::5".parse::<std::net::IpAddr>().unwrap()]
    );
}

#[test]
fn a_route_moved_to_a_new_end_closes_the_old_one_and_a_closed_end_loses_its_routes() {
    let (mut world, id, router, [a, b, c]) = routed();
    let (d, d_end) = attach(&mut world, "d");
    change(
        &mut world,
        id,
        Change::Plug {
            element: router,
            end: d_end,
            role: Role::Route(vec![prefix("10.0.0.0/24")]),
        },
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert!(!world.wants(b), "b's end was closed with its last route");
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 64));
    assert_eq!(destinations(&mut world, d).len(), 1);
    world.detach(d);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 64));
    assert_eq!(
        destinations(&mut world, c),
        ["10.0.0.9".parse::<std::net::IpAddr>().unwrap()],
        "with d gone, its prefix falls back"
    );
}

#[test]
fn a_net_takes_a_turn_from_one_end_at_a_time_and_goes_on_in_the_same_step() {
    let (mut world, _, _, [a, b, _]) = routed();
    let frames = 3 * TURN + 1;
    for _ in 0..frames {
        world
            .input(Input::Packet {
                attachment: a,
                frame: packet("10.0.0.1", "10.0.0.9", 64),
            })
            .unwrap();
    }
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!(taken(&mut world, b).len(), frames);
}

/// A world with a LAN of three members and a gateway, each a sandbox.
fn lan() -> (Wiring, [AttachId; 4]) {
    let mut world = Wiring::new(Wired::default());
    let mut net = Fabric::new();
    let lan = net.add(Lan::new(prefix("192.168.56.0/24")));
    let mut ids = Vec::new();
    for (name, role) in [
        ("m30", Role::Member("192.168.56.30".parse().unwrap())),
        ("m10", Role::Member("192.168.56.10".parse().unwrap())),
        ("m20", Role::Member("192.168.56.20".parse().unwrap())),
        ("gateway", Role::Gateway),
    ] {
        let (id, end) = attach(&mut world, name);
        assert!(net.plug(lan, end, role));
        ids.push(id);
    }
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    (world, ids.try_into().unwrap())
}

#[test]
fn a_lan_floods_broadcasts_to_its_other_members_and_sends_the_rest_where_it_belongs() {
    let (mut world, [m30, m10, m20, gateway]) = lan();
    send(
        &mut world,
        m10,
        packet("192.168.56.10", "192.168.56.255", 64),
    );
    assert_eq!(taken(&mut world, m30).len(), 1);
    assert_eq!(taken(&mut world, m20).len(), 1);
    assert!(taken(&mut world, m10).is_empty(), "not back to the sender");
    assert!(
        taken(&mut world, gateway).is_empty(),
        "not out of the subnet"
    );
    send(
        &mut world,
        m10,
        packet("192.168.56.10", "192.168.56.20", 64),
    );
    let to_m20 = taken(&mut world, m20);
    assert_eq!(to_m20.len(), 1);
    assert_eq!(ttl(&to_m20[0]), 64, "a LAN changes no packet");
    send(&mut world, m10, packet("192.168.56.10", "203.0.113.1", 64));
    assert_eq!(taken(&mut world, gateway).len(), 1);
    send(
        &mut world,
        gateway,
        packet("203.0.113.1", "192.168.56.30", 64),
    );
    assert_eq!(taken(&mut world, m30).len(), 1);
}

#[test]
fn a_lan_refuses_a_member_that_is_not_a_unicast_address_of_its_subnet() {
    let mut world = Wiring::new(Wired::default());
    let mut net: Fabric = Fabric::new();
    let lan = net.add(Lan::new(prefix("192.168.56.0/24")));
    for addr in ["192.168.57.1", "192.168.56.255", "224.0.0.1"] {
        let (_, end) = attach(&mut world, addr);
        assert!(!net.plug(lan, end, Role::Member(addr.parse().unwrap())));
    }
}

#[test]
fn a_router_and_a_lan_in_one_net_carry_a_packet_through_both_in_one_step() {
    let mut world = Wiring::new(Wired::default());
    let (sandbox, sandbox_end) = attach(&mut world, "sandbox");
    let (pc, pc_end) = attach(&mut world, "pc");
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    let lan = net.add(Lan::new(prefix("192.168.56.0/24")));
    assert!(net.join(
        router,
        Role::Route(vec![prefix("192.168.56.0/24")]),
        lan,
        Role::Gateway
    ));
    assert!(net.plug(router, sandbox_end, Role::Fallback));
    assert!(net.plug(lan, pc_end, Role::Member("192.168.56.10".parse().unwrap())));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, sandbox, packet("10.0.0.2", "192.168.56.10", 64));
    let to_pc = taken(&mut world, pc);
    assert_eq!(to_pc.len(), 1);
    assert_eq!(ttl(&to_pc[0]), 63, "one router on the way");
    send(&mut world, pc, packet("192.168.56.10", "10.0.0.2", 64));
    assert_eq!(taken(&mut world, sandbox).len(), 1);
}

#[test]
fn a_net_in_an_async_run_forwards_between_tasks_ends() {
    fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
        let (mut a, a_net) = fictionet::pair();
        let (mut b, b_net) = fictionet::pair();
        let a_link = fcx.run(a_net.into_link(&fcx)).await;
        let b_link = fcx.run(b_net.into_link(&fcx)).await;
        let mut net = Fabric::new();
        let router = net.add(Router::new());
        assert!(net.plug(router, a_link, Role::Route(vec![prefix("10.0.0.1/32")])));
        assert!(net.plug(router, b_link, Role::Fallback));
        let id = fcx.run(Start::new(net)).await;
        a.send(packet("10.0.0.1", "198.51.100.7", 64));
        let forwarded = fcx.recv(&mut b).await?;
        assert_eq!(ttl(&forwarded), 63);
        // A third task's end joins the running net.
        let (mut c, c_net) = fictionet::pair();
        let c_link = fcx.run(c_net.into_link(&fcx)).await;
        fcx.run(Ring::new(
            id,
            Change::Plug {
                element: router,
                end: c_link,
                role: Role::Route(vec![prefix("192.0.2.0/24")]),
            },
        ))
        .await;
        b.send(packet("198.51.100.7", "192.0.2.1", 64));
        let joined = fcx.recv(&mut c).await?;
        assert_eq!(ip::destination(&joined), Some("192.0.2.1".parse()?));
        b.send(packet("198.51.100.7", "10.0.0.1", 64));
        assert_eq!(ttl(&fcx.recv(&mut a).await?), 63);
        Ok(())
    }))
    .unwrap();
}

/// A LAN joined to a second router: the LAN's old gateway plug goes, and
/// the first router loses its route to the LAN with it. Each element's
/// unplugs are applied to that element, so the second router keeps the
/// plug it just gave the LAN.
#[test]
fn a_second_gateway_joined_to_a_lan_replaces_the_first_and_keeps_its_own_wiring() {
    let mut world = Wiring::new(Wired::default());
    let (member, member_end) = attach(&mut world, "member");
    let (old_side, old_end) = attach(&mut world, "old");
    let (new_side, new_end) = attach(&mut world, "new");
    let mut net = Fabric::new();
    let lan = net.add(Lan::new(prefix("192.168.56.0/24")));
    let old = net.add(Router::new());
    let new = net.add(Router::new());
    assert!(net.plug(
        lan,
        member_end,
        Role::Member("192.168.56.10".parse().unwrap())
    ));
    assert!(net.plug(old, old_end, Role::Fallback));
    assert!(net.plug(new, new_end, Role::Fallback));
    let subnet = || Role::Route(vec![prefix("192.168.56.0/24")]);
    assert!(net.join(old, subnet(), lan, Role::Gateway));
    assert!(net.join(new, subnet(), lan, Role::Gateway));
    start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    send(
        &mut world,
        member,
        packet("192.168.56.10", "198.51.100.7", 64),
    );
    assert_eq!(destinations(&mut world, new_side).len(), 1);
    assert!(taken(&mut world, old_side).is_empty());
    // The old router has no route to the LAN now: a packet for it goes
    // back out of its fallback.
    send(
        &mut world,
        old_side,
        packet("198.51.100.7", "192.168.56.10", 64),
    );
    assert!(taken(&mut world, member).is_empty());
    assert_eq!(destinations(&mut world, old_side).len(), 1);
    send(
        &mut world,
        new_side,
        packet("198.51.100.7", "192.168.56.10", 64),
    );
    assert_eq!(destinations(&mut world, member).len(), 1);
}

/// A join the second element refuses still applies what the first gave
/// up to take its plug: a route that moved off an end leaves that end with
/// no route, and the end closes.
#[test]
fn a_refused_join_closes_the_end_the_first_element_gave_up() {
    let mut world = Wiring::new(Wired::default());
    let (routed, routed_end) = attach(&mut world, "routed");
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    let lan = net.add(Lan::new(prefix("192.168.56.0/24")));
    assert!(net.plug(router, routed_end, Role::Route(vec![prefix("10.0.0.0/24")])));
    assert!(!net.join(
        router,
        Role::Route(vec![prefix("10.0.0.0/24")]),
        lan,
        Role::Fallback,
    ));
    start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert!(
        !world.wants(routed),
        "the end left with no route was closed"
    );
}

/// A sandbox that detaches leaves no link behind: the net closes its side
/// of the link when it sees the other side closed.
#[test]
fn a_detached_sandbox_leaves_no_link() {
    let (mut world, _, _, [a, _, _]) = routed();
    let links = world.view().links().count();
    world.detach(a);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(world.view().links().count(), links - 1);
}

/// An element that holds a packet and asks to be woken at once, at the
/// time it took it, as a shaper with room does.
#[derive(Default, Fork)]
struct Prompt {
    held: Vec<Packet>,
}

impl Element for Prompt {
    fn forward(&mut self, now: Instant, _: Plug, packet: Packet, _: &mut Room<'_>, out: &mut Out) {
        self.held.push(packet);
        out.wake_at(now);
    }

    fn on_wake(&mut self, _: Instant, _: &mut Room<'_>, out: &mut Out) {
        for packet in self.held.drain(..) {
            out.send(Plug(1), packet);
        }
    }

    fn plug(&mut self, _: Plug, _: Role, _: &mut Out) -> bool {
        true
    }

    fn closed(&mut self, _: fictionet::time::Instant, _: Plug, _: &Ending) {}
}

/// A test machine: it opens a connection for a SYN to its listening port,
/// and hands every segment of a flow in the connection table to that
/// flow's connection. Anything else it drops. Where it listens is in the
/// world's state ([`Wired::listening`]).
#[derive(Fork)]
struct Listener {
    machine: MachineId,
    at: SocketAddr,
    /// Where its connections post what they send.
    post: LinkEnd,
}

/// The flow of a TCP segment for the machine `machine`, and whether it is
/// a SYN.
fn flow_of(machine: MachineId, packet: &Packet) -> Option<(Flow, bool)> {
    let header = ip::Header::parse(packet)?;
    let tcp = packet.get(header.payload.clone())?;
    let (src, dst) = (
        u16::from_be_bytes([*tcp.first()?, *tcp.get(1)?]),
        u16::from_be_bytes([*tcp.get(2)?, *tcp.get(3)?]),
    );
    let flow = Flow {
        port: Port {
            machine,
            protocol: Protocol::Tcp,
            number: dst,
        },
        local: header.dst,
        remote: SocketAddr::new(header.src, src),
    };
    Some((flow, tcp.get(13)? & 0x02 != 0))
}

impl Machine<Wired, Parts> for Listener {
    fn open(env: &mut Env<'_, Wired, Parts>, machine: MachineId, post: LinkEnd) -> Option<Self> {
        let at = *env.state().listening.get(&machine)?;
        Some(Listener { machine, at, post })
    }

    fn arrive(&mut self, env: &mut Env<'_, Wired, Parts>, packet: Packet, _: &mut MachineOut) {
        let Some((flow, syn)) = flow_of(self.machine, &packet) else {
            return;
        };
        if flow.local != self.at.ip() {
            return;
        }
        let to = match env.state().network().connection(&flow) {
            Some(post) => post,
            None if syn && flow.port.number == self.at.port() => {
                let (read, post) = env.inbox(None);
                env.state()
                    .network()
                    .take(flow, post)
                    .expect("a flow with no connection is free");
                let id = env.spawn(Conn {
                    read,
                    to: self.post,
                });
                env.give(read, id);
                env.state().opened += 1;
                post
            }
            None => return,
        };
        let _ = env.send(to, packet);
    }

    /// Counts what leaves, and sends it on unless the world says to
    /// withhold it.
    fn depart(&mut self, env: &mut Env<'_, Wired, Parts>, packet: Packet, out: &mut MachineOut) {
        env.state().departed += 1;
        if !env.state().withhold {
            out.send(packet);
        }
    }
}

/// A test connection: it answers each segment it takes with the same
/// segment sent back, posted to its machine.
#[derive(Fork)]
struct Conn {
    read: LinkEnd,
    to: LinkEnd,
}

impl Step<Wired, Parts> for Conn {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Wired, Parts>) -> Poll<()> {
        while let Ok(Some(segment)) = env.recv(self.read) {
            env.state().segments += 1;
            let header = ip::Header::parse(&segment).expect("the machine parsed it");
            let mut tcp = segment[header.payload.clone()].to_vec();
            tcp.swap(0, 2);
            tcp.swap(1, 3);
            let back = ip::packet(header.dst, header.src, header.protocol, &tcp);
            let _ = env.send(self.to, back);
        }
        Poll::Pending
    }
}

/// The procs of a world whose fabric has a listening machine and an
/// element of the test's own.
#[derive(Fork)]
enum Parts {
    Fabric(Fabric<Owned, Listener>),
    Conn(Conn),
}

/// The test's elements: the stdlib's, [`Prompt`], [`Nag`], [`Tap`],
/// [`Eager`] and [`Announcer`].
#[derive(Fork)]
enum Owned {
    Std(Elem),
    Prompt(Prompt),
    Nag(Nag),
    Tap(Tap),
    Eager(Eager),
    Announcer(Announcer),
    Shaper(crate::stdlib::network::Shaper),
}

/// A [`Tap`] or an [`Eager`] for a key the world keeps one under
/// ([`Wired::taps`], [`Wired::eager`]).
impl Open<Wired, Parts> for Owned {
    fn open(env: &mut Env<'_, Wired, Parts>, key: ElementKey) -> Option<Owned> {
        if env.state().taps.get(&key).is_some() {
            return Some(Owned::Tap(Tap::default()));
        }
        if env.state().eager.get(&key).is_some() {
            return Some(Owned::Eager(Eager));
        }
        env.state().shapers.get(&key)?;
        Some(Owned::Shaper(crate::stdlib::network::Shaper::delay(
            fictionet::time::Duration::from_secs(1),
        )))
    }
}

/// An element that, as soon as it is given its way out, sends a packet
/// out of it, and then refuses its sandbox's end: an open of it is
/// refused after its first plug was accepted and it acted.
#[derive(Fork)]
struct Eager;

impl Element for Eager {
    fn forward(&mut self, _: Instant, _: Plug, _: Packet, _: &mut Room<'_>, _: &mut Out) {}

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        if role != Role::Gateway {
            return false;
        }
        out.send(plug, packet("10.9.9.9", "10.9.9.10", 64));
        true
    }

    fn closed(&mut self, _: Instant, _: Plug, _: &Ending) {}
}

/// An element with one sandbox, its first plug, and an upstream, its
/// second, that carries to the sandbox what comes in at its other plugs.
/// When it is asked to route prefixes to one of them, it does three
/// things: it tells the sandbox, with a packet to the first prefix's
/// address from [`ANNOUNCER`]; it asks to be woken, and when woken tells
/// the sandbox again, with a packet to [`WOKEN`]; and it asks its
/// upstream to route the same prefixes to it.
#[derive(Default, Fork)]
struct Announcer {
    /// It asked to be woken and has not been yet.
    due: bool,
}

/// Where an [`Announcer`]'s packets come from.
const ANNOUNCER: &str = "10.255.0.1";

/// Where an [`Announcer`] sends a packet when it is woken.
const WOKEN: &str = "10.255.0.2";

impl Element for Announcer {
    fn forward(&mut self, _: Instant, from: Plug, packet: Packet, _: &mut Room<'_>, out: &mut Out) {
        if from != Plug(0) {
            out.send(Plug(0), packet);
        }
    }

    fn on_wake(&mut self, _: Instant, _: &mut Room<'_>, out: &mut Out) {
        if std::mem::take(&mut self.due) {
            out.send(Plug(0), packet(ANNOUNCER, WOKEN, 64));
        }
    }

    fn plug(&mut self, _: Plug, role: Role, out: &mut Out) -> bool {
        if let Role::Route(prefixes) = &role
            && let Some(first) = prefixes.first()
        {
            let to = first.addr.to_string();
            out.send(Plug(0), packet(ANNOUNCER, &to, 64));
            self.due = true;
            out.wake_at(Instant::ZERO);
            out.route(Plug(1), prefixes.clone());
        }
        true
    }

    fn closed(&mut self, _: Instant, _: Plug, _: &Ending) {}
}

/// An element opened for one sandbox while the fabric runs: it carries
/// what the sandbox sends to its way out, and what comes back to the
/// sandbox, and asks to be routed the address the sandbox first sends
/// from, and to be woken a second later, as a filter waiting out a
/// reassembly does.
#[derive(Default, Fork)]
struct Tap {
    way_out: Option<Plug>,
    sandbox: Option<Plug>,
    routed: bool,
}

impl Element for Tap {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        _: &mut Room<'_>,
        out: &mut Out,
    ) {
        let (Some(way_out), Some(sandbox)) = (self.way_out, self.sandbox) else {
            return;
        };
        if from == sandbox {
            if !self.routed
                && let Some(src) = ip::source(&packet)
            {
                self.routed = true;
                let len = if src.is_ipv4() { 32 } else { 128 };
                out.route(way_out, vec![Prefix { addr: src, len }]);
                out.wake_at(now + std::time::Duration::from_secs(1));
            }
            out.send(way_out, packet);
        } else {
            out.send(sandbox, packet);
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, _: &mut Out) -> bool {
        match role {
            Role::Gateway => self.way_out = Some(plug),
            Role::Attachment => self.sandbox = Some(plug),
            _ => return false,
        }
        true
    }

    fn closed(&mut self, _: Instant, plug: Plug, _: &Ending) {
        if self.sandbox == Some(plug) {
            self.sandbox = None;
        }
    }
}

impl Element for Owned {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        room: &mut Room<'_>,
        out: &mut Out,
    ) {
        match self {
            Owned::Std(e) => e.forward(now, from, packet, room, out),
            Owned::Prompt(e) => e.forward(now, from, packet, room, out),
            Owned::Nag(e) => e.forward(now, from, packet, room, out),
            Owned::Tap(e) => e.forward(now, from, packet, room, out),
            Owned::Eager(e) => e.forward(now, from, packet, room, out),
            Owned::Announcer(e) => e.forward(now, from, packet, room, out),
            Owned::Shaper(e) => e.forward(now, from, packet, room, out),
        }
    }

    fn on_wake(&mut self, now: Instant, room: &mut Room<'_>, out: &mut Out) {
        match self {
            Owned::Std(e) => e.on_wake(now, room, out),
            Owned::Prompt(e) => e.on_wake(now, room, out),
            Owned::Nag(e) => e.on_wake(now, room, out),
            Owned::Tap(e) => e.on_wake(now, room, out),
            Owned::Eager(e) => e.on_wake(now, room, out),
            Owned::Announcer(e) => e.on_wake(now, room, out),
            Owned::Shaper(e) => e.on_wake(now, room, out),
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match self {
            Owned::Std(e) => e.plug(plug, role, out),
            Owned::Prompt(e) => e.plug(plug, role, out),
            Owned::Nag(e) => e.plug(plug, role, out),
            Owned::Tap(e) => e.plug(plug, role, out),
            Owned::Eager(e) => e.plug(plug, role, out),
            Owned::Announcer(e) => e.plug(plug, role, out),
            Owned::Shaper(e) => e.plug(plug, role, out),
        }
    }

    fn closed(&mut self, now: fictionet::time::Instant, plug: Plug, ending: &Ending) {
        match self {
            Owned::Std(e) => e.closed(now, plug, ending),
            Owned::Prompt(e) => e.closed(now, plug, ending),
            Owned::Nag(e) => e.closed(now, plug, ending),
            Owned::Tap(e) => e.closed(now, plug, ending),
            Owned::Eager(e) => e.closed(now, plug, ending),
            Owned::Announcer(e) => e.closed(now, plug, ending),
            Owned::Shaper(e) => e.closed(now, plug, ending),
        }
    }

    fn retire(&mut self, now: fictionet::time::Instant, room: &mut Room<'_>) {
        match self {
            Owned::Std(e) => e.retire(now, room),
            Owned::Prompt(e) => e.retire(now, room),
            Owned::Nag(e) => e.retire(now, room),
            Owned::Tap(e) => e.retire(now, room),
            Owned::Eager(e) => e.retire(now, room),
            Owned::Announcer(e) => e.retire(now, room),
            Owned::Shaper(e) => e.retire(now, room),
        }
    }
}

impl Step<Wired, Parts> for Parts {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Wired, Parts>) -> Poll<()> {
        match self {
            Parts::Fabric(fabric) => fabric.step(env),
            Parts::Conn(conn) => conn.step(env),
        }
    }

    fn cancel(self, env: &mut Env<'_, Wired, Parts>) {
        match self {
            Parts::Fabric(fabric) => fabric.cancel(env),
            Parts::Conn(conn) => conn.cancel(env),
        }
    }
}

impl From<Fabric<Owned, Listener>> for Parts {
    fn from(fabric: Fabric<Owned, Listener>) -> Parts {
        Parts::Fabric(fabric)
    }
}

impl From<Conn> for Parts {
    fn from(conn: Conn) -> Parts {
        Parts::Conn(conn)
    }
}

/// Attaches a sandbox called `name` to a world of [`Parts`].
fn attach_part(world: &mut World<Wired, Parts>, name: &str) -> (AttachId, LinkEnd) {
    let payer = world.budget(1 << 24);
    let id = world.attach(name, 1500, payer).unwrap();
    (id, world.end(id).unwrap())
}

/// Sends `frame` in from `from` in a world of [`Parts`], steps it, and
/// returns what came back out to `from`.
fn exchange(world: &mut World<Wired, Parts>, from: AttachId, frame: Packet) -> Vec<Packet> {
    world
        .input(Input::Packet {
            attachment: from,
            frame,
        })
        .unwrap();
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    std::iter::from_fn(|| world.egress(from)).collect()
}

/// A TCP segment from `src` to `dst`, with `flags`.
fn segment(src: SocketAddr, dst: SocketAddr, flags: u8) -> Packet {
    let mut tcp = [0u8; 20];
    tcp[0..2].copy_from_slice(&src.port().to_be_bytes());
    tcp[2..4].copy_from_slice(&dst.port().to_be_bytes());
    tcp[12] = 5 << 4;
    tcp[13] = flags;
    ip::packet(src.ip(), dst.ip(), ip::protocol::TCP, &tcp)
}

/// Where the test machine listens.
const SERVER: &str = "10.0.0.2:80";

/// A world with a sandbox on a router, as its fallback, and a test
/// machine listening at [`SERVER`] attached to the router before it runs.
fn listening() -> (
    World<Wired, Parts>,
    AttachId,
    FabricId,
    ElementId,
    MachineId,
) {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (sandbox, sandbox_end) = attach_part(&mut world, "sandbox");
    let machine = world.state_mut().network().add_machine();
    world
        .state_mut()
        .listening
        .insert(machine, SERVER.parse().unwrap());
    let mut net = Fabric::new();
    let router = net.add(Owned::Std(Router::new().into()));
    assert!(net.attach(machine, router, Role::Route(vec![prefix("10.0.0.2/32")])));
    assert!(net.plug(router, sandbox_end, Role::Fallback));
    let id = start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    (world, sandbox, id, router, machine)
}

/// An element opened while the fabric runs is made from what the world
/// keeps under its key, joined to the router and wired to its sandbox's
/// end: what the sandbox sends goes on at once, and what comes back to
/// the address it asked to be routed reaches it. A key the world keeps
/// nothing under is refused and counted, and its end closes.
#[test]
fn an_element_opened_while_the_fabric_runs_carries_its_sandbox_both_ways() {
    let (mut world, sandbox, id, router, _) = listening();
    let (tapped, tapped_end) = attach_part(&mut world, "tapped");
    let key = world.state_mut().network().add_element();
    world.state_mut().taps.insert(key, ());
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: Some((router, Role::Route(Vec::new()))),
            plugs: vec![(tapped_end, Role::Attachment)],
        },
    );
    // Out to the sandbox at the router's fallback, then back.
    let out = packet("192.0.2.7", "198.51.100.1", 64);
    assert!(exchange(&mut world, tapped, out).is_empty());
    let came = std::iter::from_fn(|| world.egress(sandbox)).count();
    assert_eq!(came, 1, "what the tapped sandbox sent went on");
    let back = exchange(&mut world, sandbox, packet("198.51.100.1", "192.0.2.7", 64));
    assert!(back.is_empty(), "not back to the sender");
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(tapped)).collect();
    assert_eq!(reached.len(), 1, "the answer reached the tapped sandbox");
    // When the sandbox's end closes, the element goes with its route: what
    // was routed to it falls back.
    world.detach(tapped);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let back = exchange(&mut world, sandbox, packet("198.51.100.1", "192.0.2.7", 64));
    assert_eq!(back.len(), 1, "with its route gone, it takes the fallback");
    // A key the world keeps nothing under.
    let (_, stray_end) = attach_part(&mut world, "stray");
    let nothing = world.state_mut().network().add_element();
    change(
        &mut world,
        id,
        Change::Open {
            key: nothing,
            join: Some((router, Role::Route(Vec::new()))),
            plugs: vec![(stray_end, Role::Attachment)],
        },
    );
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let network = world.state_mut().network();
    assert_eq!(network.refused_opens(OpenRefused::NoElement), 1);
    assert!(!world.view().links().any(|link| {
        link.ends
            .iter()
            .any(|end| end.end == Some(stray_end) && end.open)
    }));
}

/// An open refused after its element took its first plug and sent a
/// packet out of it leaves nothing behind: the change applied after it,
/// in the same step, does not send that packet as its own element's.
#[test]
fn what_a_refused_element_sent_is_not_sent_as_another_elements() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (a, a_end) = attach_part(&mut world, "a");
    let mut net = Fabric::new();
    let router = net.add(Owned::Std(Router::new().into()));
    assert!(net.plug(router, a_end, Role::Fallback));
    let id = start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let key = world.state_mut().network().add_element();
    world.state_mut().eager.insert(key, ());
    let (_, eager_end) = attach_part(&mut world, "eager");
    let (_, b_end) = attach_part(&mut world, "b");
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: Some((router, Role::Route(Vec::new()))),
            plugs: vec![(eager_end, Role::Attachment)],
        },
    );
    change(
        &mut world,
        id,
        Change::Plug {
            element: router,
            end: b_end,
            role: Role::Route(vec![prefix("10.0.0.2/32")]),
        },
    );
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(
        world.state_mut().network().refused_opens(OpenRefused::Role),
        1
    );
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(a)).collect();
    assert!(
        reached.is_empty(),
        "the refused element's packet went out as the router's: {} packets",
        reached.len()
    );
}

/// An open whose element takes its first end and refuses its second
/// leaves nothing: the refusal is counted, both ends close, and the
/// router it was to join got no plug, so what it routed before still goes
/// where it went.
#[test]
fn an_element_that_refuses_its_second_end_leaves_nothing() {
    let (mut world, sandbox, id, router, _) = listening();
    let key = world.state_mut().network().add_element();
    world.state_mut().taps.insert(key, ());
    let (_, first) = attach_part(&mut world, "first");
    let (_, second) = attach_part(&mut world, "second");
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: Some((router, Role::Route(vec![prefix("192.0.2.0/24")]))),
            // A tap takes a sandbox's end, and no fallback.
            plugs: vec![(first, Role::Attachment), (second, Role::Fallback)],
        },
    );
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(
        world.state_mut().network().refused_opens(OpenRefused::Role),
        1
    );
    for end in [first, second] {
        assert!(
            !world
                .view()
                .links()
                .any(|link| link.ends.iter().any(|e| e.end == Some(end) && e.open)),
            "every end closed"
        );
    }
    let back = exchange(&mut world, sandbox, packet("198.51.100.1", "192.0.2.7", 64));
    assert_eq!(
        back.len(),
        1,
        "the router took no route for the refused element, so it falls back"
    );
}

/// A shaper's queue is charged to the fabric's budget node while packets
/// wait in it, and given back when the shaper goes with packets still
/// waiting: what the world holds goes back to what it held before.
#[test]
fn a_shaper_charges_the_fabric_for_what_it_holds_and_gives_it_back_as_it_goes() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (a, a_end) = attach_part(&mut world, "a");
    let (_, b_end) = attach_part(&mut world, "b");
    let id = start(&mut world, Fabric::<Owned, Listener>::new());
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let key = world.state_mut().network().add_element();
    world.state_mut().shapers.insert(key, ());
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: None,
            plugs: vec![(a_end, Role::Attachment), (b_end, Role::Gateway)],
        },
    );
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    // What the world's root node holds: every charge in the world.
    let held = |world: &World<Wired, Parts>| {
        world
            .view()
            .nodes()
            .find(|node| node.parent.is_none())
            .map(|node| node.used)
            .expect("a root")
    };
    let before = held(&world);
    for _ in 0..10 {
        let frame = packet("10.0.0.1", "10.0.0.2", 64);
        world
            .input(Input::Packet {
                attachment: a,
                frame,
            })
            .unwrap();
    }
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert!(
        held(&world) > before,
        "the waiting packets are charged to the fabric"
    );
    world.detach(a);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(held(&world), before, "the shaper gave back what it held");
}

#[test]
fn a_fork_keeps_delayed_packets_and_releases_only_its_own_charges() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (a, a_end) = attach_part(&mut world, "a");
    let (b, b_end) = attach_part(&mut world, "b");
    let id = start(&mut world, Fabric::<Owned, Listener>::new());
    let key = world.state_mut().network().add_element();
    world.state_mut().shapers.insert(key, ());
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: None,
            plugs: vec![(a_end, Role::Attachment), (b_end, Role::Gateway)],
        },
    );
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let held = |world: &World<Wired, Parts>| {
        world
            .view()
            .nodes()
            .find(|node| node.parent.is_none())
            .expect("a root")
            .used
    };
    let before = held(&world);
    let frames: Vec<_> = (1..=5)
        .map(|ttl| packet("10.0.0.1", "10.0.0.2", ttl))
        .collect();
    for frame in &frames {
        assert!(exchange(&mut world, a, frame.fork()).is_empty());
    }
    assert!(world.egress(b).is_none());
    let waiting = held(&world);
    assert!(waiting > before);
    let mut fork = world.fork();
    assert_eq!(held(&fork), waiting);
    world.detach(a);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(held(&world), before);
    assert_eq!(held(&fork), waiting);
    let due = fork.deadline().expect("delayed packets have a wake");
    assert_eq!(fork.step(due).unwrap(), Turn::Settled);
    let received: Vec<_> = std::iter::from_fn(|| fork.egress(b)).collect();
    assert_eq!(received, frames);
    assert_eq!(held(&fork), before);
    assert!(world.egress(b).is_none());
}

/// An element asked to route prefixes to an element joined to it acts
/// on what it does when it takes the route, as on anything else it does.
/// An [`Announcer`] behind a router, asked by a tap for the tap's
/// address, sends a packet, asks to be woken, and asks the router for
/// the same route in turn: its packet reaches its sandbox, it is woken,
/// and the router then sends packets for the address to it.
#[test]
fn what_an_element_does_as_it_takes_a_route_is_carried_out() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (s, s_end) = attach_part(&mut world, "s");
    let (r, r_end) = attach_part(&mut world, "r");
    let mut net = Fabric::new();
    let announcer = net.add(Owned::Announcer(Announcer::default()));
    assert!(net.plug(announcer, s_end, Role::Fallback));
    let router = net.add(Owned::Std(Router::new().into()));
    assert!(net.plug(router, r_end, Role::Fallback));
    assert!(net.join(announcer, Role::Gateway, router, Role::Route(Vec::new())));
    let id = start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let key = world.state_mut().network().add_element();
    world.state_mut().taps.insert(key, ());
    let (tapped, tapped_end) = attach_part(&mut world, "tapped");
    change(
        &mut world,
        id,
        Change::Open {
            key,
            join: Some((announcer, Role::Route(Vec::new()))),
            plugs: vec![(tapped_end, Role::Attachment)],
        },
    );
    // The tap asks to be routed the address its sandbox sends from.
    assert!(exchange(&mut world, tapped, packet("192.0.2.7", "198.51.100.1", 64)).is_empty());
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(s)).collect();
    let announcer_addr: std::net::IpAddr = ANNOUNCER.parse().unwrap();
    let tapped_addr: std::net::IpAddr = "192.0.2.7".parse().unwrap();
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(announcer_addr)
                && ip::destination(p) == Some(tapped_addr)),
        "the announcement of the route reached the sandbox"
    );
    let woken: std::net::IpAddr = WOKEN.parse().unwrap();
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(announcer_addr) && ip::destination(p) == Some(woken)),
        "the announcer was woken"
    );
    assert!(
        reached
            .iter()
            .any(|p| ip::destination(p) == Some("198.51.100.1".parse().unwrap())),
        "the tapped sandbox's packet went on"
    );
    // The router took the route the announcer asked for: a packet for the
    // tap's address goes to the announcer, not back out of the fallback.
    let from: std::net::IpAddr = "198.51.100.9".parse().unwrap();
    let back = exchange(&mut world, r, packet("198.51.100.9", "192.0.2.7", 64));
    assert!(back.is_empty(), "the packet fell back to its sender");
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(s)).collect();
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(from) && ip::destination(p) == Some(tapped_addr)),
        "the router sent the packet for the routed address to the announcer"
    );
}

/// What an element does as it takes a plug before the net runs is carried
/// out once it runs, as it is while the net runs. An [`Announcer`] behind
/// a router, plugged before the run in a route for a sandbox's address,
/// sends a packet, asks to be woken, and asks the router for the same
/// route: once the net runs, its packet reaches its sandbox, it is
/// woken, and the router sends packets for the address to it.
#[test]
fn what_an_element_does_as_it_is_plugged_before_the_run_is_carried_out() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (s, s_end) = attach_part(&mut world, "s");
    let (r, r_end) = attach_part(&mut world, "r");
    let (_, t_end) = attach_part(&mut world, "t");
    let mut net = Fabric::new();
    let announcer = net.add(Owned::Announcer(Announcer::default()));
    assert!(net.plug(announcer, s_end, Role::Fallback));
    let router = net.add(Owned::Std(Router::new().into()));
    assert!(net.plug(router, r_end, Role::Fallback));
    assert!(net.join(announcer, Role::Gateway, router, Role::Route(Vec::new())));
    let routed = Role::Route(vec![prefix("192.0.2.7/32")]);
    assert!(net.plug(announcer, t_end, routed));
    start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(s)).collect();
    let announcer_addr: std::net::IpAddr = ANNOUNCER.parse().unwrap();
    let routed_addr: std::net::IpAddr = "192.0.2.7".parse().unwrap();
    let woken: std::net::IpAddr = WOKEN.parse().unwrap();
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(announcer_addr)
                && ip::destination(p) == Some(routed_addr)),
        "the announcement of the route reached the sandbox"
    );
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(announcer_addr) && ip::destination(p) == Some(woken)),
        "the announcer was woken"
    );
    // The router took the route the announcer asked for: a packet for the
    // address goes to the announcer, not back out of the fallback.
    let from: std::net::IpAddr = "198.51.100.9".parse().unwrap();
    let back = exchange(&mut world, r, packet("198.51.100.9", "192.0.2.7", 64));
    assert!(back.is_empty(), "the packet fell back to its sender");
    let reached: Vec<Packet> = std::iter::from_fn(|| world.egress(s)).collect();
    assert!(
        reached
            .iter()
            .any(|p| ip::source(p) == Some(from) && ip::destination(p) == Some(routed_addr)),
        "the router sent the packet for the routed address to the announcer"
    );
}

/// Sandboxes that attach through an opened element and leave, again and
/// again, leave nothing behind. Each one's element joins the router,
/// gets a route, asks to be woken, and has packets for its sandbox
/// waiting unread when the sandbox leaves. Once it has left, its route
/// is gone, no proc waits to be woken for it, and the world holds the
/// links and the bytes it held before the first came.
#[test]
fn sandboxes_that_attach_and_leave_again_and_again_leave_nothing_behind() {
    let (mut world, sandbox, id, router, _) = listening();
    // What the world holds: its links, the packets and bytes waiting on
    // them, and each proc's wake.
    let held = |world: &World<Wired, Parts>| {
        let view = world.view();
        let links: Vec<LinkView> = view.links().collect();
        let queued: usize = links.iter().flat_map(|l| &l.ends).map(|e| e.queued).sum();
        let bytes: usize = links.iter().flat_map(|l| &l.ends).map(|e| e.held).sum();
        let wakes: Vec<Option<Instant>> = view.procs().map(|p| p.wake).collect();
        (links.len(), queued, bytes, wakes)
    };
    let before = held(&world);
    for round in 0..8u8 {
        let (tapped, tapped_end) = attach_part(&mut world, "tapped");
        let key = world.state_mut().network().add_element();
        world.state_mut().taps.insert(key, ());
        change(
            &mut world,
            id,
            Change::Open {
                key,
                join: Some((router, Role::Route(Vec::new()))),
                plugs: vec![(tapped_end, Role::Attachment)],
            },
        );
        let addr = format!("192.0.2.{}", 10 + round);
        assert!(exchange(&mut world, tapped, packet(&addr, "198.51.100.1", 64)).is_empty());
        assert_eq!(std::iter::from_fn(|| world.egress(sandbox)).count(), 1);
        assert!(
            world.view().procs().any(|p| p.wake.is_some()),
            "the element asked to be woken"
        );
        for _ in 0..3 {
            let back = exchange(&mut world, sandbox, packet("198.51.100.1", &addr, 64));
            assert!(back.is_empty(), "routed to the tapped sandbox");
        }
        world.detach(tapped);
        assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
        let back = exchange(&mut world, sandbox, packet("198.51.100.1", &addr, 64));
        assert_eq!(back.len(), 1, "with its route gone, it takes the fallback");
        assert_eq!(held(&world), before, "round {round} left something behind");
    }
}

/// A machine attached while the fabric runs is made from the world's
/// state and answers at once; once detached, its connections' answers go
/// nowhere and its route is gone, so its packets fall back to the
/// sandbox.
#[test]
fn a_machine_attached_while_the_fabric_runs_answers_until_it_is_detached() {
    let (mut world, sandbox, id, router, _) = listening();
    let second = world.state_mut().network().add_machine();
    let at: SocketAddr = "10.0.0.3:80".parse().unwrap();
    world.state_mut().listening.insert(second, at);
    let client: SocketAddr = "192.0.2.1:4000".parse().unwrap();
    let answered = |back: &[Packet]| back.iter().any(|p| ip::source(p) == Some(at.ip()));
    assert!(
        !answered(&exchange(&mut world, sandbox, segment(client, at, 0x02))),
        "no machine answers before the attach"
    );
    change(
        &mut world,
        id,
        Change::Attach {
            through: None,
            machine: second,
            element: router,
            role: Role::Route(vec![prefix("10.0.0.3/32")]),
        },
    );
    let back = exchange(&mut world, sandbox, segment(client, at, 0x02));
    assert!(answered(&back), "the attached machine answered");
    change(&mut world, id, Change::Detach { machine: second });
    let back = exchange(&mut world, sandbox, segment(client, at, 0x10));
    assert!(
        !answered(&back),
        "a detached machine's connection answers nothing"
    );
    assert_eq!(
        back.iter()
            .map(|p| ip::destination(p).unwrap())
            .collect::<Vec<_>>(),
        [at.ip()],
        "with its route gone, the segment falls back to the sandbox"
    );
}

#[test]
fn a_delayed_machine_releases_its_path_when_detached() {
    let (mut world, sandbox, fabric, router, _) = listening();
    let held = |world: &World<Wired, Parts>| {
        let view = world.view();
        (
            view.nodes()
                .filter(|node| node.parent.is_none())
                .map(|node| node.used)
                .sum::<usize>(),
            view.links().count(),
        )
    };
    let before = held(&world);
    let machine = world.state_mut().network().add_machine();
    let at: SocketAddr = "10.0.0.3:80".parse().unwrap();
    world.state_mut().listening.insert(machine, at);
    let key = world.state_mut().network().add_element();
    world.state_mut().shapers.insert(key, ());
    change(
        &mut world,
        fabric,
        Change::Attach {
            machine,
            element: router,
            role: Role::Route(vec![prefix("10.0.0.3/32")]),
            through: Some(key),
        },
    );
    let client: SocketAddr = "192.0.2.1:4000".parse().unwrap();
    assert!(exchange(&mut world, sandbox, segment(client, at, 0x02)).is_empty());
    assert!(held(&world).0 > before.0, "the delayed packet is charged");
    let mut fork = world.fork();
    change(&mut world, fabric, Change::Detach { machine });
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!(
        held(&world),
        before,
        "detaching releases the intermediate element and its packet"
    );
    while let Some(at) = world.deadline() {
        assert_eq!(world.step(at), Ok(Turn::Settled));
    }
    assert!(
        world.egress(sandbox).is_none(),
        "retired delayed output cannot escape"
    );
    let opened = fork.state().opened;
    assert_eq!(
        fork.step(fork.deadline().expect("the delayed ingress has a wake")),
        Ok(Turn::Settled)
    );
    assert!(
        fork.state().opened > opened,
        "the live fork reaches its machine"
    );
    assert!(
        fork.egress(sandbox).is_none(),
        "the response traverses the delay too"
    );
    assert_eq!(
        fork.step(fork.deadline().expect("the delayed response has a wake")),
        Ok(Turn::Settled)
    );
    assert!(
        fork.egress(sandbox).is_some(),
        "the complete path carries the response"
    );
}

/// A machine the world's state does not have is refused, whether attached
/// before the fabric runs or while it runs, and its route goes with it.
#[test]
fn a_machine_the_world_does_not_have_is_unwired() {
    let (mut world, sandbox, id, router, listener) = listening();
    let unknown = world.state_mut().network().add_machine();
    change(
        &mut world,
        id,
        Change::Attach {
            through: None,
            machine: unknown,
            element: router,
            role: Role::Route(vec![prefix("10.0.0.9/32")]),
        },
    );
    let to: SocketAddr = "10.0.0.9:80".parse().unwrap();
    let back = exchange(
        &mut world,
        sandbox,
        segment("192.0.2.1:4000".parse().unwrap(), to, 0x02),
    );
    assert_eq!(
        back.iter()
            .map(|p| ip::destination(p).unwrap())
            .collect::<Vec<_>>(),
        [to.ip()],
        "no route was left for the refused machine"
    );
    let refused =
        |world: &mut World<Wired, Parts>, why| world.state_mut().network().refused_attaches(why);
    assert!(refused(&mut world, AttachRefused::NoMachine) > 0);
    let new = world.state_mut().network().add_machine();
    let route = || Role::Route(vec![prefix("10.0.0.8/32")]);
    for (machine, element, role, why) in [
        (new, ElementId(u32::MAX), route(), AttachRefused::NoElement),
        (listener, router, route(), AttachRefused::Attached),
        (new, router, Role::Gateway, AttachRefused::Role),
    ] {
        let before = refused(&mut world, why);
        change(
            &mut world,
            id,
            Change::Attach {
                through: None,
                machine,
                element,
                role,
            },
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert!(refused(&mut world, why) > before, "{why:?} was counted");
    }

    let mut world = Wiring::new(Wired::default());
    let (a, a_end) = attach(&mut world, "a");
    let machine = world.state_mut().network().add_machine();
    let mut net: Fabric = Fabric::new();
    let router = net.add(Router::new());
    assert!(net.attach(machine, router, Role::Route(vec![prefix("10.0.0.2/32")])));
    assert!(net.plug(router, a_end, Role::Fallback));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, a, packet("192.0.2.1", "10.0.0.2", 64));
    assert_eq!(
        destinations(&mut world, a),
        ["10.0.0.2".parse::<std::net::IpAddr>().unwrap()],
        "a fabric with no machine type refuses the machine, and its route"
    );
}

/// One SYN opens a connection, and the next segment of its flow reaches
/// the same connection through the world's connection table. Each answer
/// the connection posts to its machine goes out through the machine's
/// wire and the router.
#[test]
fn a_machine_opens_a_connection_for_a_syn_and_hands_its_flow_the_next_segment() {
    let (mut world, sandbox, _, _, _) = listening();
    let server = SERVER.parse::<SocketAddr>().unwrap();
    let client: SocketAddr = "192.0.2.1:4000".parse().unwrap();

    let back = exchange(&mut world, sandbox, segment(client, server, 0x02));
    assert_eq!(world.state_mut().opened, 1);
    assert_eq!(back.len(), 1, "the connection's answer came back");
    assert_eq!(ip::source(&back[0]), Some(server.ip()));

    let back = exchange(&mut world, sandbox, segment(client, server, 0x10));
    assert_eq!(world.state_mut().opened, 1, "the flow has its connection");
    assert_eq!(world.state_mut().segments, 2);
    assert_eq!(back.len(), 1);

    // A segment of no flow, and not a SYN, opens nothing.
    let stray: SocketAddr = "192.0.2.1:4001".parse().unwrap();
    assert!(exchange(&mut world, sandbox, segment(stray, server, 0x10)).is_empty());
    assert_eq!(world.state_mut().opened, 1);
}

/// What a machine's connections send passes through the machine on its
/// way out: the machine sees each packet leave, and what it does not send
/// on never reaches the wire.
#[test]
fn a_machine_sees_what_its_connections_send_leave() {
    let (mut world, sandbox, _, _, _) = listening();
    let server = SERVER.parse::<SocketAddr>().unwrap();
    let client: SocketAddr = "192.0.2.1:4000".parse().unwrap();

    let back = exchange(&mut world, sandbox, segment(client, server, 0x02));
    assert_eq!(back.len(), 1, "the connection's answer came back");
    assert_eq!(world.state_mut().departed, 1, "the machine saw it leave");

    world.state_mut().withhold = true;
    let back = exchange(&mut world, sandbox, segment(client, server, 0x10));
    assert_eq!(world.state_mut().segments, 2, "the connection answered");
    assert_eq!(world.state_mut().departed, 2, "the machine saw it leave");
    assert!(back.is_empty(), "what the machine withheld never left");
}

/// An element that asks, while it forwards, to be woken at the time it
/// is: the net steps again in the same turn and wakes it, rather than
/// asking the world for a time that is not after now.
#[test]
fn an_element_woken_at_the_time_it_asked_in_runs_in_the_same_turn() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (a, a_end) = attach_part(&mut world, "a");
    let (b, b_end) = attach_part(&mut world, "b");
    let mut net = Fabric::new();
    let prompt = net.add(Owned::Prompt(Prompt::default()));
    assert!(net.plug(prompt, a_end, Role::Gateway));
    assert!(net.plug(prompt, b_end, Role::Gateway));
    start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert!(exchange(&mut world, a, packet("10.0.0.1", "10.0.0.2", 64)).is_empty());
    assert_eq!(
        std::iter::from_fn(|| world.egress(b)).count(),
        1,
        "the held packet went on at the same time"
    );
}

/// An element that asks to be woken at the time it is, every time it is
/// woken, and does nothing else.
#[derive(Default, Fork)]
struct Nag;

impl Element for Nag {
    fn forward(&mut self, now: Instant, _: Plug, _: Packet, _: &mut Room<'_>, out: &mut Out) {
        out.wake_at(now);
    }

    fn on_wake(&mut self, now: Instant, _: &mut Room<'_>, out: &mut Out) {
        out.wake_at(now);
    }

    fn plug(&mut self, _: Plug, _: Role, _: &mut Out) -> bool {
        true
    }

    fn closed(&mut self, _: fictionet::time::Instant, _: Plug, _: &Ending) {}
}
/// Two routers whose default routes point at each other, once routers
/// that keep the TTL and once routers that lower it: a packet with no
/// route goes around the loop until it has passed more nodes than the
/// fabric has wires, and is dropped and counted in the step it came in.
/// The fabric lives on.
#[test]
fn a_loop_of_two_routers_drops_the_packet_and_the_fabric_lives_on() {
    for keep_ttl in [true, false] {
        let make = || {
            let router = Router::new();
            if keep_ttl { router.keep_ttl() } else { router }
        };
        let mut world = Wiring::new(Wired::default());
        let (a, a_end) = attach(&mut world, "a");
        let (b, b_end) = attach(&mut world, "b");
        let mut net = Fabric::new();
        let one = net.add(make());
        let two = net.add(make());
        let default = || Role::Route(vec![prefix("0.0.0.0/0")]);
        assert!(net.join(one, default(), two, default()));
        assert!(net.plug(one, a_end, Role::Route(vec![prefix("10.0.0.1/32")])));
        assert!(net.plug(one, b_end, Role::Route(vec![prefix("10.0.0.2/32")])));
        start(&mut world, net);
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        let before = world.state_mut().network().looped();
        send(&mut world, a, packet("10.0.0.1", "198.51.100.7", 64));
        send(&mut world, a, packet("10.0.0.1", "10.0.0.2", 64));
        assert_eq!(destinations(&mut world, b).len(), 1, "keep_ttl {keep_ttl}");
        assert!(
            world.state_mut().network().looped() > before,
            "keep_ttl {keep_ttl}: the looping packet was counted"
        );
    }
}

/// Ends that each send more than a full link has room for, toward that
/// one link, each get some of it over a run of turns: the fabric does not
/// read its ends from the same first one every step. What finds the link
/// full is dropped and counted.
#[test]
fn ends_contending_for_one_full_link_each_get_a_share_and_the_drops_are_counted() {
    const SENDERS: u8 = 4;
    const TURNS: usize = 40;
    let mut world = Wiring::new(Wired::default());
    let senders: Vec<(AttachId, LinkEnd)> = (0..SENDERS)
        .map(|i| attach(&mut world, &format!("s{i}")))
        .collect();
    // The sink's node has room for a few packets only.
    let small = world.budget(4096);
    let sink = world.attach("sink", 1500, small).unwrap();
    let sink_end = world.end(sink).unwrap();
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    for (i, &(_, end)) in senders.iter().enumerate() {
        let route = Role::Route(vec![prefix(&format!("10.0.1.{i}/32"))]);
        assert!(net.plug(router, end, route));
    }
    assert!(net.plug(router, sink_end, Role::Fallback));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    let mut got = [0usize; SENDERS as usize];
    for _ in 0..TURNS {
        for frame in taken(&mut world, sink) {
            let std::net::IpAddr::V4(src) = ip::source(&frame).unwrap() else {
                unreachable!("the senders send IPv4")
            };
            got[usize::from(src.octets()[3])] += 1;
        }
        for (i, &(id, _)) in senders.iter().enumerate() {
            for _ in 0..TURN / 4 {
                world
                    .input(Input::Packet {
                        attachment: id,
                        frame: packet(&format!("10.0.1.{i}"), "198.51.100.7", 64),
                    })
                    .unwrap();
            }
        }
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    }
    assert!(
        got.iter().all(|&n| n > 0),
        "each sender got some of the link: {got:?}"
    );
    assert!(
        world.state_mut().network().full() > 0,
        "the packets that found it full are counted"
    );
}

/// An element's immediate wake survives a step without packet traffic,
/// while each bounded fabric step continues to serve unrelated traffic.
#[test]
fn an_element_that_keeps_asking_to_be_woken_now_does_not_stop_the_fabric() {
    let mut world = World::<Wired, Parts>::new(Wired::default());
    let (a, a_end) = attach_part(&mut world, "a");
    let (b, b_end) = attach_part(&mut world, "b");
    let (c, c_end) = attach_part(&mut world, "c");
    let mut net = Fabric::new();
    let nag = net.add(Owned::Nag(Nag));
    let router = net.add(Owned::Std(Router::new().into()));
    assert!(net.plug(nag, c_end, Role::Gateway));
    assert!(net.plug(router, a_end, Role::Route(vec![prefix("10.0.0.1/32")])));
    assert!(net.plug(router, b_end, Role::Route(vec![prefix("10.0.0.2/32")])));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    world
        .input(Input::Packet {
            attachment: c,
            frame: packet("10.0.0.3", "10.0.0.9", 64),
        })
        .unwrap();
    for _ in 0..TURN {
        assert!(world.step_one().is_some(), "the wake remains ready");
    }
    world
        .input(Input::Packet {
            attachment: a,
            frame: packet("10.0.0.1", "10.0.0.2", 64),
        })
        .unwrap();
    for _ in 0..TURN {
        assert!(world.step_one().is_some(), "the wake remains ready");
    }
    assert_eq!(std::iter::from_fn(|| world.egress(b)).count(), 1);
}

/// A broadcast on a LAN of more members than the fabric sends in one turn
/// reaches every member, and the fabric lives on.
#[test]
fn a_broadcast_to_more_members_than_a_turn_reaches_them_all() {
    let mut world = Wiring::new(Wired::default());
    let mut net = Fabric::new();
    let lan = net.add(Lan::new(prefix("10.0.0.0/16")));
    let mut members = Vec::new();
    for n in 1..=200u32 {
        let (id, end) = attach(&mut world, &format!("m{n}"));
        let addr = std::net::Ipv4Addr::from(0x0a00_0000 + n);
        assert!(net.plug(lan, end, Role::Member(addr.into())));
        members.push(id);
    }
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(
        &mut world,
        members[0],
        packet("10.0.0.1", "10.0.255.255", 64),
    );
    for &member in &members[1..] {
        assert_eq!(taken(&mut world, member).len(), 1);
    }
    send(&mut world, members[1], packet("10.0.0.2", "10.0.0.1", 64));
    assert_eq!(taken(&mut world, members[0]).len(), 1);
}

/// Two routers whose default routes point at each other, one with an IPv4
/// address and one with an IPv6 address: a packet with no route goes
/// around the loop until its TTL or hop limit runs out, the router that
/// drops it answers with ICMP "time exceeded" from its own address, and
/// the loop ends by the TTL, not by the fabric's bound.
#[test]
fn a_routing_loop_ends_when_the_ttl_runs_out() {
    let mut world = Wiring::new(Wired::default());
    let (s4, s4_end) = attach(&mut world, "s4");
    let (s6, s6_end) = attach(&mut world, "s6");
    let mut net = Fabric::new();
    let one = net.add(Router::new().address("10.0.0.1".parse().unwrap()));
    let two = net.add(Router::new().address("fd00:1::1".parse().unwrap()));
    let default = || Role::Route(vec![prefix("0.0.0.0/0"), prefix("::/0")]);
    assert!(net.join(one, default(), two, default()));
    assert!(net.plug(one, s4_end, Role::Route(vec![prefix("10.0.0.2/32")])));
    assert!(net.plug(one, s6_end, Role::Route(vec![prefix("fd00::2/128")])));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));

    send(&mut world, s4, packet("10.0.0.2", "192.0.2.1", 5));
    send(&mut world, s6, packet("fd00::2", "2001:db8::1", 4));
    for (id, from, protocol, kind) in [
        (s4, "10.0.0.1", ip::protocol::ICMP, 11),
        (s6, "fd00:1::1", ip::protocol::ICMPV6, 3),
    ] {
        let answers = taken(&mut world, id);
        assert_eq!(answers.len(), 1, "one answer for {from}");
        let answer = &answers[0];
        let header = ip::Header::parse(answer).expect("an IP packet");
        assert_eq!(header.src, from.parse::<std::net::IpAddr>().unwrap());
        assert_eq!(header.protocol, protocol);
        assert_eq!(answer[header.payload.start], kind, "time exceeded");
    }
    assert_eq!(world.state_mut().network().looped(), 0);
}

/// A router forwards a packet for its own address with the TTL it came
/// with, even a TTL of 1, and sends its own packets on with theirs.
#[test]
fn a_router_keeps_the_ttl_of_packets_to_and_from_its_own_address() {
    let mut world = Wiring::new(Wired::default());
    let (a, a_end) = attach(&mut world, "a");
    let (g, g_end) = attach(&mut world, "g");
    let mut net = Fabric::new();
    let router = net.add(Router::new().address("10.0.0.1".parse().unwrap()));
    assert!(net.plug(router, a_end, Role::Route(vec![prefix("10.0.0.2/32")])));
    assert!(net.plug(router, g_end, Role::Route(vec![prefix("10.0.0.1/32")])));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    send(&mut world, a, packet("10.0.0.2", "10.0.0.1", 1));
    let to_g = taken(&mut world, g);
    assert_eq!(
        to_g.len(),
        1,
        "an expired packet for the router is delivered"
    );
    assert_eq!(ttl(&to_g[0]), 1);
    send(&mut world, g, packet("10.0.0.1", "10.0.0.2", 64));
    let to_a = taken(&mut world, a);
    assert_eq!(to_a.len(), 1);
    assert_eq!(ttl(&to_a[0]), 64, "the router's own packet keeps its TTL");
}

/// The keys a walk round `table` gives, starting at `from`, with `between` run on the table before each next key is asked for.
fn walked(
    table: &mut Table<u32, ()>,
    from: Option<u32>,
    mut between: impl FnMut(&mut Table<u32, ()>, u32),
) -> Vec<u32> {
    let mut keys = Vec::new();
    let Some(mut round) = Round::at(table, from) else {
        return keys;
    };
    while let Some(key) = round.next(table) {
        keys.push(key);
        between(table, key);
    }
    keys
}

fn keys(keys: &[u32]) -> Table<u32, ()> {
    let mut table = Table::default();
    for &key in keys {
        table.insert(key, ());
    }
    table
}

/// A walk starts at its key and goes round every key once, and the next
/// walk starts at the key after it: so each step, another end reads first.
#[test]
fn a_walk_starts_at_its_key_visits_each_key_once_and_the_next_starts_after() {
    let mut table = keys(&[2, 4, 6]);
    assert_eq!(walked(&mut table, None, |_, _| {}), [2, 4, 6]);
    assert_eq!(walked(&mut table, Some(4), |_, _| {}), [4, 6, 2]);
    // A start key that is gone leaves the next one after it first, and
    // one past the last wraps to the first.
    assert_eq!(walked(&mut table, Some(3), |_, _| {}), [4, 6, 2]);
    assert_eq!(walked(&mut table, Some(7), |_, _| {}), [2, 4, 6]);
    assert!(walked(&mut keys(&[]), Some(3), |_, _| {}).is_empty());
    // Where the next walk starts.
    let after = |from| Round::at(&table, Some(from)).and_then(|round| round.following(&table));
    assert_eq!(after(2), Some(4));
    assert_eq!(after(4), Some(6));
    assert_eq!(after(6), None, "after the last key the next walk wraps");
}

/// Keys removed during a walk, the start key among them, are not visited
/// after, and the walk still ends: keys keep their places where indexes
/// into a copy would shift.
#[test]
fn a_walk_skips_keys_removed_during_it_and_ends() {
    let mut table = keys(&[1, 2, 3, 4, 5]);
    let seen = walked(&mut table, Some(3), |table, key| {
        if key == 3 {
            table.remove(&3);
            table.remove(&5);
            table.remove(&1);
        }
    });
    assert_eq!(seen, [3, 4, 2]);
}

#[test]
fn refused_and_unopened_elements_retire_at_the_current_time() {
    use fictionet::time::Duration;
    use std::sync::{Arc, Mutex};

    struct Resource(Arc<Mutex<Option<Instant>>>);
    impl Element for Resource {
        fn forward(&mut self, _: Instant, _: Plug, _: Packet, _: &mut Room<'_>, _: &mut Out) {}
        fn plug(&mut self, _: Plug, _: Role, _: &mut Out) -> bool {
            false
        }
        fn closed(&mut self, _: Instant, _: Plug, _: &Ending) {}
        fn retire(&mut self, now: Instant, _: &mut Room<'_>) {
            let previous = self.0.lock().unwrap().replace(now);
            assert!(previous.is_none(), "a resource retires only once");
        }
    }
    #[derive(Default)]
    struct State {
        network: NetState,
        resource: Option<Resource>,
    }
    impl Network for State {
        type Connection = ();
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }
    struct Part(Fabric<Resource>);
    impl From<Fabric<Resource>> for Part {
        fn from(fabric: Fabric<Resource>) -> Self {
            Self(fabric)
        }
    }
    impl Step<State, Part> for Part {
        type Output = ();
        fn step(&mut self, env: &mut Env<'_, State, Part>) -> Poll<()> {
            self.0.step(env)
        }
        fn cancel(self, env: &mut Env<'_, State, Part>) {
            self.0.cancel(env);
        }
    }
    impl Open<State, Part> for Resource {
        fn open(env: &mut Env<'_, State, Part>, _: ElementKey) -> Option<Self> {
            env.state().resource.take()
        }
    }

    for stop_before_open in [false, true] {
        let retired = Arc::new(Mutex::new(None));
        let mut world = World::<State, Part>::new(State {
            resource: Some(Resource(retired.clone())),
            ..State::default()
        });
        let fabric = start(&mut world, Fabric::new());
        let key = world.state_mut().network.add_element();
        let (end, _) = world.link(None);
        if stop_before_open {
            change(&mut world, fabric, Change::Stop);
        }
        change(
            &mut world,
            fabric,
            Change::Open {
                key,
                join: None,
                plugs: vec![(end, Role::Attachment)],
            },
        );
        let now = Instant::ZERO + Duration::from_secs(1);
        assert_eq!(world.step(now), Ok(Turn::Settled));
        assert!(
            world.state().resource.is_none(),
            "no staged resource survives teardown"
        );
        assert!(
            retired.lock().unwrap().is_some_and(|at| at >= now),
            "retirement uses its step's time, including an opening never applied"
        );
    }
}

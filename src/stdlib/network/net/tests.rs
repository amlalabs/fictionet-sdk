//! The network proc in a world that forks, driven by its owner through
//! attachments, and in an async run, driven by tasks through pairs.

use std::net::SocketAddr;

use fictionet::stdlib::layer::{ByteStream, Datagrams};
use fictionet::stdlib::network::tcp::NoSegments;
use fictionet::stdlib::network::{NetState, Network, ip};
use fictionet::stdlib::{NoStack, Proc, Procs};
use fictionet::world::{AttachId, Input, LinkEnd, Turn, World};
use fictionet::{Packet, Seed};
use fictionet_buf::Fork;

use super::super::route::Prefix;
use super::*;

/// A world's state with the stdlib's network in it.
#[derive(Default, Fork)]
struct Wired {
    network: NetState,
}

impl Network for Wired {
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

/// The procs of a world with a net, whose own procs ring it.
struct Kinds;

impl Procs for Kinds {
    type Own = Ring;
    type Stack = NoStack<ByteStream>;
    type Segments = NoSegments;
    type Socket = NoStack<Datagrams<SocketAddr>>;
    type Element = Elem;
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
fn routed() -> (Wiring, NetId, ElementId, [AttachId; 3]) {
    let mut world = Wiring::new(Wired::default());
    let (a, a_end) = attach(&mut world, "a");
    let (b, b_end) = attach(&mut world, "b");
    let (c, c_end) = attach(&mut world, "c");
    let mut net = Net::new();
    let router = net.add(Router::new());
    assert!(net.plug(router, a_end, Role::Route(vec![prefix("10.0.0.1/32")])));
    assert!(net.plug(router, b_end, Role::Route(vec![prefix("10.0.0.0/24")])));
    assert!(net.plug(router, c_end, Role::Fallback));
    let id = start(&mut world, net);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    (world, id, router, [a, b, c])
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert!(!world.wants(b), "b's end was closed with its last route");
    send(&mut world, a, packet("10.0.0.1", "10.0.0.9", 64));
    assert_eq!(destinations(&mut world, d).len(), 1);
    world.detach(d);
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
    assert_eq!(taken(&mut world, b).len(), frames);
}

/// A world with a LAN of three members and a gateway, each a sandbox.
fn lan() -> (Wiring, [AttachId; 4]) {
    let mut world = Wiring::new(Wired::default());
    let mut net = Net::new();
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
    let mut net: Net = Net::new();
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
    let mut net = Net::new();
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
    assert_eq!(world.step(world.now()).unwrap(), Turn::Settled);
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
        let mut net = Net::new();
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

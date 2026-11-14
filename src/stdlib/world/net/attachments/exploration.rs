//! The production attachment filter and fabric under a small owner schedule.
//! The account is independent of the forwarding code: admitted input equals
//! delivered output, packets still charged in core links, and counted full
//! output drops. Only valid, unfragmented packets are offered in this case.

use super::*;
use fictionet::stdlib::network::net::{self, Change, Fabric, NoMachine, Open, Router};
use fictionet::stdlib::network::{ElementKey, NetState, Network};
use fictionet::world::{AttachId, Env, Input, Step, Turn, World};
use std::collections::BTreeMap;
use std::task::Poll;

/// A production forwarding boundary, or a deliberately wrong holder.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Control {
    /// Every production rule is kept.
    Correct,
    /// An element drops its input without forwarding or counting a drop.
    LosesPacket,
    /// Retirement erases the address's last sender.
    ForgetsSender,
}

/// One action of the attachments' owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Move {
    /// Offer the next numbered packet from this sandbox.
    Send(usize),
    /// Receive the outside attachment's next packet.
    Take,
    /// Run ready production procs to quiescence.
    Step,
    /// Close this sandbox's attachment after its last input was read.
    Detach(usize),
}

/// An independently checked ownership or packet-accounting failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// An admitted packet is missing or appears more than once.
    Conservation,
    /// Core queues retain bytes without the corresponding charge.
    Unpaid,
    /// Delivered packets from a sender are duplicated or reordered.
    Order,
    /// The last sender of an address was forgotten or misidentified.
    Attribution,
    /// Retirement selects another sandbox's or a host's peer for reset.
    Ownership,
    /// Retirement repeats or leaves a live attachment entry or lease.
    Retirement,
}

enum Piece {
    Router(Router),
    Filter(SandboxFilter, Control),
}
impl Element for Piece {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        room: &mut Room<'_>,
        out: &mut Out,
    ) {
        match self {
            Self::Router(router) => router.forward(now, from, packet, room, out),
            Self::Filter(_, Control::LosesPacket) => drop(packet),
            Self::Filter(filter, _) => Element::forward(filter, now, from, packet, room, out),
        }
    }
    fn on_wake(&mut self, now: Instant, room: &mut Room<'_>, out: &mut Out) {
        match self {
            Self::Router(router) => router.on_wake(now, room, out),
            Self::Filter(filter, _) => filter.on_wake(now, room, out),
        }
    }
    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match self {
            Self::Router(router) => router.plug(plug, role, out),
            Self::Filter(filter, _) => filter.plug(plug, role, out),
        }
    }
    fn closed(&mut self, now: Instant, plug: Plug, ending: &Ending) {
        match self {
            Self::Router(router) => router.closed(now, plug, ending),
            Self::Filter(filter, _) => filter.closed(now, plug, ending),
        }
    }
    fn retire(&mut self, now: Instant, room: &mut Room<'_>) {
        match self {
            Self::Router(router) => router.retire(now, room),
            Self::Filter(filter, control) => {
                filter.retire(now, room);
                if *control == Control::ForgetsSender {
                    filter
                        .context
                        .hooks
                        .by_addr
                        .lock()
                        .retain(|_, sender| sender.id != filter.owner);
                }
            }
        }
    }
}

#[derive(Default)]
struct State {
    network: NetState,
    pending: BTreeMap<ElementKey, Piece>,
}
impl Network for State {
    type Connection = ();
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}
impl Open<State, Part> for Piece {
    fn open(env: &mut Env<'_, State, Part>, key: ElementKey) -> Option<Self> {
        env.state().pending.remove(&key)
    }
}
struct Part(Fabric<Piece, NoMachine>);
impl From<Fabric<Piece, NoMachine>> for Part {
    fn from(fabric: Fabric<Piece, NoMachine>) -> Self {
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

/// The real fabric, its attachments and the independent owner's account.
pub struct Lab {
    world: World<State, Part>,
    context: Arc<Context>,
    attachments: [AttachId; 2],
    sink: AttachId,
    owners: [u64; 2],
    sent: [u8; 2],
    received: [Vec<u8>; 2],
    detached: [bool; 2],
    retired: Arc<Mutex<Vec<u64>>>,
    aborts: Arc<Mutex<Vec<Vec<IpAddr>>>>,
    cost: usize,
}

fn source(side: usize) -> Ipv4Addr {
    Ipv4Addr::new(192, 0, 2, 2 + side as u8)
}
fn destination() -> IpAddr {
    "198.51.100.1".parse().unwrap()
}
fn packet(side: usize, sequence: u8) -> Packet {
    ip::packet(
        source(side).into(),
        destination(),
        253,
        &[side as u8, sequence],
    )
}

impl Lab {
    /// Two filtered sandboxes and one bounded outside attachment.
    pub fn new(control: Control) -> Self {
        let mut world = World::new(State::default());
        let cost = packet(0, 0).chunk().capacity() + fictionet::PACKET_COST;
        let attachments = std::array::from_fn(|side| {
            let payer = world.budget(cost);
            world
                .attach(&format!("sandbox-{side}"), 1500, payer)
                .unwrap()
        });
        let payer = world.budget(cost);
        let sink = world.attach("outside", 1500, payer).unwrap();
        let mut fabric = Fabric::<Piece, NoMachine>::new();
        let router = fabric.add(Piece::Router(Router::new().keep_ttl()));
        assert!(fabric.plug(
            router,
            world.end(sink).unwrap(),
            Role::Route(vec![host_prefix(destination())])
        ));
        let net = net::start(&mut world, fabric);
        let subnet = super::super::addresses::Subnet::new("192.0.2.0/24".parse().unwrap()).unwrap();
        let machines = Arc::new(Mutex::new(super::super::hosts::World::new(
            super::super::Pools::NONE,
        )));
        let retired = Arc::new(Mutex::new(Vec::new()));
        let detached = retired.clone();
        let hooks = Arc::new(Hooks {
            refused_observe: None,
            tls_observe: None,
            dns_observe: None,
            attachment_observe: Some(Arc::new(move |change| {
                if matches!(
                    change.change,
                    super::super::AttachmentChange::Detached { .. }
                ) {
                    detached.lock().push(change.sandbox.id);
                }
            })),
            by_addr: Mutex::default(),
            routes: Mutex::default(),
            conns: AtomicU64::new(0),
            attached: Mutex::default(),
            destinations: Destinations {
                subnets: vec![subnet.prefix],
                gateways: vec![subnet.gateway.into()],
                trusted: vec![host_prefix(destination())],
                machines: Machines::new(&machines),
            },
        });
        let aborts = Arc::new(Mutex::new(Vec::new()));
        let observed = aborts.clone();
        let context = Arc::new(Context {
            bindings: Bindings::new(subnet, None, Arc::default()),
            hooks,
            sandbox_budget: 4096,
            egress: None,
            wires: super::super::Wires { net, router },
            abort_peers: Arc::new(move |which| {
                observed.lock().push(
                    [source(0).into(), source(1).into(), destination()]
                        .into_iter()
                        .filter(|addr| which(*addr))
                        .collect(),
                );
            }),
        });
        let owners = std::array::from_fn(|side| {
            let owner = context.bindings.new_owner();
            context
                .hooks
                .attached
                .lock()
                .insert(owner, Some(Budget::new(4096)));
            let filter = SandboxFilter::new(
                &context,
                owner,
                Arc::from(format!("sandbox-{side}")),
                Instant::ZERO,
                Kind::Subnet {
                    bound: None,
                    bound6: None,
                    reassembly: Reassembly::new(Budget::new(4096)),
                },
            );
            let key = world.state_mut().network.add_element();
            world
                .state_mut()
                .pending
                .insert(key, Piece::Filter(filter, control));
            let end = world.end(attachments[side]).unwrap();
            net::change(
                &mut world,
                net,
                Change::Open {
                    key,
                    join: Some((router, Role::Route(Vec::new()))),
                    plugs: vec![(end, Role::Attachment)],
                },
            );
            owner
        });
        assert_eq!(world.step(Instant::ZERO), Ok(Turn::Settled));
        Self {
            world,
            context,
            attachments,
            sink,
            owners,
            sent: [0; 2],
            received: [Vec::new(), Vec::new()],
            detached: [false; 2],
            retired,
            aborts,
            cost,
        }
    }

    /// Every enabled action within the finite packet and detach bounds.
    pub fn moves(&self, out: &mut Vec<Move>) {
        let queued = |attachment| {
            self.world
                .view()
                .links()
                .find(|link| link.attachment == Some(attachment))
                .map_or(0, |link| {
                    link.ends.iter().map(|end| end.queued).sum::<usize>()
                })
        };
        for side in 0..2 {
            if self.sent[side] < 2 && queued(self.attachments[side]) == 0 {
                out.push(Move::Send(side));
            }
            if self.sent[side] == 2
                && !self.detached[side]
                && queued(self.attachments[side]) == 0
                && self
                    .context
                    .hooks
                    .by_addr
                    .lock()
                    .contains_key(&source(side).into())
            {
                out.push(Move::Detach(side));
            }
        }
        if queued(self.sink) > 0 {
            out.push(Move::Take);
        }
        if self.world.view().ready().next().is_some() {
            out.push(Move::Step);
        }
    }

    /// Perform one action through the production world interfaces.
    pub fn apply(&mut self, next: Move) {
        match next {
            Move::Send(side) => {
                self.world
                    .input(Input::Packet {
                        attachment: self.attachments[side],
                        frame: packet(side, self.sent[side]),
                    })
                    .unwrap();
                self.sent[side] += 1;
            }
            Move::Take => {
                let packet = self.world.egress(self.sink).expect("a queued packet");
                let header = Header::parse(&packet).unwrap();
                let body = header.payload(&packet);
                self.received[body[0] as usize].push(body[1]);
            }
            Move::Step => {
                assert_eq!(self.world.step(self.world.now()), Ok(Turn::Settled));
            }
            Move::Detach(side) => {
                self.detached[side] = true;
                self.world.detach(self.attachments[side]);
            }
        }
    }

    /// Check the packet account, paid queues and attachment ownership.
    pub fn check(&self) -> Result<(), Violation> {
        let queued: usize = self
            .world
            .view()
            .links()
            .flat_map(|link| link.ends)
            .map(|end| end.queued)
            .sum();
        let held: usize = self
            .world
            .view()
            .links()
            .flat_map(|link| link.ends)
            .map(|end| end.held)
            .sum();
        let delivered = self.received.iter().map(Vec::len).sum::<usize>();
        if self.sent.iter().map(|n| *n as usize).sum::<usize>()
            != delivered + queued + self.world.state().network.full() as usize
        {
            return Err(Violation::Conservation);
        }
        if held != queued * self.cost {
            return Err(Violation::Unpaid);
        }
        for side in 0..2 {
            if self.received[side]
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
            {
                return Err(Violation::Order);
            }
            if let Some(sender) = self.context.hooks.by_addr.lock().get(&source(side).into()) {
                if sender.id != self.owners[side] {
                    return Err(Violation::Attribution);
                }
            } else if self.retired.lock().contains(&self.owners[side]) {
                return Err(Violation::Attribution);
            }
        }
        let retired = self.retired.lock();
        if retired.len() != self.aborts.lock().len() {
            return Err(Violation::Ownership);
        }
        for (owner, peers) in retired.iter().zip(self.aborts.lock().iter()) {
            let side = self.owners.iter().position(|id| id == owner).unwrap();
            if peers != &[IpAddr::V4(source(side))] {
                return Err(Violation::Ownership);
            }
            if self.context.hooks.attached.lock().contains_key(owner)
                || self.context.bindings.bound(*owner).v4.is_some()
                || retired.iter().filter(|id| *id == owner).count() != 1
            {
                return Err(Violation::Retirement);
            }
        }
        Ok(())
    }

    /// Both sandbox lifetimes ended and every surviving packet was received.
    pub fn settled(&self) -> bool {
        self.detached.iter().all(|done| *done)
            && self.retired.lock().len() == 2
            && self
                .world
                .view()
                .links()
                .all(|link| link.ends.iter().all(|end| end.queued == 0))
    }
}

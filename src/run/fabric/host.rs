//! A machine's IP layer and transports, owned by one world proc.

use std::task::Poll;

use super::{MachineHandle, RunListener};
use crate::stdlib::layer::{Admit, Budget, Driver, PacketCommand, PacketEvent, Works};
use crate::stdlib::network::net::{EndHost, Machine, MachineOut};
use crate::stdlib::network::{MachineId, icmp, ip, packet};
use crate::world::{AskId, Charge, Env, LinkEnd, ProcId, Step};
use crate::{AsyncState, Cx, Packet, RunBoxedWork, RunProc, Stream, Waking};

pub(super) struct Config {
    cx: Cx,
    factory: packet::Factory,
    icmp: icmp::Options,
}

impl MachineHandle {
    /// Selects the machine's IP layer before publishing its route.
    pub fn configure_ip(&self, cx: &Cx, icmp: icmp::Options, factory: &packet::Factory) {
        let mut pending = self.pending.lock();
        assert!(
            pending.installed.is_none(),
            "IP is configured before publication"
        );
        pending.ip = Some(Config {
            cx: cx.clone(),
            factory: factory.clone(),
            icmp,
        });
    }
}

struct Mount {
    cx: Cx,
    prepared: Option<crate::stdlib::network::endpoint::Prepared>,
    host: Option<MachineId>,
}

impl RunHost {
    pub(crate) fn mount(
        cx: Cx,
        prepared: crate::stdlib::network::endpoint::Prepared,
    ) -> impl crate::RunStep<Output = crate::Result> + Unpin {
        Mount {
            cx,
            prepared: Some(prepared),
            host: None,
        }
    }
}

impl Step<AsyncState, RunProc> for Mount {
    type Output = crate::Result;
    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        if let Some(mut prepared) = self.prepared.take() {
            let wire = prepared.inner.take().expect("mounted once");
            self.host = Some(prepared.machine.mount_in(env, &self.cx, wire));
        }
        if env
            .state()
            .machines
            .contains_key(&self.host.expect("mounted before waiting"))
        {
            Poll::Pending
        } else {
            Poll::Ready(Ok(()))
        }
    }
}

/// The fabric's reference to an independently scheduled machine.
pub struct RunHost {
    machine: MachineId,
    proc: ProcId,
    ingress: LinkEnd,
}

impl Machine<AsyncState, RunProc> for RunHost {
    fn open(
        env: &mut Env<'_, AsyncState, RunProc>,
        machine: MachineId,
        post: LinkEnd,
    ) -> Option<Self> {
        Self::spawn(env, machine, post, None)
    }

    fn arrive(
        &mut self,
        env: &mut Env<'_, AsyncState, RunProc>,
        packet: Packet,
        _: &mut MachineOut,
    ) {
        let _ = env.send(self.ingress, packet);
    }

    fn run(&mut self, env: &mut Env<'_, AsyncState, RunProc>, _: &mut MachineOut) {
        env.ring(self.proc);
    }

    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        env.state().machine_commands.remove(&self.machine);
        env.state().machines.remove(&self.machine);
        env.cancel(self.proc);
    }
}

impl RunHost {
    pub(super) fn on_wire(
        env: &mut Env<'_, AsyncState, RunProc>,
        machine: MachineId,
        wire: LinkEnd,
    ) -> Option<ProcId> {
        Self::spawn(env, machine, wire, Some(wire)).map(|host| host.proc)
    }

    fn spawn(
        env: &mut Env<'_, AsyncState, RunProc>,
        machine: MachineId,
        post: LinkEnd,
        wire: Option<LinkEnd>,
    ) -> Option<Self> {
        let seed = env.state().machines.get(&machine)?.seed;
        let handle = env
            .state()
            .machine_commands
            .get(&machine)
            .and_then(super::WeakMachine::upgrade);
        let config = handle
            .as_ref()
            .and_then(|handle| handle.pending.lock().ip.take());
        let (budget, stack, icmp, region) = match config {
            Some(config) => {
                let budget = config.cx.budget(usize::MAX);
                let stack = config.factory.build(packet::Opening {
                    cx: config.cx.clone(),
                    addr: handle.as_ref().unwrap().addr(),
                    budget: budget.clone(),
                });
                (budget, stack, config.icmp, Some(config.cx.job_region()))
            }
            None => (
                Budget::unlimited(),
                packet::Stack::new(packet::IpLayer::host()),
                icmp::Options::default(),
                None,
            ),
        };
        let region = region.or_else(|| crate::JobRegion::current(env.state()));
        let (incoming, ingress) = match wire {
            Some(wire) => (wire, wire),
            None => env.inbox(None),
        };
        let (outgoing, transport) = env.inbox(None);
        let proc = env.spawn(crate::run::RunOwn::Work(crate::RunPickStep::new(
            HostProc {
                owner: env.id(),
                machine,
                host: None,
                incoming,
                outgoing,
                transport,
                post,
                driver: Driver::new(stack, Stream::new(seed), budget, env.now()),
                work: Works::new(),
                input: None,
                output: None,
                ask: None,
                ingress_closed: false,
                ingress_ended: false,
                transports_ended: false,
                output_ended: false,
                egress_ended: false,
                icmp,
                region,
                handle: handle.as_ref().map(MachineHandle::downgrade),
            },
        )));
        env.give(incoming, proc);
        env.give(outgoing, proc);
        Some(Self {
            machine,
            proc,
            ingress,
        })
    }
}

struct HeldPacket {
    packet: Packet,
    charge: Charge,
}

struct HostProc {
    owner: ProcId,
    machine: MachineId,
    host: Option<EndHost<RunListener>>,
    incoming: LinkEnd,
    outgoing: LinkEnd,
    transport: LinkEnd,
    post: LinkEnd,
    driver: Driver<packet::Stack>,
    work: Works<RunBoxedWork>,
    input: Option<HeldPacket>,
    output: Option<HeldPacket>,
    ask: Option<AskId>,
    ingress_closed: bool,
    ingress_ended: bool,
    transports_ended: bool,
    output_ended: bool,
    egress_ended: bool,
    icmp: icmp::Options,
    region: Option<crate::JobRegion>,
    handle: Option<super::WeakMachine>,
}

impl fictionet_buf::Audit for HostProc {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.driver.audit(held);
        self.work.audit(held);
        for packet in [&self.input, &self.output].into_iter().flatten() {
            packet.packet.audit(held);
        }
        if self.icmp.ipv4_fields.is_some() {
            held.unseen::<icmp::Ipv4Fields>();
        }
        // The host holds addresses, keys and core identities. Its queues
        // and child transports live in the world. The region is an
        // identity guard and the frontend handle is weak.
    }
}

impl HostProc {
    fn finish(&mut self, env: &mut Env<'_, AsyncState, RunProc>) {
        env.ring(self.owner);
        if let Some(host) = self.host.take() {
            host.cancel(env);
        }
        env.state().machine_commands.remove(&self.machine);
        env.state().machines.remove(&self.machine);
        self.work.cancel(env);
        self.driver.cancel(env.room());
        for held in [self.input.take(), self.output.take()]
            .into_iter()
            .flatten()
        {
            env.release(held.charge);
        }
        if let Some(ask) = self.ask.take() {
            env.forget(ask);
        }
    }

    fn closing(&self, state: &mut AsyncState) -> bool {
        (self.transports_ended
            || self
                .handle
                .as_ref()
                .is_some_and(|handle| handle.upgrade().is_none()))
            && self.host.as_ref().is_some_and(|host| host.quiescent(state))
    }

    fn advance(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> crate::Result<bool> {
        let mut moved = false;
        let closing = self.closing(env.state());
        if self.input.is_none() && !self.ingress_closed {
            match env.recv_paid(self.incoming) {
                Ok(Some((packet, charge))) => {
                    self.input = Some(HeldPacket { packet, charge });
                    moved = true;
                }
                Err(_) => {
                    self.ingress_closed = true;
                    if let Some(handle) = self.handle.as_ref().and_then(super::WeakMachine::upgrade)
                    {
                        handle.end_ingress();
                    }
                    moved = true;
                }
                Ok(None) => {
                    if closing && env.queued(self.incoming) == 0 {
                        // A directly mounted machine reads and writes the
                        // same wire end. End ingress through the IP layer;
                        // closing the wire here would discard its final reply.
                        self.ingress_closed = true;
                        moved = true;
                    }
                }
            }
        }
        if let Some(HeldPacket { packet, charge }) = self.input.take() {
            match self
                .driver
                .deliver(env.room(), PacketEvent::Packet(packet))
                .map_err(crate::Error::boxed)?
            {
                Admit::Taken | Admit::Closed(_) => {
                    env.release(charge);
                    moved = true;
                }
                Admit::Blocked(PacketEvent::Packet(packet))
                | Admit::Partial(PacketEvent::Packet(packet)) => {
                    self.input = Some(HeldPacket { packet, charge });
                }
                Admit::Blocked(PacketEvent::Ended) | Admit::Partial(PacketEvent::Ended) => {
                    env.release(charge)
                }
            }
        }
        if self.ingress_closed && self.input.is_none() && !self.ingress_ended {
            match self
                .driver
                .deliver(env.room(), PacketEvent::Ended)
                .map_err(crate::Error::boxed)?
            {
                Admit::Taken | Admit::Closed(_) => {
                    self.ingress_ended = true;
                    moved = true;
                }
                Admit::Blocked(_) | Admit::Partial(_) => {}
            }
        }
        if self.output.is_none() {
            if let Ok(Some((packet, charge))) = env.recv_paid(self.outgoing) {
                self.output = Some(HeldPacket { packet, charge });
                moved = true;
            }
        }
        if let Some(HeldPacket { packet, charge }) = self.output.take() {
            match self
                .driver
                .command(env.room(), PacketCommand::Send(packet))
                .map_err(crate::Error::boxed)?
            {
                Admit::Taken | Admit::Closed(_) => {
                    env.release(charge);
                    moved = true;
                }
                Admit::Blocked(PacketCommand::Send(packet))
                | Admit::Partial(PacketCommand::Send(packet)) => {
                    self.output = Some(HeldPacket { packet, charge });
                }
                Admit::Blocked(PacketCommand::End) | Admit::Partial(PacketCommand::End) => {
                    env.release(charge)
                }
            }
        }
        if closing
            && self.transports_ended
            && !self.output_ended
            && self.output.is_none()
            && env.queued(self.outgoing) == 0
        {
            match self
                .driver
                .command(env.room(), PacketCommand::End)
                .map_err(crate::Error::boxed)?
            {
                Admit::Taken | Admit::Closed(_) => {
                    self.output_ended = true;
                    moved = true;
                }
                Admit::Blocked(_) | Admit::Partial(_) => {}
            }
        }
        moved |= self
            .driver
            .run(env.room())
            .map_err(|error| crate::Error::msg(error.to_string()))?;
        let mut checked = None;
        self.driver.send_above(env.room(), |event| {
            if checked.is_some() || self.output.is_some() {
                return Admit::Blocked(event);
            }
            checked = Some(event);
            Admit::Taken
        });
        if let Some(PacketEvent::Packet(packet)) = checked {
            let header = packet.header();
            let handle = self.handle.as_ref().and_then(super::WeakMachine::upgrade);
            if handle.as_ref().is_some_and(|handle| {
                header.dst != handle.addr
                    && !(header.protocol == ip::protocol::UDP
                        && handle.pending.lock().groups.contains(&header.dst))
            }) {
                return Ok(true);
            }
            let mut replies = MachineOut::default();
            if matches!(header.protocol, ip::protocol::ICMP | ip::protocol::ICMPV6)
                && !matches!(
                    packet.sort(),
                    packet::Sort::Transport(crate::stdlib::network::Transport::Tcp)
                )
            {
                if let Some(reply) = self.icmp.echo_reply(packet.bytes(), header.dst) {
                    replies.send(reply);
                }
            } else if header.protocol == ip::protocol::UDP {
                let policy = handle.as_ref().map(|handle| {
                    let pending = handle.pending.lock();
                    (
                        header.dst == handle.addr || pending.groups.contains(&header.dst),
                        header.dst != handle.addr,
                        pending.udp,
                        pending.icmp.clone(),
                    )
                });
                let (accepts, group, settings, icmp) =
                    policy.unwrap_or((true, false, Default::default(), self.icmp.clone()));
                if accepts {
                    let header = header.clone();
                    crate::stdlib::network::net::host::datagram(
                        env,
                        self.machine,
                        &header,
                        packet.into_packet(),
                        &mut replies,
                        &icmp,
                        group,
                        settings.port_zero == crate::stdlib::network::udp::PortZero::Silent,
                    );
                }
            } else {
                self.host
                    .as_mut()
                    .unwrap()
                    .arrive(env, packet.into_packet(), &mut replies);
            }
            for reply in replies.drain() {
                // Replies re-enter the machine through the same paid lane
                // as transport output; both pass through its IP layer.
                let _ = env.send(self.transport, reply);
            }
            moved = true;
        } else if matches!(checked, Some(PacketEvent::Ended)) {
            self.host.as_mut().unwrap().end_ingress(env);
            self.transports_ended = true;
            moved = true;
        }
        moved |= self
            .driver
            .send_below_with(env, |env, command| match command {
                PacketCommand::Send(packet) => match env.send(self.post, packet) {
                    Ok(()) => Admit::Taken,
                    Err(packet) => Admit::Blocked(PacketCommand::Send(packet)),
                },
                PacketCommand::End => {
                    self.egress_ended = true;
                    Admit::Taken
                }
            });
        moved |= self.work.take(env, |env| self.driver.take_work(env.room()));
        moved |= self
            .work
            .step(env, |env, done| self.driver.complete(env.room(), done))
            .map_err(crate::Error::boxed)?;
        Ok(moved)
    }
}

impl Step<AsyncState, RunProc> for HostProc {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        if self.host.is_none() {
            self.host = EndHost::open(env, self.machine, self.transport);
            if self.host.is_none() {
                self.finish(env);
                return Poll::Ready(());
            }
        }
        let mut replies = MachineOut::default();
        self.host.as_mut().unwrap().run(env, &mut replies);
        for reply in replies.drain() {
            let _ = env.send(self.transport, reply);
        }
        let ask = *self.ask.get_or_insert_with(|| env.ask());
        let _ = env.ask_again(ask);
        self.driver.set_waker(&env.state().answering(ask));
        self.driver.set_now(env.now());
        let parent = std::mem::replace(&mut env.state().job_parent, self.region.clone());
        let refused = self.driver.refusals();
        let mut result = Poll::Pending;
        for round in 0..crate::world::TURN {
            match self.advance(env) {
                Ok(false) => {
                    if self.closing(env.state())
                        && self.transports_ended
                        && self.egress_ended
                        && self.input.is_none()
                        && self.output.is_none()
                        && !self.driver.holds_output()
                        && self.work.len() == 0
                        && env.queued(self.incoming) == 0
                        && env.queued(self.outgoing) == 0
                    {
                        self.finish(env);
                        result = Poll::Ready(());
                    }
                    break;
                }
                Ok(true) if round + 1 == crate::world::TURN => env.again(),
                Ok(true) => {}
                Err(_) => {
                    self.finish(env);
                    result = Poll::Ready(());
                    break;
                }
            }
        }
        env.state().job_parent = parent;
        if result.is_pending() {
            self.driver.wake_when_freed(refused);
            if let Some(at) = self.driver.deadline() {
                if at <= env.now() {
                    env.again();
                } else {
                    let _ = env.wake_at(at);
                }
            }
        }
        result
    }

    fn cancel(mut self, env: &mut Env<'_, AsyncState, RunProc>) {
        self.finish(env);
    }
}

//! Port ownership in the production TCP allocator.
//!
//! The finite environment issues seven commands, with literal ports zero,
//! one and both ends of the ephemeral range. Both boundary cursors start
//! the real, uncompressed allocator. State identity reads current ownership
//! and the remaining environment commands. Time stays fixed, no packets
//! arrive, and every output queue is drained before the next command.
//! This exploration makes no fairness or liveness claim.
//!
//! Host preparation runs the public synchronous installation API in a real
//! lab. A transparent TCP factory records actual retained listeners, the
//! network handle reads committed services, and sharing callbacks observe
//! preparation and publication. The network lock makes installation atomic
//! to handle queries; intermediate publication is observed through the
//! commit callbacks, not by reading private maps during the call. From no
//! services, four installations follow one another on the same machine,
//! each any declaration sequence of length one through three, or a retry
//! of a rejected one's fresh ports, so every installed subset is reached
//! before every later declaration.

use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;

use fictionet::Entropy;
use fictionet::stdlib::layer::{
    Admit, Budget, Child, Closing, Driver, MessageCommand, MuxCommand, MuxEvent, ScopeSource,
};
use fictionet::stdlib::network::tcp::{Bindings, Options, TcpLayer};
use fictionet::stdlib::network::transport::{Request, TcpControl};
use fictionet::time::Instant;

use crate::{Model, StateKey};

const PORTS: [u16; 4] = [0, 1, 49152, 65535];
const COMMANDS: usize = 7;
/// How many host installations the registered preparation exploration
/// makes, one after another on the same machine, retries included.
pub const INSTALLATIONS: usize = 4;

/// A finite command environment for the real allocator.
pub struct Allocation;

/// Exhaustion and release in the complete production ephemeral range.
pub struct Exhaustion;

/// An allocator command or its initial boundary cursor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// Start at the low or high end of the ephemeral range.
    Start(bool),
    /// Fill every ephemeral reservation through real listen commands.
    Fill,
    /// Bind a literal listener.
    Listen(u16),
    /// Release a listener.
    Unlisten(u16),
    /// Connect to this literal destination port.
    Connect(u16),
    /// Release an outgoing connection through its real child handle.
    Remove(u16),
}

/// The live driver and independent observations of API requests.
pub struct AllocationState {
    driver: Option<Driver<TcpLayer>>,
    commands: usize,
    high_entropy: bool,
    released: bool,
    children: BTreeMap<u16, Child>,
    violation: Option<Violation>,
}

/// A property of local ownership or a transition was broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A literal bind did not agree with prior ownership.
    Listen,
    /// Counts differ from actual listener and client owners.
    Conservation,
    /// A listener and outgoing connection share a local port.
    Exclusive,
    /// A client source or allocator cursor is outside the ephemeral range.
    Ephemeral,
    /// Allocation did not select the first available candidate.
    Available,
    /// A connection changed the destination requested by its caller.
    Destination,
    /// Releasing an owner did not release its reservation.
    Release,
}

/// Allocation state at a drained command boundary in the fixed-time domain.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AllocationKey {
    commands: usize,
    high_entropy: bool,
    released: bool,
    bindings: Option<Bindings>,
    deadline: Option<Instant>,
    violation: Option<Violation>,
}

impl StateKey for AllocationState {
    type Key = AllocationKey;
    type Clock = Instant;
    fn key(&self) -> AllocationKey {
        AllocationKey {
            commands: self.commands,
            high_entropy: self.high_entropy,
            released: self.released,
            bindings: self.driver.as_ref().map(|d| d.layer().bindings()),
            deadline: self.driver.as_ref().and_then(Driver::deadline),
            violation: self.violation,
        }
    }
    fn clock(&self) -> Instant {
        Instant::ZERO
    }
}

struct BoundaryEntropy(bool);
impl Entropy for BoundaryEntropy {
    fn fill_random(&self, out: &mut [u8]) {
        out.fill(u8::from(self.0));
    }
    fn random_below(&self, bound: u64) -> u64 {
        if self.0 { bound.saturating_sub(1) } else { 0 }
    }
}

fn command(driver: &mut Driver<TcpLayer>, command: TcpControl) {
    assert!(matches!(
        driver.command(MuxCommand::control(MessageCommand::Send(command))),
        Ok(Admit::Taken)
    ));
}

fn drive(driver: &mut Driver<TcpLayer>, children: &mut BTreeMap<u16, Child>) {
    loop {
        driver.run().expect("the TCP driver progresses");
        let mut moved = false;
        driver.send_above(|event| {
            moved = true;
            if let MuxEvent::Opened(child, opening, _) = event {
                children.insert(opening.local.port(), child);
            }
            Admit::Taken
        });
        driver.send_below(|_| {
            moved = true;
            Admit::Taken
        });
        if !moved {
            break;
        }
    }
}

impl Model for Allocation {
    type State = AllocationState;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> AllocationState {
        AllocationState {
            driver: None,
            commands: 0,
            high_entropy: false,
            released: false,
            children: BTreeMap::new(),
            violation: None,
        }
    }
    fn choices(&self, state: &AllocationState, out: &mut Vec<Choice>) {
        let Some(driver) = &state.driver else {
            out.extend([Choice::Start(false), Choice::Start(true)]);
            return;
        };
        if state.commands > COMMANDS {
            return;
        }
        for port in PORTS {
            out.extend([Choice::Listen(port), Choice::Connect(port)]);
        }
        out.extend(
            driver
                .layer()
                .bindings()
                .listeners
                .into_iter()
                .map(Choice::Unlisten),
        );
        out.extend(state.children.keys().copied().map(Choice::Remove));
    }
    fn apply(&self, state: &mut AllocationState, choice: Choice) {
        state.commands += 1;
        state.released = matches!(choice, Choice::Unlisten(_));
        if let Choice::Start(high) = choice {
            state.high_entropy = high;
            let entropy = Arc::new(BoundaryEntropy(high));
            let layer = TcpLayer::new(
                &ScopeSource::default(),
                IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)),
                Options::default().buffer(64),
                &*entropy,
                Instant::ZERO,
            );
            state.driver = Some(Driver::new(
                layer,
                entropy,
                Budget::unlimited(),
                Instant::ZERO,
            ));
            return;
        }
        let driver = state.driver.as_mut().expect("the allocator was started");
        let before = driver.layer().bindings();
        match choice {
            Choice::Start(_) => unreachable!(),
            Choice::Fill => {
                for port in 49152..=65535 {
                    command(
                        driver,
                        TcpControl::Listen {
                            port,
                            backlog: None,
                            answer: None,
                        },
                    );
                    driver.send_above(|_| Admit::Taken);
                }
            }
            Choice::Listen(port) => command(
                driver,
                TcpControl::Listen {
                    port,
                    backlog: None,
                    answer: None,
                },
            ),
            Choice::Unlisten(port) => command(driver, TcpControl::Unlisten { port }),
            Choice::Connect(port) => command(
                driver,
                TcpControl::Connect {
                    request: Request(state.commands as u64),
                    remote: SocketAddr::new(Ipv4Addr::new(192, 0, 2, 2).into(), port),
                },
            ),
            Choice::Remove(port) => {
                let child = state.children.remove(&port).expect("a live child");
                assert!(matches!(
                    driver.command(child.close(Closing::Failed)),
                    Ok(Admit::Taken)
                ));
            }
        }
        drive(driver, &mut state.children);
        let after = driver.layer().bindings();
        if choice == Choice::Fill
            && (after.listeners != (49152..=65535).collect::<Vec<_>>()
                || after.reservations != (49152..=65535).map(|port| (port, 1)).collect::<Vec<_>>()
                || !after.clients.is_empty())
        {
            state.violation = Some(Violation::Listen);
        }
        if let Choice::Listen(port) = choice {
            let occupied = before.reservations.iter().any(|(p, _)| *p == port);
            if after.listeners.contains(&port) != (before.listeners.contains(&port) || !occupied) {
                state.violation = Some(Violation::Listen);
            }
        }
        if let Choice::Connect(destination) = choice {
            let expected = (0..16384)
                .map(|offset| {
                    49152 + ((u32::from(before.next_port) - 49152 + offset) % 16384) as u16
                })
                .find(|p| {
                    before
                        .reservations
                        .binary_search_by_key(p, |(port, _)| *port)
                        .is_err()
                });
            let added: Vec<_> = after
                .clients
                .iter()
                .filter(|c| !before.clients.contains(c))
                .collect();
            if added.first().map(|c| c.0.port()) != expected
                || added.len() != usize::from(expected.is_some())
            {
                state.violation = Some(Violation::Available);
            } else if added.iter().any(|c| c.1.port() != destination) {
                state.violation = Some(Violation::Destination);
            }
        }
        if let Choice::Remove(port) | Choice::Unlisten(port) = choice
            && after.reservations.iter().any(|(p, _)| *p == port)
        {
            state.violation = Some(Violation::Release);
        }
    }
    fn check(&self, state: &AllocationState) -> Result<(), Violation> {
        if let Some(violation) = state.violation {
            return Err(violation);
        }
        let Some(driver) = &state.driver else {
            return Ok(());
        };
        let bindings = driver.layer().bindings();
        let mut owners = BTreeMap::new();
        for port in &bindings.listeners {
            *owners.entry(*port).or_insert(0usize) += 1;
        }
        for (local, _) in &bindings.clients {
            if local.port() < 49152 {
                return Err(Violation::Ephemeral);
            }
            if bindings.listeners.contains(&local.port()) {
                return Err(Violation::Exclusive);
            }
            *owners.entry(local.port()).or_default() += 1;
        }
        if bindings.next_port < 49152 {
            return Err(Violation::Ephemeral);
        }
        if owners.into_iter().collect::<Vec<_>>() != bindings.reservations {
            return Err(Violation::Conservation);
        }
        Ok(())
    }
    fn settled(&self, _: &AllocationState) -> bool {
        true
    }
}

impl Model for Exhaustion {
    type State = AllocationState;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> AllocationState {
        Allocation.start()
    }
    fn choices(&self, state: &AllocationState, out: &mut Vec<Choice>) {
        match state.commands {
            0 => out.extend([Choice::Start(false), Choice::Start(true)]),
            1 => out.push(Choice::Fill),
            2 => {
                out.extend(PORTS.map(Choice::Connect));
                out.extend([Choice::Unlisten(49152), Choice::Unlisten(65535)]);
            }
            3 if state.released => out.extend(PORTS.map(Choice::Connect)),
            _ => {}
        }
    }
    fn apply(&self, state: &mut AllocationState, choice: Choice) {
        Allocation.apply(state, choice);
    }
    fn check(&self, state: &AllocationState) -> Result<(), Violation> {
        Allocation.check(state)
    }
    fn settled(&self, _: &AllocationState) -> bool {
        true
    }
}

use crate::lab::{LabRun, LabState};
use fictionet::stdlib::layer::{ChildId, CommandOf, Env, EventOf, Layer, Packets};
use fictionet::stdlib::network::ConnError;
use fictionet::stdlib::network::packet::CheckedIpPacket;
use fictionet::stdlib::network::tcp::{self, EndpointState};
use fictionet::stdlib::network::transport::Tcp;
use fictionet::stdlib::world::net::{Application, Arrival, Host, Net, Pools, Port, PreparedShare};
use fictionet::{Cx, Seed};
use std::collections::BTreeSet;
use std::convert::Infallible;
use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::Mutex;
use std::task::{Poll, Waker};

/// Successive installations on one live machine, from no services: each
/// of `installations` commands declares one through three ports, and a
/// failed preparation may be followed by a retry of its distinct,
/// previously uninstalled ports.
pub struct Preparation {
    /// How many installations it makes, retries included.
    pub installations: usize,
}

/// Environment input to real host installation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PreparationChoice {
    /// Try one sequence of literal declarations.
    Declare(Vec<u16>),
    /// Retry fresh ports after rollback.
    Retry,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct PreparationSeen {
    held: Vec<u16>,
    installed: BTreeSet<u16>,
    published: BTreeSet<u16>,
    before: BTreeSet<u16>,
    declarations: Vec<u16>,
    prepared: BTreeSet<u16>,
    rejected: bool,
    violation: Option<PreparationViolation>,
}

/// Host preparation broke ownership, publication or rollback.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PreparationViolation {
    /// Live listeners differ from installed and temporary ownership.
    Ownership,
    /// A declaration was published before all declarations were prepared.
    PrematurePublish,
    /// A failed preparation kept a temporary listener or publication.
    Rollback,
    /// Duplicate declarations or occupied ports did not reject atomically.
    Rejection,
    /// A released port could not subsequently be installed.
    Retry,
    /// The lab stopped before executing a requested operation.
    Progress,
}

#[derive(Default)]
struct PreparationInput {
    command: Option<Vec<u16>>,
    wake: Option<Waker>,
    completed: usize,
    now: Option<Instant>,
}

/// A live world and its pending host requests.
pub struct PreparationState {
    run: LabRun,
    input: Arc<Mutex<PreparationInput>>,
    seen: Arc<Mutex<PreparationSeen>>,
    commands: usize,
}

/// Current ownership and environment state at every preparation boundary.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PreparationKey {
    commands: usize,
    seen: PreparationSeen,
    lab: LabState,
}

impl StateKey for PreparationState {
    type Key = PreparationKey;
    type Clock = Instant;
    fn key(&self) -> PreparationKey {
        PreparationKey {
            commands: self.commands,
            seen: self.seen.lock().unwrap().clone(),
            lab: self.run.state(),
        }
    }
    fn clock(&self) -> Instant {
        self.input.lock().unwrap().now.unwrap_or(Instant::ZERO)
    }
}

struct ObservedTcp {
    inner: TcpLayer,
    seen: Arc<Mutex<PreparationSeen>>,
}

impl Drop for ObservedTcp {
    fn drop(&mut self) {
        self.seen.lock().unwrap().held.clear();
    }
}

impl Layer for ObservedTcp {
    type Lower = Packets<CheckedIpPacket, fictionet::Packet>;
    type Upper = Tcp;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;
    fn report_bytes(report: &()) -> Option<usize> {
        TcpLayer::report_bytes(report)
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Infallible> {
        self.inner.on_event(env, event)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Infallible> {
        let result = self.inner.on_command(env, command);
        self.seen.lock().unwrap().held = self.inner.bindings().listeners;
        result
    }
    fn on_timer(&mut self, env: &mut Env<'_, ()>, timer: ()) -> Result<(), Infallible> {
        self.inner.on_timer(env, timer)
    }
    fn on_done(&mut self, env: &mut Env<'_, ()>, done: ()) -> Result<(), Infallible> {
        self.inner.on_done(env, done)
    }
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        self.inner.advance(env)
    }
    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<CommandOf<Self::Lower>> {
        self.inner.take_command(env)
    }
    fn take_event(&mut self) -> Option<EventOf<Self::Upper>> {
        self.inner.take_event()
    }
    fn take_urgent(&mut self) -> Option<EventOf<Self::Upper>> {
        self.inner.take_urgent()
    }
    fn take_work(&mut self) -> Option<()> {
        self.inner.take_work()
    }
}

impl EndpointState for ObservedTcp {
    fn read_verdict(&mut self, child: ChildId) -> tcp::Verdict {
        self.inner.read_verdict(child)
    }
    fn write_verdict(&self, child: ChildId) -> tcp::Verdict {
        self.inner.write_verdict(child)
    }
    fn connect_verdict(&self, child: ChildId) -> tcp::Verdict {
        EndpointState::connect_verdict(&self.inner, child)
    }
    fn end_verdict(&self, child: ChildId) -> Option<ConnError> {
        self.inner.end_verdict(child)
    }
    fn gone(&self, child: ChildId) -> bool {
        EndpointState::gone(&self.inner, child)
    }
    fn peers(&self) -> BTreeSet<IpAddr> {
        self.inner.peers()
    }
    fn child_ids(&self) -> Vec<ChildId> {
        self.inner.child_ids()
    }
    fn busy(&self) -> bool {
        self.inner.busy()
    }
    fn limit_isolated_peers(&mut self, isolated: Box<dyn Fn(IpAddr) -> bool + Send>) {
        self.inner.limit_isolated_peers(isolated);
    }
}

struct UnusedApplication;
impl Application for UnusedApplication {
    fn serve_connection(&self, _: Cx, _: Arrival) -> Pin<Box<dyn Future<Output = ()> + Send>> {
        Box::pin(async {})
    }
}

fn declaration(port: u16, seen: &Arc<Mutex<PreparationSeen>>) -> Port {
    let mut service = Port::new(UnusedApplication);
    let seen = seen.clone();
    // This closure accepts its first preparation and refuses any attempt
    // to share it. Each declaration receives a distinct closure.
    let called = Arc::new(std::sync::atomic::AtomicBool::new(false));
    service.sharing = Some(Arc::new(move |_, _, _| {
        if called.swap(true, std::sync::atomic::Ordering::SeqCst) {
            return None;
        }
        let mut state = seen.lock().unwrap();
        if state.published != state.before {
            state.violation = Some(PreparationViolation::PrematurePublish);
        }
        state.prepared.insert(port);
        let owners: BTreeSet<_> = state.before.union(&state.prepared).copied().collect();
        if state.held.iter().copied().collect::<BTreeSet<_>>() != owners {
            state.violation = Some(PreparationViolation::Ownership);
        }
        drop(state);
        let seen = seen.clone();
        Some(PreparedShare::new(move || {
            let mut state = seen.lock().unwrap();
            let requested: BTreeSet<_> = state.declarations.iter().copied().collect();
            if state.prepared != requested {
                state.violation = Some(PreparationViolation::PrematurePublish);
            }
            state.published.insert(port);
        }))
    }));
    service
}

impl Model for Preparation {
    type State = PreparationState;
    type Choice = PreparationChoice;
    type Violation = PreparationViolation;
    fn start(&self) -> PreparationState {
        let input = Arc::new(Mutex::new(PreparationInput::default()));
        let seen = Arc::new(Mutex::new(PreparationSeen::default()));
        let world_input = input.clone();
        let world_seen = seen.clone();
        let run = LabRun::new(Seed::from_u64(0), move |cx| async move {
            let (_attacher, attachments) = fictionet::attachments();
            let net = Net::new(Pools::NONE).ipv4_only();
            let handle = net.handle();
            net.start(&cx, attachments)?;
            let factory_seen = world_seen.clone();
            let factory = tcp::Factory::new(move |opening| ObservedTcp {
                inner: TcpLayer::new(
                    opening.cx.child_scopes(),
                    opening.addr,
                    opening.options,
                    &opening.cx,
                    opening.cx.now(),
                ),
                seen: factory_seen.clone(),
            });
            loop {
                let ports = poll_fn(|task| {
                    let mut input = world_input.lock().unwrap();
                    input.wake = Some(task.waker().clone());
                    match input.command.take() {
                        Some(command) => Poll::Ready(command),
                        None => {
                            // The external environment remains ready for its
                            // next choice. Each choice polls only one turn.
                            task.waker().wake_by_ref();
                            Poll::Pending
                        }
                    }
                })
                .await;
                {
                    let mut state = world_seen.lock().unwrap();
                    state.before = state.published.clone();
                    state.prepared.clear();
                    state.declarations = ports.clone();
                }
                let mut host = Host::new("literal")
                    .ipv4_only()
                    .at(Ipv4Addr::new(192, 0, 2, 10))
                    .tcp_factory(factory.clone());
                for port in &ports {
                    host = host.port_server(*port, declaration(*port, &world_seen));
                }
                let result = handle.add_host(host);
                let installed = PORTS
                    .into_iter()
                    .filter(|port| handle.tcp_served(Ipv4Addr::new(192, 0, 2, 10).into(), *port))
                    .collect::<BTreeSet<_>>();
                {
                    let mut state = world_seen.lock().unwrap();
                    state.installed = installed;
                    state.rejected = result.is_err();
                    let distinct: BTreeSet<_> = ports.iter().copied().collect();
                    let duplicate =
                        distinct.len() != ports.len() || !distinct.is_disjoint(&state.before);
                    if state.rejected != duplicate {
                        state.violation = Some(PreparationViolation::Rejection);
                    }
                    let expected: BTreeSet<_> = if duplicate {
                        state.before.clone()
                    } else {
                        state.before.union(&distinct).copied().collect()
                    };
                    if state.installed != expected
                        || state.published != expected
                        || state.held.iter().copied().collect::<BTreeSet<_>>() != expected
                    {
                        state.violation = Some(if duplicate {
                            PreparationViolation::Rollback
                        } else {
                            PreparationViolation::Ownership
                        });
                    }
                }
                let mut input = world_input.lock().unwrap();
                input.completed += 1;
                input.now = Some(cx.now());
            }
        });
        PreparationState {
            run,
            input,
            seen,
            commands: 0,
        }
    }
    fn choices(&self, state: &PreparationState, out: &mut Vec<PreparationChoice>) {
        if state.commands >= self.installations {
            return;
        }
        for a in PORTS {
            out.push(PreparationChoice::Declare(vec![a]));
            for b in PORTS {
                out.push(PreparationChoice::Declare(vec![a, b]));
                for c in PORTS {
                    out.push(PreparationChoice::Declare(vec![a, b, c]));
                }
            }
        }
        if state.seen.lock().unwrap().rejected {
            out.push(PreparationChoice::Retry);
        }
    }
    fn apply(&self, state: &mut PreparationState, choice: PreparationChoice) {
        let ports = match &choice {
            PreparationChoice::Declare(ports) => ports.clone(),
            PreparationChoice::Retry => {
                let seen = state.seen.lock().unwrap();
                seen.declarations
                    .iter()
                    .copied()
                    .filter(|p| !seen.before.contains(p))
                    .collect::<BTreeSet<_>>()
                    .into_iter()
                    .collect()
            }
        };
        let target = {
            let mut input = state.input.lock().unwrap();
            input.command = Some(ports);
            if let Some(wake) = &input.wake {
                wake.wake_by_ref();
            }
            input.completed + 1
        };
        state.run.turn();
        if state.input.lock().unwrap().completed != target {
            state.seen.lock().unwrap().violation = Some(PreparationViolation::Progress);
        }
        if matches!(choice, PreparationChoice::Retry) && state.seen.lock().unwrap().rejected {
            state.seen.lock().unwrap().violation = Some(PreparationViolation::Retry);
        }
        state.commands += 1;
    }
    fn check(&self, state: &PreparationState) -> Result<(), PreparationViolation> {
        state.seen.lock().unwrap().violation.map_or(Ok(()), Err)
    }
    fn settled(&self, _: &PreparationState) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn listener_order_merges_with_the_same_allocation_successors() {
        let mut first = Allocation.start();
        let mut second = Allocation.start();
        for state in [&mut first, &mut second] {
            Allocation.apply(state, Choice::Start(false));
        }
        Allocation.apply(&mut first, Choice::Listen(0));
        Allocation.apply(&mut first, Choice::Listen(1));
        Allocation.apply(&mut second, Choice::Listen(1));
        Allocation.apply(&mut second, Choice::Listen(0));
        assert_eq!(first.key(), second.key());
        for state in [&mut first, &mut second] {
            Allocation.apply(state, Choice::Connect(0));
            assert_eq!(Allocation.check(state), Ok(()));
        }
        assert_eq!(first.key(), second.key());
        let clients = first.driver.as_ref().unwrap().layer().bindings().clients;
        assert!(clients.iter().any(|(_, remote)| remote.port() == 0));
    }

    #[test]
    fn allocation_preserves_literal_ports_and_ownership() {
        let report = explore(
            &Allocation,
            Bounds {
                states: 1_000_000,
                depth: 8,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert!(report.transitions > report.states - 1, "{report}");
    }
    #[test]
    fn the_full_ephemeral_ring_refuses_until_a_reservation_is_released() {
        let report = explore(
            &Exhaustion,
            Bounds {
                states: 100,
                depth: 8,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }
    #[test]
    fn host_preparation_owns_listeners_until_commit_or_rollback() {
        // Three installations already declare, reject and retry, and each
        // further one multiplies the states by the eighty-four declarations;
        // `cargo xtask explore tcp-port-zero` runs [`INSTALLATIONS`].
        let report = explore(
            &Preparation { installations: 3 },
            Bounds {
                states: 1_000_000,
                depth: 100_000,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert!(report.transitions > report.states - 1, "{report}");
    }

    /// Installations add up on the one machine, and a later declaration
    /// of a port an earlier one installed rejects without touching them.
    #[test]
    fn successive_installations_add_up_and_reject_what_is_taken() {
        let preparation = Preparation {
            installations: INSTALLATIONS,
        };
        let mut state = preparation.start();
        for ports in [vec![0], vec![1, 49152], vec![65535]] {
            preparation.apply(&mut state, PreparationChoice::Declare(ports));
            assert_eq!(preparation.check(&state), Ok(()));
        }
        let all: BTreeSet<u16> = PORTS.into_iter().collect();
        assert_eq!(state.seen.lock().unwrap().installed, all);
        preparation.apply(&mut state, PreparationChoice::Declare(vec![1]));
        assert_eq!(preparation.check(&state), Ok(()));
        let seen = state.seen.lock().unwrap();
        assert!(seen.rejected);
        assert_eq!(seen.installed, all);
    }
}

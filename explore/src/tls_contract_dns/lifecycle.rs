//! Cancellation and shutdown through the production resolver's public steps.
//!
//! The resolver's driver is held until two callers have queued queries. A
//! caller leaves either before the driver works or after its answer arrives.
//! The other caller must finish, including when shutdown wakes it with no
//! answer. The sandbox's actual budget must return to its opening count.

use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::{Arc, Mutex};
use std::task::{Poll, Waker};
use std::time::SystemTime;

use fictionet::stdlib::network::Transport;
use fictionet::stdlib::protocols::dns::op::{Message, MessageType, OpCode, Query};
use fictionet::stdlib::protocols::dns::rr::{Name, RecordType};
use fictionet::stdlib::services::dns::{Client, WallClock, resolver::Config};
use fictionet::stdlib::world::net::dns::{Answering, Recursive, ResolverHandle};
use fictionet::stdlib::world::net::{AttachmentChange, Endpoints, Lan, Net, Pools, Program};
use fictionet::world::{Env, ProcId, Step};
use fictionet::{AsyncState, Budget, Cx, RunProc, Seed};

use crate::{Model, StateKey};

type Driver = <Recursive as Program>::Work;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Case {
    pub cancel_first: bool,
    pub cancel_before: bool,
    pub shutdown: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Seen {
    paid: bool,
    released: bool,
    finished: bool,
    answer: Option<u16>,
}

#[derive(Default)]
struct Gate {
    caller: Option<ProcId>,
    driver: Option<ProcId>,
    machine: Option<Endpoints>,
    attached: bool,
    waiter: Option<Waker>,
    enabled: bool,
    stop: bool,
}

struct Held {
    resolver: Arc<Recursive>,
    gate: Arc<Mutex<Gate>>,
}

impl Program for Held {
    type Work = Gated;

    fn run(&self, cx: Cx, machine: Endpoints) -> Gated {
        self.gate.lock().unwrap().machine = Some(machine.clone());
        Gated {
            work: Some(self.resolver.run(cx, machine)),
            gate: self.gate.clone(),
        }
    }
}

struct Gated {
    work: Option<Driver>,
    gate: Arc<Mutex<Gate>>,
}

impl fictionet_buf::Audit for Gated {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        self.work.audit(held);
        held.unseen::<Gate>();
    }
}

impl Step<AsyncState, RunProc> for Gated {
    type Output = fictionet::Result;

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<Self::Output> {
        let mut gate = self.gate.lock().unwrap();
        if gate.driver.replace(env.id()).is_none()
            && let Some(caller) = gate.caller
        {
            env.ring(caller);
        }
        let (enabled, stop) = (gate.enabled, gate.stop);
        drop(gate);
        if stop {
            self.work.take().unwrap().cancel(env);
            return Poll::Ready(Ok(()));
        }
        if enabled {
            self.work.as_mut().unwrap().step(env)
        } else {
            Poll::Pending
        }
    }

    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        if let Some(work) = self.work {
            work.cancel(env);
        }
    }
}

struct Callers {
    case: Case,
    keep_cancelled: bool,
    handle: ResolverHandle,
    gate: Arc<Mutex<Gate>>,
    seen: Arc<Mutex<Seen>>,
    queries: [Option<Answering>; 2],
    budget: Option<(Budget, usize)>,
}

impl Step<AsyncState, RunProc> for Callers {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, AsyncState, RunProc>) -> Poll<()> {
        let cancelled = usize::from(!self.case.cancel_first);
        if self.budget.is_none() {
            let mut gate = self.gate.lock().unwrap();
            gate.caller = Some(env.id());
            gate.waiter = Some(env.task_waker());
            if !gate.attached {
                return Poll::Pending;
            }
            let Some(driver) = gate.driver else {
                return Poll::Pending;
            };
            let machine = gate.machine.as_ref().unwrap();
            let peer = IpAddr::V4(Ipv4Addr::new(10, 1, 0, 2));
            let budget = machine
                .budget_of(peer)
                .expect("the caller is an attached sandbox");
            let opening = budget.used();
            for i in 0..2 {
                let client = Client {
                    peer: SocketAddr::new(peer, 5300 + i as u16),
                    local: SocketAddr::new(machine.addr, 53),
                    transport: Transport::Tcp,
                    connection: None,
                    sandbox: machine.sandbox_of(peer),
                };
                let mut query = Message::new(i as u16, MessageType::Query, OpCode::Query);
                query.add_query(Query::query(
                    Name::from_ascii("example.").unwrap(),
                    RecordType::A,
                ));
                let mut answering = self.handle.query(client, query.to_vec().unwrap());
                assert!(answering.step(env).is_pending());
                self.queries[i] = Some(answering);
            }
            self.seen.lock().unwrap().paid = budget.used() > opening;
            self.budget = Some((budget, opening));
            if self.case.cancel_before && !self.keep_cancelled {
                self.queries[cancelled].take().unwrap().cancel(env);
            }
            gate.enabled = true;
            gate.stop = self.case.shutdown;
            env.ring(driver);
            return Poll::Pending;
        }
        if !self.keep_cancelled
            && let Some(query) = self.queries[cancelled].take()
        {
            query.cancel(env);
        }
        let survivor = 1 - cancelled;
        let answer = std::task::ready!(self.queries[survivor].as_mut().unwrap().step(env));
        self.queries[survivor] = None;
        let (budget, opening) = self.budget.as_ref().unwrap();
        let mut seen = self.seen.lock().unwrap();
        seen.answer = answer.map(|bytes| Message::from_vec(&bytes).unwrap().metadata.id);
        seen.released = budget.used() == *opening;
        seen.finished = true;
        Poll::Ready(())
    }

    fn cancel(self, env: &mut Env<'_, AsyncState, RunProc>) {
        for query in self.queries.into_iter().flatten() {
            query.cancel(env);
        }
    }
}

fn episode(case: Case, keep_cancelled: bool) -> Seen {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let result = seen.clone();
    fictionet::block_on(fictionet::lab(Seed::from_u64(91), move |cx| async move {
        let resolver = Arc::new(Recursive::new(
            Config::default(),
            WallClock {
                start: SystemTime::UNIX_EPOCH,
            },
        ));
        let handle = resolver.handle();
        let gate = Arc::new(Mutex::new(Gate::default()));
        let program_gate = gate.clone();
        let attached_gate = gate.clone();
        let lan = Lan::new("clients", "10.1.0.0/24".parse().unwrap());
        let (attacher, attachments) = fictionet::attachments();
        Net::new(Pools::NONE)
            .ipv4_only()
            .lan(&lan)
            .member("client", &lan, "10.1.0.2".parse().unwrap())
            .on_attachment(move |event| {
                if event.sandbox.name.as_ref() == "client"
                    && matches!(event.change, AttachmentChange::Attached)
                {
                    let waiter = {
                        let mut gate = attached_gate.lock().unwrap();
                        gate.attached = true;
                        gate.waiter.take()
                    };
                    if let Some(waiter) = waiter {
                        waiter.wake();
                    }
                }
            })
            .gateway(|host, _| host)
            .host("resolver", move |host| {
                host.at(Ipv4Addr::new(198, 51, 100, 1)).program(Held {
                    resolver: resolver.clone(),
                    gate: program_gate.clone(),
                })
            })
            .start(&cx, attachments)?;
        let _client = attacher.attach("client")?;
        cx.run(Callers {
            case,
            keep_cancelled,
            handle,
            gate,
            seen,
            queries: [None, None],
            budget: None,
        })
        .await;
        cx.cancel();
        Ok(())
    }))
    .expect("the DNS lifecycle episode completes without a runtime error");
    result.lock().unwrap().clone()
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct State {
    case: Option<Case>,
    seen: Seen,
}

impl StateKey for State {
    type Key = Self;
    type Clock = u8;
    fn key(&self) -> Self {
        self.clone()
    }
    fn clock(&self) -> u8 {
        0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    Progress,
    Payment,
    Release,
    Identity,
}

/// The control is a caller that keeps a cancelled query instead of releasing it.
#[derive(Clone, Copy)]
pub enum Lifecycle {
    Holds,
    KeepCancelled,
}

impl Model for Lifecycle {
    type State = State;
    type Choice = Case;
    type Violation = Violation;
    fn start(&self) -> State {
        State::default()
    }
    fn choices(&self, state: &State, out: &mut Vec<Case>) {
        if state.case.is_some() {
            return;
        }
        for cancel_first in [false, true] {
            for cancel_before in [false, true] {
                for shutdown in [false, true] {
                    out.push(Case {
                        cancel_first,
                        cancel_before,
                        shutdown,
                    });
                }
            }
        }
    }
    fn apply(&self, state: &mut State, case: Case) {
        state.seen = episode(case, matches!(self, Self::KeepCancelled));
        state.case = Some(case);
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        let Some(case) = state.case else {
            return Ok(());
        };
        if !state.seen.finished {
            return Err(Violation::Progress);
        }
        if !state.seen.paid {
            return Err(Violation::Payment);
        }
        if !state.seen.released {
            return Err(Violation::Release);
        }
        let expected = (!case.shutdown).then_some(u16::from(case.cancel_first));
        if state.seen.answer != expected {
            return Err(Violation::Identity);
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        state.case.is_some()
    }
}

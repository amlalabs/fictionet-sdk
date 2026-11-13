//! Finite TCP connection episodes through the public socket and packet APIs.
//!
//! Every episode opens once, explores the progressing handshake and teardown
//! choices, and reuses the closed socket once. Empty segments and immediate
//! dispatch keep this domain finite without a search depth cutoff. Keys retain
//! the entire typed input history: equal keys replay identical private socket,
//! context, buffer and timer state. This conservative identity never merges
//! different histories merely because their visible endpoints agree.

use fictionet::stdlib::network::ip::{checksum, transport_checksum};
use fictionet_buf::{Budget, Chunk, Pool};
use smoltcp::iface::{Config, Context};
use smoltcp::socket::tcp::{DispatchMode, Socket, State};
use smoltcp::time::Instant;
use smoltcp::wire::{IpAddress, IpEndpoint, IpListenEndpoint, IpRepr, TcpPacket, TcpRepr};
use std::hash::{Hash, Hasher};
use std::net::{IpAddr, Ipv4Addr};

use crate::{Model, StateKey};

const PORTS: [u16; 3] = [0, 1, u16::MAX];

/// Whether a reset restores a listener whose port is zero.
pub struct SocketLifecycle {
    pub nonzero_reset: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Origin {
    Active,
    Specific,
    Wildcard,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Choice {
    Open {
        origin: Origin,
        local: u16,
        remote: u16,
        address: u8,
        peer: u8,
    },
    Syn {
        ack: bool,
    },
    Ack,
    Fin {
        ack: bool,
    },
    Reset,
    Close,
    Abort,
    Expire,
    Reuse,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Violation {
    Phase,
    ConnectionIdentity,
    Admission,
    PassiveResetRestores,
    ActiveResetCloses,
    Reuse,
}

pub struct Connection {
    socket: Socket,
    cx: Context,
    history: Vec<Choice>,
    origin: Origin,
    local: IpEndpoint,
    remote: IpEndpoint,
    peer_seq: u32,
    own_ack: u32,
    now: Instant,
    expected: State,
    reused: bool,
    syn_pending: bool,
    violation: Option<Violation>,
}

/// Replay identity plus observations that independently detect replay drift.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Key {
    history: Vec<Choice>,
    phase: State,
    local: Option<IpEndpoint>,
    remote: Option<IpEndpoint>,
    send: usize,
    recv: usize,
    held: usize,
    due: Due,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
enum Due {
    Now,
    After(i64),
    Ingress,
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.history.hash(state);
        std::mem::discriminant(&self.phase).hash(state);
        self.local.hash(state);
        self.remote.hash(state);
        self.send.hash(state);
        self.recv.hash(state);
        self.held.hash(state);
        self.due.hash(state);
    }
}

fn addr(last: u8) -> IpAddress {
    IpAddress::Ipv4(Ipv4Addr::new(192, 0, 2, last))
}

fn address(endpoint: IpEndpoint) -> IpAddress {
    std::net::SocketAddr::from(endpoint).ip().into()
}

fn port(endpoint: IpEndpoint) -> u16 {
    std::net::SocketAddr::from(endpoint).port()
}

fn context() -> Context {
    Context::new(
        Config {
            ip_addr: addr(1),
            initial_seq: Box::new(|_, _, _| 100),
        },
        1500,
        Instant::from_micros(0),
    )
}

fn packet(
    local: IpEndpoint,
    remote: IpEndpoint,
    flags: u8,
    seq: u32,
    ack: u32,
) -> (IpRepr, [u8; 20]) {
    let IpAddress::Ipv4(source) = address(remote) else {
        unreachable!()
    };
    let IpAddress::Ipv4(destination) = address(local) else {
        unreachable!()
    };
    let mut ip = [0u8; 40];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&40u16.to_be_bytes());
    ip[8] = 64;
    ip[9] = 6;
    ip[12..16].copy_from_slice(&source.octets());
    ip[16..20].copy_from_slice(&destination.octets());
    let sum = checksum(&ip[..20]);
    ip[10..12].copy_from_slice(&sum.to_be_bytes());
    let mut tcp = [0u8; 20];
    tcp[..2].copy_from_slice(&port(remote).to_be_bytes());
    tcp[2..4].copy_from_slice(&port(local).to_be_bytes());
    tcp[4..8].copy_from_slice(&seq.to_be_bytes());
    tcp[8..12].copy_from_slice(&ack.to_be_bytes());
    tcp[12] = 0x50;
    tcp[13] = flags;
    tcp[14..16].copy_from_slice(&64u16.to_be_bytes());
    let sum = transport_checksum(IpAddr::V4(source), IpAddr::V4(destination), 6, &tcp);
    tcp[16..18].copy_from_slice(&sum.to_be_bytes());
    (IpRepr::parse(&ip).unwrap(), tcp)
}

impl Connection {
    fn dispatch(&mut self) {
        self.socket
            .dispatch(&mut self.cx, DispatchMode::All, |_, _| {
                Ok::<_, std::convert::Infallible>(())
            })
            .unwrap();
    }

    fn receive(&mut self, flags: u8, ack: u32) {
        let (ip, bytes) = packet(self.local, self.remote, flags, self.peer_seq, ack);
        let repr = TcpRepr::parse(
            &TcpPacket::new_unchecked(&bytes[..]),
            &address(self.remote),
            &address(self.local),
        )
        .unwrap();
        if !self.socket.accepts(&mut self.cx, &ip, &repr) {
            self.violation = Some(Violation::Admission);
            return;
        }
        self.socket
            .process(&mut self.cx, &ip, &repr, &[], &Chunk::default());
        if flags & 3 != 0 {
            self.peer_seq += 1;
        }
    }
}

impl StateKey for Connection {
    type Key = Key;
    type Clock = Instant;
    fn key(&self) -> Self::Key {
        let mut cx = context();
        cx.set_now(self.now);
        let due = match self.socket.poll_at(&mut cx, DispatchMode::All) {
            smoltcp::socket::PollAt::Now => Due::Now,
            smoltcp::socket::PollAt::Ingress => Due::Ingress,
            smoltcp::socket::PollAt::Time(time) => {
                Due::After(time.total_micros() - self.now.total_micros())
            }
        };
        Key {
            history: self.history.clone(),
            phase: self.socket.state(),
            local: self.socket.local_endpoint(),
            remote: self.socket.remote_endpoint(),
            send: self.socket.send_queue(),
            recv: self.socket.recv_queue(),
            held: self.socket.held(),
            due,
        }
    }
    fn clock(&self) -> Instant {
        self.now
    }
}

impl Model for SocketLifecycle {
    type State = Connection;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> Connection {
        let budget = Budget::unlimited();
        let pool = Pool::new(&budget, 2048, 4);
        let mut socket = Socket::new(64, 64, budget, &pool);
        socket.set_ack_delay(None);
        Connection {
            socket,
            cx: context(),
            history: Vec::new(),
            origin: Origin::Active,
            local: (addr(1), 0).into(),
            remote: (addr(2), 0).into(),
            peer_seq: 200,
            own_ack: 101,
            now: Instant::from_micros(0),
            expected: State::Closed,
            reused: false,
            syn_pending: false,
            violation: None,
        }
    }

    fn choices(&self, s: &Connection, out: &mut Vec<Choice>) {
        if s.reused {
            return;
        }
        if s.history.is_empty() {
            for origin in [Origin::Active, Origin::Specific, Origin::Wildcard] {
                for local in PORTS {
                    for remote in PORTS {
                        for address in [1, 2] {
                            for peer in [1, 2] {
                                out.push(Choice::Open {
                                    origin,
                                    local,
                                    remote,
                                    address,
                                    peer,
                                });
                            }
                        }
                    }
                }
            }
            return;
        }
        match s.expected {
            State::Closed => out.push(Choice::Reuse),
            State::Listen if s.history.len() > 1 => out.push(Choice::Reuse),
            State::Listen => out.extend([Choice::Syn { ack: false }, Choice::Close, Choice::Abort]),
            State::SynSent => out.extend([
                Choice::Syn { ack: false },
                Choice::Syn { ack: true },
                Choice::Reset,
                Choice::Close,
                Choice::Abort,
            ]),
            State::SynReceived | State::Established => {
                if s.expected == State::SynReceived {
                    out.push(Choice::Ack);
                }
                out.extend([
                    Choice::Fin { ack: true },
                    Choice::Close,
                    Choice::Reset,
                    Choice::Abort,
                ]);
            }
            State::FinWait1 if s.syn_pending => {
                out.extend([Choice::Ack, Choice::Reset, Choice::Abort])
            }
            State::FinWait1 => out.extend([
                Choice::Ack,
                Choice::Fin { ack: false },
                Choice::Fin { ack: true },
                Choice::Reset,
                Choice::Abort,
            ]),
            State::FinWait2 => {
                out.extend([Choice::Fin { ack: true }, Choice::Reset, Choice::Abort])
            }
            State::Closing | State::LastAck => {
                out.extend([Choice::Ack, Choice::Reset, Choice::Abort])
            }
            State::CloseWait => out.extend([Choice::Close, Choice::Reset, Choice::Abort]),
            State::TimeWait => {
                out.extend([Choice::Expire, Choice::Reset, Choice::Abort, Choice::Reuse])
            }
        }
    }

    fn apply(&self, s: &mut Connection, choice: Choice) {
        let phase = s.expected;
        s.history.push(choice);
        match choice {
            Choice::Open {
                origin,
                local,
                remote,
                address,
                peer,
            } => {
                s.origin = origin;
                s.local = (addr(address), local).into();
                s.remote = (addr(peer), remote).into();
                if origin == Origin::Active {
                    s.socket.connect(&mut s.cx, s.remote, s.local).unwrap();
                    s.expected = State::SynSent;
                } else {
                    let listener = if origin == Origin::Specific {
                        IpListenEndpoint::from(s.local)
                    } else {
                        IpListenEndpoint::from(local)
                    };
                    s.socket.listen(listener).unwrap();
                    s.expected = State::Listen;
                }
                s.dispatch();
            }
            Choice::Syn { ack } => {
                s.receive(2 | if ack { 16 } else { 0 }, s.own_ack);
                s.expected = if ack {
                    State::Established
                } else {
                    State::SynReceived
                };
                s.dispatch();
            }
            Choice::Ack => {
                s.receive(16, s.own_ack - u32::from(s.syn_pending));
                s.expected = match phase {
                    State::SynReceived => State::Established,
                    State::FinWait1 if s.syn_pending => State::FinWait1,
                    State::FinWait1 => State::FinWait2,
                    State::Closing => State::TimeWait,
                    State::LastAck => State::Closed,
                    _ => unreachable!(),
                };
                s.syn_pending = false;
                s.dispatch();
            }
            Choice::Fin { ack } => {
                s.receive(17, s.own_ack - u32::from(!ack));
                s.expected = match phase {
                    State::SynReceived | State::Established => State::CloseWait,
                    State::FinWait1 if !ack => State::Closing,
                    _ => State::TimeWait,
                };
                s.dispatch();
            }
            Choice::Reset => {
                s.receive(if phase == State::SynSent { 20 } else { 4 }, s.own_ack);
                let passive = phase == State::SynReceived && s.origin != Origin::Active;
                if self.nonzero_reset && passive && port(s.local) == 0 {
                    s.socket.close();
                }
                s.expected = if passive {
                    State::Listen
                } else {
                    State::Closed
                };
                if passive && s.socket.state() != State::Listen {
                    s.violation = Some(Violation::PassiveResetRestores);
                }
                if s.origin == Origin::Active && s.socket.state() != State::Closed {
                    s.violation = Some(Violation::ActiveResetCloses);
                }
            }
            Choice::Close => {
                s.syn_pending = phase == State::SynReceived;
                s.socket.close();
                s.expected = match phase {
                    State::Listen | State::SynSent => State::Closed,
                    State::CloseWait => State::LastAck,
                    _ => State::FinWait1,
                };
                if matches!(s.expected, State::LastAck | State::FinWait1) {
                    s.own_ack += 1;
                }
                s.dispatch();
            }
            Choice::Abort => {
                s.socket.abort();
                s.expected = State::Closed;
                s.dispatch();
            }
            Choice::Expire => {
                let smoltcp::socket::PollAt::Time(deadline) =
                    s.socket.poll_at(&mut s.cx, DispatchMode::All)
                else {
                    s.violation = Some(Violation::Phase);
                    return;
                };
                s.now = deadline;
                s.cx.set_now(s.now);
                s.dispatch();
                s.expected = State::Closed;
            }
            Choice::Reuse => {
                s.socket.close();
                s.socket.listen(s.remote).unwrap();
                s.local = s.remote;
                s.origin = Origin::Specific;
                s.expected = State::Listen;
                s.reused = true;
                if s.socket.local_endpoint().is_some() || s.socket.remote_endpoint().is_some() {
                    s.violation = Some(Violation::Reuse);
                }
            }
        }
    }

    fn check(&self, s: &Connection) -> Result<(), Violation> {
        if let Some(v) = &s.violation {
            return Err(*v);
        }
        if s.socket.state() != s.expected {
            return Err(Violation::Phase);
        }
        if matches!(s.expected, State::Listen | State::Closed)
            && (s.socket.local_endpoint().is_some() || s.socket.remote_endpoint().is_some())
        {
            return Err(Violation::ConnectionIdentity);
        }
        if !matches!(s.expected, State::Closed | State::Listen)
            && (s.socket.local_endpoint() != Some(s.local)
                || s.socket.remote_endpoint() != Some(s.remote))
        {
            return Err(Violation::ConnectionIdentity);
        }
        let mut cx = context();
        for local_port in PORTS {
            for remote_port in PORTS {
                for host in [1, 2] {
                    for peer in [1, 2] {
                        let local = (addr(host), local_port).into();
                        let remote = (addr(peer), remote_port).into();
                        for control in [0, 1, 2, 4] {
                            for ack in [false, true] {
                                let (ip, bytes) = packet(
                                    local,
                                    remote,
                                    control | if ack { 16 } else { 0 },
                                    200,
                                    101,
                                );
                                let repr = TcpRepr::parse(
                                    &TcpPacket::new_unchecked(&bytes[..]),
                                    &address(remote),
                                    &address(local),
                                )
                                .unwrap();
                                let expected = match s.expected {
                                    State::Closed => false,
                                    State::Listen => {
                                        !ack && control != 4
                                            && port(local) == port(s.local)
                                            && (s.origin == Origin::Wildcard
                                                || address(local) == address(s.local))
                                    }
                                    _ => local == s.local && remote == s.remote,
                                };
                                if s.socket.accepts(&mut cx, &ip, &repr) != expected {
                                    return Err(Violation::Admission);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn settled(&self, s: &Connection) -> bool {
        s.reused
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn connections_preserve_identity_and_restore_passive_listeners() {
        let report = explore(
            &SocketLifecycle {
                nonzero_reset: false,
            },
            Bounds {
                states: 100_000,
                depth: 100,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn a_nonzero_reset_guard_loses_a_zero_port_listener() {
        let report = explore(
            &SocketLifecycle {
                nonzero_reset: true,
            },
            Bounds {
                states: 100_000,
                depth: 100,
            },
        );
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: Violation::PassiveResetRestores,
                    ..
                }
            ),
            "{report}"
        );
    }
}

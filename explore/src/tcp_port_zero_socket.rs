//! Finite TCP connection episodes through the public socket and packet APIs.
//!
//! A socket that is not open may listen or connect again on any endpoint,
//! any number of times, and a listener a reset restored may take another
//! passive handshake, as the closed TLA+ model allowed. Each connection
//! starts from fixed initial sequence numbers, and time moves a moment on
//! every move. Keys read the actual socket state with its instants relative
//! to now, so the graph closes without a depth cutoff: different paths
//! that reach the same state share their successors.

use fictionet::stdlib::network::ip::{checksum, transport_checksum};
use fictionet_buf::{Budget, Chunk, Pool};
use smoltcp::iface::{Config, Context};
use smoltcp::socket::tcp::{DispatchMode, Socket, SocketState, State};
use smoltcp::time::Instant;
use smoltcp::wire::{IpAddress, IpEndpoint, IpListenEndpoint, IpRepr, TcpPacket, TcpRepr};
use std::hash::{Hash, Hasher};
use std::net::{IpAddr, Ipv4Addr};

use crate::{Model, StateKey};

const PORTS: [u16; 3] = [0, 1, u16::MAX];
/// The socket's initial sequence number, the same for every connection.
const OWN_ISN: u32 = 100;
/// The peer's initial sequence number, the same for every connection.
const PEER_ISN: u32 = 200;
/// How long passes between two moves of the environment.
const STEP: smoltcp::time::Duration = smoltcp::time::Duration::from_millis(1);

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
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Violation {
    Phase,
    ListenerProvenance,
    ConnectionIdentity,
    Admission,
    PassiveResetRestores,
    ActiveResetCloses,
}

pub struct Connection {
    socket: Socket,
    cx: Context,
    origin: Origin,
    local: IpEndpoint,
    remote: IpEndpoint,
    peer_seq: u32,
    own_ack: u32,
    now: Instant,
    expected: State,
    syn_pending: bool,
    violation: Option<Violation>,
}

/// Socket state with its instants relative to now, the requested bindings,
/// and the peer state that determines future inputs. No path of choices or
/// absolute time is retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Key {
    socket: SocketState,
    origin: Origin,
    local: IpEndpoint,
    remote: IpEndpoint,
    peer_seq: u32,
    own_ack: u32,
    expected: State,
    syn_pending: bool,
    violation: Option<Violation>,
}

impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.socket.hash(state);
        self.origin.hash(state);
        self.local.hash(state);
        self.remote.hash(state);
        self.peer_seq.hash(state);
        self.own_ack.hash(state);
        std::mem::discriminant(&self.expected).hash(state);
        self.syn_pending.hash(state);
        self.violation.hash(state);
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
            initial_seq: Box::new(|_, _, _| OWN_ISN),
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
        Key {
            socket: self.socket.explore_state(self.now),
            origin: self.origin,
            local: self.local,
            remote: self.remote,
            peer_seq: self.peer_seq,
            own_ack: self.own_ack,
            expected: self.expected,
            syn_pending: self.syn_pending,
            violation: self.violation,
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
        let mut socket = Socket::new(64, 64, budget, &pool).unwrap();
        if self.nonzero_reset {
            socket.require_nonzero_listener_reset();
        }
        socket.set_ack_delay(None);
        Connection {
            socket,
            cx: context(),
            origin: Origin::Active,
            local: (addr(1), 0).into(),
            remote: (addr(2), 0).into(),
            peer_seq: PEER_ISN,
            own_ack: OWN_ISN + 1,
            now: Instant::from_micros(0),
            expected: State::Closed,
            syn_pending: false,
            violation: None,
        }
    }

    fn choices(&self, s: &Connection, out: &mut Vec<Choice>) {
        // A socket that is not open may listen or connect again, any
        // number of times, as the closed model's Listen and Connect may.
        if matches!(s.expected, State::Closed | State::TimeWait) {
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
        }
        match s.expected {
            State::Closed => {}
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
            State::TimeWait => out.extend([Choice::Expire, Choice::Reset, Choice::Abort]),
        }
    }

    fn apply(&self, s: &mut Connection, choice: Choice) {
        let phase = s.expected;
        // Each move of the environment comes a moment after the last, so
        // time moves on every step and the socket sees it move.
        if choice != Choice::Expire {
            s.now = s.now + STEP;
            s.cx.set_now(s.now);
        }
        match choice {
            Choice::Open {
                origin,
                local,
                remote,
                address,
                peer,
            } => {
                // A new connection: the peer's and the socket's sequence
                // numbers start again from their initial ones.
                s.peer_seq = PEER_ISN;
                s.own_ack = OWN_ISN + 1;
                s.syn_pending = false;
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
        }
        if matches!(s.expected, State::Closed | State::Listen) {
            // No connection: the next one starts the peer's and the
            // socket's sequence numbers again, so what the last one
            // counted to is no part of the state.
            s.peer_seq = PEER_ISN;
            s.own_ack = OWN_ISN + 1;
            s.syn_pending = false;
        }
    }

    fn check(&self, s: &Connection) -> Result<(), Violation> {
        if let Some(v) = &s.violation {
            return Err(*v);
        }
        if s.socket.state() != s.expected {
            return Err(Violation::Phase);
        }
        if s.origin == Origin::Active && s.socket.listener_endpoint().is_some() {
            return Err(Violation::ListenerProvenance);
        }
        if s.expected == State::Listen {
            let listener = match s.origin {
                Origin::Active => return Err(Violation::ListenerProvenance),
                Origin::Specific => IpListenEndpoint::from(s.local),
                Origin::Wildcard => IpListenEndpoint::from(port(s.local)),
            };
            if s.socket.listener_endpoint() != Some(listener) {
                return Err(Violation::ListenerProvenance);
            }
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

    /// The socket may stop anywhere: like the closed model, this makes no
    /// liveness claim, and a socket that is not open may always open again.
    fn settled(&self, _: &Connection) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    fn open(origin: Origin) -> Choice {
        Choice::Open {
            origin,
            local: 0,
            remote: 1,
            address: 1,
            peer: 2,
        }
    }

    /// A listener a reset restored is the listener it was before the SYN:
    /// the two keys are equal, and every move from either leads to equal
    /// keys again, so the passive handshake can repeat for ever.
    #[test]
    fn a_restored_listener_merges_with_the_fresh_one() {
        let model = SocketLifecycle {
            nonzero_reset: false,
        };
        let fresh = [open(Origin::Wildcard)];
        let restored = [
            open(Origin::Wildcard),
            Choice::Syn { ack: false },
            Choice::Reset,
            Choice::Syn { ack: false },
            Choice::Reset,
        ];
        let reach = |moves: &[Choice]| {
            let mut s = model.start();
            for &choice in moves {
                model.apply(&mut s, choice);
                assert_eq!(model.check(&s), Ok(()), "{choice:?}");
            }
            s
        };
        assert_eq!(reach(&fresh).key(), reach(&restored).key());
        assert_eq!(reach(&restored).socket.state(), State::Listen);
        let mut choices = Vec::new();
        model.choices(&reach(&fresh), &mut choices);
        assert!(choices.contains(&Choice::Syn { ack: false }));
        for choice in choices {
            let mut a = reach(&fresh);
            let mut b = reach(&restored);
            model.apply(&mut a, choice);
            model.apply(&mut b, choice);
            assert_eq!(a.key(), b.key(), "{choice:?}");
            assert_eq!(model.check(&a), model.check(&b));
        }
    }

    /// After a connection ends, the socket listens and connects again: a
    /// second open from a closed or TIME-WAIT socket is a choice.
    #[test]
    fn a_closed_socket_opens_again() {
        let model = SocketLifecycle {
            nonzero_reset: false,
        };
        let mut s = model.start();
        for choice in [
            open(Origin::Active),
            Choice::Syn { ack: true },
            Choice::Close,
            Choice::Ack,
            Choice::Fin { ack: true },
        ] {
            model.apply(&mut s, choice);
            assert_eq!(model.check(&s), Ok(()), "{choice:?}");
        }
        assert_eq!(s.socket.state(), State::TimeWait);
        let mut choices = Vec::new();
        model.choices(&s, &mut choices);
        assert!(choices.contains(&open(Origin::Specific)));
        model.apply(&mut s, open(Origin::Specific));
        assert_eq!(model.check(&s), Ok(()));
        assert_eq!(s.socket.state(), State::Listen);
    }

    #[test]
    fn equal_endpoints_with_different_receive_sequences_do_not_merge() {
        let model = SocketLifecycle {
            nonzero_reset: false,
        };
        let mut first = model.start();
        let mut second = model.start();
        model.apply(&mut first, open(Origin::Active));
        model.apply(&mut second, open(Origin::Active));
        second.peer_seq += 1;
        model.apply(&mut first, Choice::Syn { ack: true });
        model.apply(&mut second, Choice::Syn { ack: true });
        second.peer_seq = first.peer_seq;
        assert_eq!(first.socket.state(), second.socket.state());
        assert_eq!(
            first.socket.local_endpoint(),
            second.socket.local_endpoint()
        );
        assert_eq!(
            first.socket.remote_endpoint(),
            second.socket.remote_endpoint()
        );
        assert_ne!(first.key(), second.key());
        model.apply(&mut first, Choice::Reset);
        model.apply(&mut second, Choice::Reset);
        assert_eq!(first.socket.state(), State::Closed);
        assert_eq!(second.socket.state(), State::Established);
    }

    #[test]
    fn connections_preserve_identity_and_restore_passive_listeners() {
        let report = explore(
            &SocketLifecycle {
                nonzero_reset: false,
            },
            Bounds {
                states: 1_000_000,
                depth: 100_000,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        assert!(report.transitions > report.states - 1, "{report}");
    }

    #[test]
    fn a_nonzero_reset_guard_loses_a_zero_port_listener() {
        let report = explore(
            &SocketLifecycle {
                nonzero_reset: true,
            },
            Bounds {
                states: 1_000_000,
                depth: 100_000,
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

//! [`Network`]: how a stdlib step finds the stdlib's part of a world's
//! state, and the port table kept there.

use std::net::IpAddr;
use std::task::Poll;

use fictionet::world::{Closed, Env, LinkEnd, ProcId, Step};
use fictionet_buf::{Fork, Table};

/// The stdlib's part of a world's state: what its network procs share.
/// A world keeps one in its state and says where with [`Network`].
#[derive(Default, Fork)]
pub struct NetState {
    /// Each port taken, and the proc that holds it.
    ports: Table<Port, ProcId>,
}

impl NetState {
    /// The proc that holds `port`, if one does.
    pub fn holder(&self, port: &Port) -> Option<ProcId> {
        self.ports.get(port).copied()
    }
}

/// A world state that holds the stdlib's network state.
///
/// A stdlib step that reads or changes what the network shares bounds
/// its world's state by this trait, and by nothing else, and the world's
/// proc type by `From` of the procs it spawns, as [`Bind`] does. So it
/// runs in any world whose state has a [`NetState`]: the async world of
/// [`run`](crate::run) and [`lab`](crate::lab), whose state implements
/// it with a field, and a world that forks alike.
pub trait Network {
    /// The stdlib's network state.
    fn network(&mut self) -> &mut NetState;
}

/// A transport protocol with ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Protocol {
    /// TCP.
    Tcp,
    /// UDP.
    Udp,
}

/// A port of one protocol on one address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Port {
    /// The address.
    pub addr: IpAddr,
    /// The protocol.
    pub protocol: Protocol,
    /// The port number.
    pub number: u16,
}

/// The port [`Bind`] asked for is held already.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct InUse(pub Port);

impl std::fmt::Display for InUse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Port {
            addr,
            protocol,
            number,
        } = self.0;
        write!(f, "{protocol:?} port {number} on {addr} is already bound")
    }
}

impl std::error::Error for InUse {}

/// A step that takes a port in the port table, done at once: the port
/// goes to a new [`Lease`], under the proc that binds, and the binder gets
/// the end of a link to the lease. The port stays taken until that end
/// closes or the lease is cancelled, as when the binder retires.
#[derive(Clone, Copy, Debug, Fork)]
pub struct Bind {
    port: Port,
}

impl Bind {
    /// A bind of `port`.
    pub fn new(port: Port) -> Bind {
        Bind { port }
    }
}

impl<S: Network, P: From<Lease>> Step<S, P> for Bind {
    type Output = Result<LinkEnd, InUse>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<LinkEnd, InUse>> {
        if env.state().network().holder(&self.port).is_some() {
            return Poll::Ready(Err(InUse(self.port)));
        }
        let (mine, held) = env.link(None);
        let lease = env.spawn(Lease {
            port: self.port,
            end: held,
        });
        env.give(held, lease);
        env.state().network().ports.insert(self.port, lease);
        Poll::Ready(Ok(mine))
    }
}

/// A port held in the port table, as a proc: it gives the port back when
/// the other end of its link closes, or when it is cancelled. Nothing is
/// sent to it, and a packet that is goes nowhere.
#[derive(Debug, Fork)]
pub struct Lease {
    port: Port,
    end: LinkEnd,
}

impl Lease {
    /// Gives the port back.
    fn give_back<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        env.state().network().ports.remove(&self.port);
    }
}

impl<S: Network, P> Step<S, P> for Lease {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        loop {
            match env.recv(self.end) {
                Ok(Some(dropped)) => drop(dropped),
                Ok(None) => return Poll::Pending,
                Err(Closed) => {
                    self.give_back(env);
                    return Poll::Ready(());
                }
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.give_back(env);
    }
}

#[cfg(test)]
mod tests {
    use std::convert::Infallible;
    use std::net::Ipv4Addr;

    use super::*;
    use fictionet::stdlib::{Proc, Procs};
    use fictionet::world::World;

    const WEB: Port = Port {
        addr: IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)),
        protocol: Protocol::Tcp,
        number: 80,
    };

    #[test]
    fn a_bind_in_a_run_holds_its_port_until_its_task_ends() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let task = fcx.spawn(|fcx| async move {
                    fcx.run(Bind::new(WEB)).await?;
                    assert_eq!(fcx.run(Bind::new(WEB)).await, Err(InUse(WEB)));
                    Ok(())
                });
                task.join(&fcx).await?;
                fcx.run(Bind::new(WEB)).await?;
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A world that forks, with the network state and the binds' results.
    #[derive(Default, Fork)]
    struct Hosts {
        network: NetState,
        bound: Vec<Result<LinkEnd, InUse>>,
    }

    impl Network for Hosts {
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// Binds a port, then holds it until it is cancelled, or ends.
    #[derive(Fork)]
    struct Binder {
        port: Port,
        hold: bool,
    }

    impl<P: From<Lease>> Step<Hosts, P> for Binder {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Hosts, P>) -> Poll<()> {
            let Poll::Ready(bound) = Bind::new(self.port).step(env) else {
                unreachable!("a bind is done at once")
            };
            env.state().bound.push(bound);
            if self.hold {
                Poll::Pending
            } else {
                Poll::Ready(())
            }
        }
    }

    /// The procs of a world of binders.
    struct Binders;

    impl Procs for Binders {
        type Own = Binder;
        type Stack = Infallible;
    }

    #[test]
    fn a_bind_in_a_world_that_forks_holds_its_port_in_each_fork_apart() {
        let mut world: World<Hosts, Proc<Binders>> = World::new(Hosts::default());
        let holder = world.spawn(
            None,
            Proc::Own(Binder {
                port: WEB,
                hold: true,
            }),
        );
        world.spawn(
            None,
            Proc::Own(Binder {
                port: WEB,
                hold: false,
            }),
        );
        world.step(world.now()).unwrap();
        assert!(world.state().bound[0].is_ok());
        assert_eq!(world.state().bound[1], Err(InUse(WEB)));
        let lease = world
            .state()
            .network
            .holder(&WEB)
            .expect("the port is held");
        let fork = world.fork();
        world.cancel(holder);
        assert_eq!(world.state().network.holder(&WEB), None);
        assert_eq!(fork.state().network.holder(&WEB), Some(lease));
        assert_eq!((world.live(), fork.live()), (0, 2));
    }

    #[test]
    fn a_port_is_given_back_when_its_binder_ends() {
        let mut world: World<Hosts, Proc<Binders>> = World::new(Hosts::default());
        world.spawn(
            None,
            Proc::Own(Binder {
                port: WEB,
                hold: false,
            }),
        );
        world.step(world.now()).unwrap();
        assert!(world.state().bound[0].is_ok());
        assert_eq!(world.state().network.holder(&WEB), None);
        assert_eq!(world.live(), 0);
    }
}

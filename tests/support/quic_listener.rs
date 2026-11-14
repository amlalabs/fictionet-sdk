use fictionet::run::AsyncState;
use fictionet::stdlib::layer::{Budget, Chunk, Datagram, Layer, LayerWork, Top};
use fictionet::stdlib::network::DatagramSocket;
use fictionet::stdlib::services::quic::{
    Accepted, ConnectionProc, Listener, Listening, Quic, QuicWorld,
};
use fictionet::time::Instant;
use fictionet::world::{BudgetId, Env, ProcId, Step, Turn, World};
use std::collections::VecDeque;
use std::net::SocketAddr;
use std::sync::{Arc, Mutex};
use std::task::Poll;

#[derive(Default)]
struct Queues {
    input: VecDeque<(Vec<u8>, SocketAddr)>,
    output: VecDeque<(Vec<u8>, SocketAddr)>,
}
struct Socket(Arc<Mutex<Queues>>);
impl<P> DatagramSocket<AsyncState, P> for Socket {
    fn poll_recv(
        &mut self,
        _: &mut Env<'_, AsyncState, P>,
    ) -> Poll<Result<(Vec<u8>, SocketAddr), fictionet::RecvError>> {
        self.0
            .lock()
            .unwrap()
            .input
            .pop_front()
            .map_or(Poll::Pending, |packet| Poll::Ready(Ok(packet)))
    }
    fn send_to(&mut self, _: &mut Env<'_, AsyncState, P>, bytes: &[u8], peer: SocketAddr) {
        self.0
            .lock()
            .unwrap()
            .output
            .push_back((bytes.to_vec(), peer));
    }
}
enum Part<A: Layer<Lower = Quic, Upper = Top>> {
    Listener(Listening<Socket, A>),
    Connection(ConnectionProc<A>),
}
impl<A: Layer<Lower = Quic, Upper = Top>> QuicWorld<Part<A>, A, ()> for AsyncState {
    fn open_quic(
        env: &mut Env<'_, Self, Part<A>>,
        node: BudgetId,
        connection: ConnectionProc<A>,
    ) -> ProcId {
        env.spawn_in(node, Part::Connection(connection))
    }
}
impl<A> Step<AsyncState, Part<A>> for Part<A>
where
    A: Layer<Lower = Quic, Upper = Top>,
    A::Work: LayerWork<AsyncState, Part<A>, Output = A::Done>,
{
    type Output = ();
    fn step(&mut self, env: &mut Env<'_, AsyncState, Part<A>>) -> Poll<()> {
        match self {
            Self::Listener(listener) => listener.step(env).map(|result| result.unwrap()),
            Self::Connection(connection) => connection.step(env),
        }
    }
    fn cancel(self, env: &mut Env<'_, AsyncState, Part<A>>) {
        match self {
            Self::Listener(listener) => listener.cancel(env),
            Self::Connection(connection) => connection.cancel(env),
        }
    }
}

pub struct Server<A: Layer<Lower = Quic, Upper = Top>> {
    world: World<AsyncState, Part<A>>,
    listener: ProcId,
    queues: Arc<Mutex<Queues>>,
}
impl<A> Server<A>
where
    A: Layer<Lower = Quic, Upper = Top>,
    A::Work: LayerWork<AsyncState, Part<A>, Output = A::Done>,
{
    pub fn new(
        listener: Listener,
        entropy: fictionet::Stream,
        budget: Budget,
        make: impl Fn(Accepted) -> A + Send + Sync + 'static,
    ) -> Self {
        let queues = Arc::new(Mutex::new(Queues::default()));
        let listener = listener.serve(Socket(queues.clone()), entropy, budget, make);
        let mut world = World::new(AsyncState::default());
        let listener = world.spawn(None, Part::Listener(listener));
        Self {
            world,
            listener,
            queues,
        }
    }
    pub fn input(&mut self, bytes: Vec<u8>, peer: SocketAddr) {
        self.queues.lock().unwrap().input.push_back((bytes, peer));
        self.world.ring(self.listener);
    }
    pub fn step(&mut self, now: Instant) {
        assert!(matches!(self.world.step(now).unwrap(), Turn::Settled));
        assert!(self.world.next_misstep().is_none());
    }
    pub fn pop(&mut self) -> Option<Datagram<SocketAddr>> {
        self.queues
            .lock()
            .unwrap()
            .output
            .pop_front()
            .map(|(bytes, peer)| Datagram::new(Chunk::unpaid(bytes), peer))
    }
    pub fn has_input(&self) -> bool {
        !self.queues.lock().unwrap().input.is_empty()
    }
    pub fn now(&self) -> Instant {
        self.world.now()
    }
    pub fn deadline(&self) -> Option<Instant> {
        self.world.deadline()
    }
    pub fn versions(&self) -> impl Iterator<Item = u32> + '_ {
        let Some(Part::Listener(listener)) = self.world.part(self.listener) else {
            panic!("listener stopped")
        };
        listener
            .connections()
            .filter_map(|id| match self.world.part(id) {
                Some(Part::Connection(connection)) => connection.version(),
                _ => None,
            })
    }
}

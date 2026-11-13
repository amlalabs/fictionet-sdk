//! The key of a whole HTTP/2 server: the connection, its router, every
//! exchange and what waits between them, in one storage graph.

use std::convert::Infallible;
use std::sync::Arc;

use fictionet::stdlib::layer::{
    Chain, ChainKey, ChildId, Children, ChildrenKey, Closing, Layer, MuxCommand, MuxOp, Top,
};
use fictionet::time::Instant;
use fictionet_buf::{ChargeKey, Exploration};

use super::super::Handler;
use super::exchange::{ExchangeCommandKey, ExchangeEventKey};
use super::exploration::{UpKey, up_key};
use super::respond::{Http2Server, RespondKey};
use super::{Http2, Http2Key, HttpExchange, Opening};

/// A command from the router to the connection, with its storage.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DownKey {
    /// A command of one exchange.
    Child(ChildId, ExchangeCommandKey),
    /// More credit for one exchange's events.
    Credit(ChildId, u64),
    /// An exchange's first credit with the window it lends, if the window
    /// is still held: its charge and how many hold and borrow it.
    Window(ChildId, u64, Option<(ChargeKey, usize, usize)>),
    /// An exchange closed by the router.
    Close(ChildId, Closing),
}

fn down_key(command: &MuxCommand<HttpExchange, Top>, storage: &mut Exploration) -> DownKey {
    match command.op() {
        MuxOp::Child(id, command) => DownKey::Child(*id, command.exploration_key(storage)),
        MuxOp::Credit(id, units) => DownKey::Credit(*id, *units),
        MuxOp::Window(id, units, window) => DownKey::Window(
            *id,
            *units,
            window.upgrade().map(|charge| {
                // The upgraded reference read here is not one of the holders.
                (
                    storage.charge(&charge),
                    Arc::strong_count(&charge) - 1,
                    Arc::weak_count(&charge),
                )
            }),
        ),
        MuxOp::Close(id, closing) => DownKey::Close(*id, *closing),
        MuxOp::Control(never) => match *never {},
    }
}

/// The router of a server's exchanges, keyed with its exchanges.
pub type RouterKey<H> =
    ChildrenKey<(), RespondKey<H>, (), ExchangeEventKey, ExchangeCommandKey, DownKey, Infallible>;

/// A whole server: the connection under its router, and what waits
/// between them.
pub type Http2ServerKey<H> = ChainKey<Http2Key, RouterKey<H>, UpKey, DownKey>;

/// Reads `server` into `storage`, with times relative to `now`. `handler`
/// must describe the state of the handler every exchange shares. The
/// router's factory makes each exchange from the shared responder alone,
/// whose state every exchange's key holds.
pub fn exploration_server_key<H>(
    server: &Http2Server,
    storage: &mut Exploration,
    now: Instant,
    handler: impl Fn(&dyn Handler) -> H,
) -> Http2ServerKey<H> {
    exploration_layers_key(
        server,
        storage,
        now,
        |exchange, storage| exchange.exploration_key(now, storage, &handler),
        |()| (),
    )
}

/// The router of a connection's exchanges, each exchange any layer `B`.
pub type LayersKey<BK, T> =
    ChildrenKey<(), BK, T, ExchangeEventKey, ExchangeCommandKey, DownKey, Infallible>;

/// The connection under a router whose exchanges are any layer `B`, in one
/// storage graph, with times relative to `now`: `layer` reads an
/// exchange's layer, `timer` one of its timers. The router's factory must
/// keep no state of its own.
pub fn exploration_layers_key<B, BK, T>(
    server: &Chain<Http2, Children<B, Top, Opening>>,
    storage: &mut Exploration,
    now: Instant,
    layer: impl FnMut(&B, &mut Exploration) -> BK,
    timer: impl FnMut(&B::Timer) -> T,
) -> ChainKey<Http2Key, LayersKey<BK, T>, UpKey, DownKey>
where
    B: Layer<Lower = HttpExchange, Upper = Top>,
{
    server.exploration_key(
        storage,
        |connection, storage| connection.exploration_key(storage, now),
        |router, storage| {
            router.exploration_key(
                now,
                storage,
                (),
                layer,
                timer,
                |event, storage| event.exploration_key(storage),
                |command, storage| command.exploration_key(storage),
                down_key,
                |never, _| match *never {},
            )
        },
        |event, storage| up_key(event, storage, now),
        down_key,
    )
}

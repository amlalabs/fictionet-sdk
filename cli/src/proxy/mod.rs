//! `fictionet attach http-proxy` and `attach socks5`: one proxy
//! engine with two doors.
//!
//! Attach runs next to the world, not in the sandbox. It listens on a TCP
//! port (`--listen`), and the sandbox's programs reach the world through
//! it, told by `HTTPS_PROXY` or `ALL_PROXY`. Each proxied connection
//! becomes IP packets from the sandbox's address (`--ip-addr`), made by
//! the SDK's userspace TCP/IP stack, so the world still sees only IP
//! packets. Names are looked up with the world's DNS server (`--dns`).
//!
//! The sandbox needs no privileges. What keeps the agent in is the
//! platform: the sandbox may reach attach's port and nothing else.

mod http;
// This module owns the host syscall boundary.
#[allow(unsafe_code)]
mod link;
mod pump;
mod socks5;
mod stack;

use std::pin::Pin;
use std::sync::Arc;
use std::task::Poll;
use std::time::Duration;

use fictionet::Cx;
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Semaphore, oneshot};

use crate::config::{ProxyArgs, ProxyKind};
use crate::lifecycle;
use crate::world::{self, Failure, Greeting, err};
use fictionet_cli::attach_proxy::auth::Token;
use link::Link;
use stack::Stack;

/// At most this many client connections at once. Each one may hold up to
/// 512 KiB of buffers in the stack while data moves.
const MAX_CLIENTS: usize = 1024;

/// Once the world is gone, clients still being served get this long to
/// finish. A client waiting for a connection hears why it failed (`503`,
/// or SOCKS5 reply 1) in that time, before attach exits.
const SHUTDOWN_GRACE: Duration = Duration::from_secs(1);

/// One line on stderr.
pub(crate) fn log(line: &str) {
    eprintln!("fictionet attach: {line}");
}

/// Runs `world` as a real run on a thread of its own, under
/// `fictionet::block_on`, and waits for its result. The calling tokio
/// runtime is entered on that thread, so the world's code may use tokio;
/// the runtime must keep its driver running while the world does. A
/// panic in the run unwinds out of this future.
async fn run_world<F, Fut>(seed: fictionet::Seed, world: F) -> fictionet::Result
where
    F: FnOnce(fictionet::Cx) -> Fut + Send + 'static,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    let handle = tokio::runtime::Handle::current();
    let (finished, result) = tokio::sync::oneshot::channel();
    let thread = std::thread::spawn(move || {
        let _entered = handle.enter();
        #[expect(
            clippy::let_underscore_must_use,
            reason = "the receiver is only gone if the caller was dropped, and then nothing wants the result"
        )]
        let _ = finished.send(fictionet::block_on(fictionet::run(seed, world)));
    });
    let ran = result.await;
    // The thread has sent its result or unwound, so this join is brief.
    if let Err(panic) = thread.join() {
        std::panic::resume_unwind(panic);
    }
    ran.expect("the world's thread sends its result unless it panics")
}

/// Runs a proxy type to the end. `Ok` means the world closed the
/// connection.
pub(crate) fn run(args: ProxyArgs) -> Result<(), Failure> {
    lifecycle::clear_ready_file(args.ready_file.as_deref());
    let token = Token::from_file(&args.token_file).map_err(Failure::Error)?;
    // The stack and the clients it serves run on the world's thread (see
    // `run_world`), since the world's connections work only in tasks of
    // the run. The two worker threads run the writer to the world's
    // socket and the answers to clients turned away.
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .worker_threads(2)
        .enable_io()
        .enable_time()
        .build()
        .map_err(err("starting the runtime"))?;
    // Listen first, so a port that is taken stops attach before it says
    // hello. Clients that connect before the world accepts wait in the
    // listen queue.
    let std_listener = std::net::TcpListener::bind(args.listen)
        .map_err(err(&format!("listening on {}", args.listen)))?;
    std_listener
        .set_nonblocking(true)
        .map_err(err("making the listener nonblocking"))?;
    let listen = std_listener
        .local_addr()
        .map_err(err("reading the listening address"))?;
    let sock = world::handshake(&Greeting {
        world: &args.world,
        world_wait: args.world_wait,
        kind: args.kind.name(),
        name: &args.name,
        mtu: 1500,
    })?;
    let door = match args.kind {
        ProxyKind::Http => "HTTP proxy",
        ProxyKind::Socks5 => "SOCKS5 proxy",
    };
    log(&format!(
        "{} attached; {door} on {listen}, as {} with DNS at {}",
        args.name, args.ip_addr, args.dns
    ));
    lifecycle::write_ready_file(args.ready_file.as_deref(), &args.name)?;

    let result = runtime.block_on(async move {
        let listener = TcpListener::from_std(std_listener).map_err(err("listening"))?;
        let link = Link::new(sock).map_err(err("watching the world's socket"))?;
        let shared = link.shared();
        let (ip, dns, kind) = (args.ip_addr, args.dns, args.kind);
        let ran = run_world(fictionet::Seed::random(), move |fcx| async move {
            // The world's connections and sockets work only in tasks of
            // the run, so the clients are served in tasks of the run too.
            // The stack runs in a region of its own, which ends once the
            // world closes the connection and the stack's tasks have
            // stopped. Then no new connection can open, and the task that
            // takes clients is told to stop.
            let (stack_stopped, stopped) = oneshot::channel();
            let mut clients = None;
            let stack_ended = fcx
                .region(|scx| {
                    let stack = Stack::new(&scx, link, ip, dns);
                    clients = Some(
                        fcx.spawn(move |fcx| accept(fcx, listener, stack, token, kind, stopped)),
                    );
                    async { Ok(()) }
                })
                .await;
            drop(stack_stopped);
            // The clients' task ends only after its clients have, so the
            // run does not end, and drop a pending 503, before they finish.
            if let Some(clients) = clients {
                #[expect(
                    clippy::let_underscore_must_use,
                    reason = "taking clients never fails, and the stack's region decides the result"
                )]
                let _ = clients.join(&fcx).await;
            }
            stack_ended
        })
        .await;
        ran.map_err(|e| Failure::Error(format!("the stack stopped: {e}")))?;
        Ok::<_, Failure>(shared)
    });
    lifecycle::clear_ready_file(args.ready_file.as_deref());
    let shared = result?;
    if shared.dropped() > 0 {
        log(&format!(
            "{} packets dropped on a full queue to the world",
            shared.dropped()
        ));
    }
    match shared.error() {
        Some(why) => Err(Failure::Error(why)),
        None => {
            log("the world closed the connection; the proxy is closed");
            Ok(())
        }
    }
}

/// Takes client connections until `stopped` says the stack has stopped,
/// serving each in a task of a region of the clients. Then closes the
/// port, gives the clients still being served [`SHUTDOWN_GRACE`] to
/// finish, cancels the ones left, and returns once they have ended. Each
/// client holds a permit while it is served, at most [`MAX_CLIENTS`].
async fn accept(
    fcx: Cx,
    listener: TcpListener,
    stack: Stack,
    token: Token,
    kind: ProxyKind,
    mut stopped: oneshot::Receiver<()>,
) -> fictionet::Result {
    let limit = Arc::new(Semaphore::new(MAX_CLIENTS));
    fcx.region(|ccx| async move {
        loop {
            let accepted = std::future::poll_fn(|cx| {
                if Pin::new(&mut stopped).poll(cx).is_ready() {
                    return Poll::Ready(None);
                }
                listener.poll_accept(cx).map(Some)
            })
            .await;
            let client = match accepted {
                None => break,
                Some(Ok((client, _))) => client,
                Some(Err(e)) => {
                    // Out of file descriptors, most likely. Wait a moment
                    // rather than spin.
                    log(&format!("accepting a client: {e}"));
                    tokio::time::sleep(std::time::Duration::from_millis(100)).await;
                    continue;
                }
            };
            let Ok(permit) = limit.clone().try_acquire_owned() else {
                tokio::spawn(busy(client, kind));
                continue;
            };
            #[expect(
                clippy::let_underscore_must_use,
                reason = "TCP_NODELAY only lowers latency; the client's reads and writes report their own errors"
            )]
            let _ = client.set_nodelay(true);
            let (stack, token) = (stack.clone(), token.clone());
            ccx.spawn(move |ccx| async move {
                let serve = async {
                    match kind {
                        ProxyKind::Http => http::serve(client, stack, token).await,
                        ProxyKind::Socks5 => socks5::serve(client, stack, token).await,
                    }
                };
                #[expect(
                    clippy::let_underscore_must_use,
                    reason = "a client cancelled after the grace is the only other end, and it needs no answer"
                )]
                let _ = ccx.race(None, serve).await;
                drop(permit);
                Ok(())
            });
        }
        // The stack has stopped, so no new connection can open. Closing
        // the listener closes the port. The clients already here may
        // finish, and a client waiting for a connection hears why it
        // failed.
        drop(listener);
        let all_done = limit.acquire_many(MAX_CLIENTS as u32);
        #[expect(
            clippy::let_underscore_must_use,
            reason = "the grace only bounds how long clients may finish; the ones left are cancelled next"
        )]
        let _ = ccx.race(Some(ccx.now() + SHUTDOWN_GRACE), all_done).await;
        ccx.cancel();
        Ok(())
    })
    .await
}

/// Answers a client past [`MAX_CLIENTS`], then closes.
async fn busy(mut client: TcpStream, kind: ProxyKind) {
    use tokio::io::AsyncWriteExt;
    log(&format!(
        "more than {MAX_CLIENTS} clients at once; one turned away"
    ));
    if kind == ProxyKind::Http {
        #[expect(
            clippy::let_underscore_must_use,
            reason = "the turned-away client is logged above; this 503 only informs a client that may be gone"
        )]
        let _ = client
            .write_all(&fictionet_cli::attach_proxy::http::error_response(
                503,
                "too many connections through this proxy",
            ))
            .await;
    }
    #[expect(
        clippy::let_underscore_must_use,
        reason = "the turned-away client is logged above; closing a client that may be gone"
    )]
    let _ = client.shutdown().await;
}

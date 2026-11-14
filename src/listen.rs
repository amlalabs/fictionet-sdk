use fictionet::sync::Mutex;
use std::collections::{BTreeMap, HashMap};
use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::task::{Poll, Waker};
use std::time::Instant;

use crate::attach::Arrival;
use crate::attach::NameGuard;
use crate::relay::unix::cvt;
use crate::relay::{self, Message, PacketQueue, unix};
use crate::world::{AttachId, BudgetId, Lane, TURN};
use crate::{Attacher, Budget, Chunk, Cx, End, Packet, Pool, RecvError};
use fictionet_buf::Waiter;

/// Where a world listens for attachments.
///
/// [`listen`] takes one. Its text form is the one `fictionet attach --world`
/// and the other subcommands take, so a program can read it from its
/// command line with [`str::parse`] and print it back with `Display`:
///
/// ```
/// use fictionet::WorldSocket;
///
/// let socket: WorldSocket = "unix:/run/fictionet/world.sock".parse().unwrap();
/// assert_eq!(socket, WorldSocket::UnixSocket("/run/fictionet/world.sock".into()));
/// assert_eq!(socket.to_string(), "unix:/run/fictionet/world.sock");
/// assert!("/run/fictionet/world.sock".parse::<WorldSocket>().is_err());
/// ```
///
/// The enum is `#[non_exhaustive]` so that other transports, such as the
/// [TLS transport for remote sandboxes](crate::guide::roadmap#remote-attach-a-tls-transport),
/// can join it as variants.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum WorldSocket {
    /// A Unix `SOCK_SEQPACKET` socket at this path. Its text form is
    /// `unix:<path>`.
    UnixSocket(PathBuf),
}

impl std::str::FromStr for WorldSocket {
    type Err = ParseWorldSocketError;

    /// Parses `unix:<path>`. The path must not be empty.
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.strip_prefix("unix:") {
            Some(path) if !path.is_empty() => Ok(WorldSocket::UnixSocket(path.into())),
            _ => Err(ParseWorldSocketError {
                input: s.to_owned(),
            }),
        }
    }
}

impl std::fmt::Display for WorldSocket {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            WorldSocket::UnixSocket(path) => write!(f, "unix:{}", path.display()),
        }
    }
}

/// The error from parsing a [`WorldSocket`]: the text was not
/// `unix:<path>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseWorldSocketError {
    input: String,
}

impl std::fmt::Display for ParseWorldSocketError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "expected unix:<path>, not {:?}", self.input)
    }
}

impl std::error::Error for ParseWorldSocketError {}

/// Opens the world socket that `socket` names, so that `fictionet attach`
/// can attach sandboxes to the world. Each sandbox that attaches is added to
/// `attacher`, and the world receives it from the matching
/// [`Attachments`](crate::Attachments).
///
/// `listen` binds the socket and returns immediately. Accepting
/// connections continues on a helper thread that Fictionet starts, so
/// `listen` is not async and works the same under any executor, tokio or
/// [`block_on`](crate::block_on). It fails if the socket cannot be made,
/// for example when another live world is already listening at that path.
/// A socket file left behind by a world that has exited is replaced.
///
/// The socket speaks the [relay protocol](crate::guide::proto).
/// Dropping the returned [`Listening`] closes the socket, so no more
/// sandboxes can attach. Sandboxes already attached stay attached, and the
/// helper thread keeps running until the last of them detaches.
/// If a sandbox detaches before the world takes its attachment, the helper
/// thread reclaims its socket and buffers, even when the world is not
/// polling [`Attachments`](crate::Attachments).
/// If the kernel refuses to watch a sandbox connection, it is closed and
/// any existing attachment's next receive reports [`RecvError::Closed`].
/// Its queued outgoing packets are dropped. After a resource shortage
/// pauses accepts, the listener retries registration until it can accept again.
///
/// The attachment hub is marked as fed by a real listener. Using its
/// [`Attachments`](crate::Attachments) in a [`lab`](crate::lab), through
/// `get`, `next`, or `map`, fails that region before handing out an
/// attachment. The marker remains after the listener is dropped.
///
/// # How packets move
///
/// The helper thread does not carry packets. Once the world takes an
/// [`Attachment`](crate::Attachment), the run reads its connection
/// directly, without blocking, on the thread that polls the world, and
/// offers the world at most 64 of its packets per turn, so a sandbox that
/// always has packets waiting still lets the world's clock move. The world
/// takes a packet only while the sandbox's budget has room for what waits
/// for it; until then the run reads no further, and the sandbox finds its
/// socket full. Only when nothing is waiting does the run hand the
/// connection to the helper thread, which waits for it to become readable
/// and then wakes the world. So a busy attachment never waits on the
/// helper thread, and one that was idle pays one wake-up, some
/// microseconds.
///
/// Sending never waits either. A packet is written to the connection
/// immediately, as one whole datagram. If the connection's buffer is full, the
/// packet waits in a queue inside the world, and the queue is written out
/// as attach makes room, in order. The helper thread writes it out, so
/// this happens whether or not the world is reading from that attachment.
///
/// The queue has a budget of 32 MiB. Each waiting packet counts its buffer
/// and that buffer's record, and the queue its places, so a flood of tiny
/// packets is bounded too. A packet that would go past the budget is
/// dropped. This is loss in the transport, not
/// loss the world adds on purpose, and it makes the sandbox's TCP send data
/// again, often after a delay. The large budget absorbs bursts, such as
/// many downloads running side by side, so they are not lost. Enough
/// traffic can still fill any budget.
///
/// Each connection's buffers are also raised to 4 MiB. Going past the
/// system limit (`net.core.wmem_max`, about 200 KiB, a hundred full-size
/// packets) needs CAP_NET_ADMIN, so give the world's container that
/// capability. Without it, more packets wait in the queue.
///
#[doc = include_str!("../docs/diagrams/listen.svg")]
///
/// Polling a real run never blocks. For wall-clock timers behind
/// [`Cx::sleep`](crate::Cx::sleep), drive it with [`block_on`](crate::block_on)
/// on its own thread. That executor waits between polls until the next
/// deadline, and the listener's helper thread can wake it early. A real run
/// that only waits for wakers can use any executor.
///
/// ```no_run
/// # use fictionet::{Attachments, Cx, Result};
/// # async fn world(_fcx: Cx, _attachments: Attachments) -> Result { Ok(()) }
/// # fn main() -> Result {
/// let (attacher, attachments) = fictionet::attachments();
/// let socket = fictionet::WorldSocket::UnixSocket("/run/fictionet/world.sock".into());
/// let _listening = fictionet::listen(socket, attacher)?;
/// std::thread::spawn(move || {
///     fictionet::block_on(fictionet::run(fictionet::Seed::random(), |fcx| world(fcx, attachments)))
/// }).join().expect("the world thread panicked")
/// # }
/// ```
pub fn listen(socket: WorldSocket, attacher: Attacher) -> std::io::Result<Listening> {
    listen_with_ops(socket, attacher, ListenOps { epoll_ctl, accept4 })
}

/// The listener's registration and accept operations.
pub(crate) struct ListenOps {
    epoll_ctl: fn(RawFd, libc::c_int, RawFd, u32, u64) -> io::Result<()>,
    accept4: fn(RawFd) -> io::Result<OwnedFd>,
}

pub(crate) fn listen_with_ops(
    socket: WorldSocket,
    attacher: Attacher,
    ops: ListenOps,
) -> io::Result<Listening> {
    let WorldSocket::UnixSocket(path) = socket;
    let listener = bind(&path)?;
    // SAFETY: plain syscalls; each fd is owned from here.
    let epoll = unsafe { OwnedFd::from_raw_fd(cvt(libc::epoll_create1(libc::EPOLL_CLOEXEC))?) };
    // SAFETY: eventfd returns a fresh descriptor, checked before taking ownership.
    let wake_fd = unsafe {
        OwnedFd::from_raw_fd(cvt(libc::eventfd(
            0,
            libc::EFD_NONBLOCK | libc::EFD_CLOEXEC,
        ))?)
    };
    (ops.epoll_ctl)(
        epoll.as_raw_fd(),
        libc::EPOLL_CTL_ADD,
        listener.as_raw_fd(),
        libc::EPOLLIN as u32,
        LISTEN_TOKEN,
    )?;
    (ops.epoll_ctl)(
        epoll.as_raw_fd(),
        libc::EPOLL_CTL_ADD,
        wake_fd.as_raw_fd(),
        libc::EPOLLIN as u32,
        WAKE_TOKEN,
    )?;
    let shared = Arc::new(ListenShared {
        epoll,
        wake_fd,
        ops,
        conns: Mutex::new(HashMap::new()),
        closing: AtomicBool::new(false),
    });
    let (closed_tx, closed_rx) = mpsc::channel();
    let helper_shared = shared.clone();
    let helper_attacher = attacher.clone();
    std::thread::Builder::new()
        .name("fictionet-listen".into())
        .spawn(move || helper(helper_shared, listener, helper_attacher, closed_tx))?;
    Ok(Listening {
        shared,
        path,
        closed: closed_rx,
    })
}

fn epoll_ctl(epoll: RawFd, op: libc::c_int, fd: RawFd, events: u32, token: u64) -> io::Result<()> {
    let mut event = libc::epoll_event { events, u64: token };
    // SAFETY: `event` is valid for the call.
    cvt(unsafe { libc::epoll_ctl(epoll, op, fd, &mut event) })?;
    Ok(())
}

fn accept4(listener: RawFd) -> io::Result<OwnedFd> {
    // SAFETY: plain syscall; the returned fd is owned from here.
    unsafe {
        Ok(OwnedFd::from_raw_fd(cvt(libc::accept4(
            listener,
            std::ptr::null_mut(),
            std::ptr::null_mut(),
            libc::SOCK_NONBLOCK | libc::SOCK_CLOEXEC,
        ))?))
    }
}

/// Makes the listening socket. A socket file left behind by a world that is
/// gone is replaced; a live one is an error.
fn bind(path: &Path) -> io::Result<OwnedFd> {
    let (addr, len) = unix::address(path)?;
    let fd = unix::socket(true)?;
    // SAFETY: `addr` is a valid sockaddr_un of length `len`.
    let bound =
        |fd: &OwnedFd| cvt(unsafe { libc::bind(fd.as_raw_fd(), (&raw const addr).cast(), len) });
    if let Err(e) = bound(&fd) {
        if e.raw_os_error() != Some(libc::EADDRINUSE) {
            return Err(e);
        }
        use std::os::unix::fs::FileTypeExt;
        let is_socket = std::fs::symlink_metadata(path)
            .map(|m| m.file_type().is_socket())
            .unwrap_or(false);
        let stale = is_socket
            && matches!(unix::connect(path), Err(e) if e.raw_os_error() == Some(libc::ECONNREFUSED));
        if !stale {
            return Err(e);
        }
        std::fs::remove_file(path)?;
        bound(&fd)?;
    }
    // SAFETY: plain syscall.
    cvt(unsafe { libc::listen(fd.as_raw_fd(), 128) })?;
    Ok(fd)
}

const LISTEN_TOKEN: u64 = 0;
const WAKE_TOKEN: u64 = 1;

/// What the helper thread and the attachments of one [`listen`] share.
pub(crate) struct ListenShared {
    epoll: OwnedFd,
    ops: ListenOps,
    /// An eventfd that wakes the helper thread.
    wake_fd: OwnedFd,
    /// Accepted connections, by epoll token.
    conns: Mutex<HashMap<u64, Arc<ConnSlot>>>,
    /// The [`Listening`] was dropped.
    closing: AtomicBool,
}

impl ListenShared {
    fn unwatch(&self, fd: RawFd) {
        // Removing a watch is best-effort teardown. It grants no
        // readiness and clears no retry state, unlike ADD and MOD.
        #[expect(
            clippy::let_underscore_must_use,
            reason = "removing a watch is teardown; it grants no readiness and clears no retry state"
        )]
        let _ = (self.ops.epoll_ctl)(self.epoll.as_raw_fd(), libc::EPOLL_CTL_DEL, fd, 0, 0);
    }

    fn wake_helper(&self) {
        let one: u64 = 1;
        // SAFETY: writes 8 bytes from `one`. A full counter is fine: the
        // helper is awake then anyway.
        unsafe { libc::write(self.wake_fd.as_raw_fd(), (&raw const one).cast(), 8) };
    }
}

/// One accepted connection, shared by its [`SocketLink`] and the helper
/// thread.
struct ConnSlot {
    fd: OwnedFd,
    /// The connection's epoll token.
    token: u64,
    /// The world, waiting for a packet.
    waker: Mutex<Option<Waker>>,
    /// The connection's name, held until it closes from either side.
    name: Mutex<Option<NameGuard>>,
    /// Packets that found the connection full. The world adds to it in
    /// `send`; the helper thread writes it out when attach makes room, so
    /// it drains even while the world reads nothing.
    out: Mutex<OutQueue>,
}

impl ConnSlot {
    fn release_name(&self) {
        let guard = self.name.lock().take();
        drop(guard);
    }

    /// Writes queued packets until the connection is full again or the
    /// queue is empty, and watches for room only while packets wait.
    fn flush(&self, out: &mut OutQueue, shared: &ListenShared) {
        let fd = self.fd.as_raw_fd();
        while let Some(packet) = out.queue.front() {
            match unix::send_parts(fd, &[&[relay::PACKET], packet], true) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return,
                Err(_) => {
                    out.dropped += out.queue.len() as u64;
                    out.queue.clear();
                    break;
                }
            }
            out.queue.pop().expect("front was there");
        }
        // If MOD fails, want_out stays true: EPOLLOUT remains registered,
        // and the helper ignores it while the queue is empty.
        #[expect(
            clippy::let_underscore_must_use,
            reason = "if MOD fails, want_out stays true and EPOLLOUT stays registered, which the helper ignores while the queue is empty"
        )]
        let _ = self.watch_out(out, shared, false);
    }

    /// Asks epoll to report when the connection has room (`true`), or to
    /// stop (`false`). The helper thread then flushes the queue.
    fn watch_out(&self, out: &mut OutQueue, shared: &ListenShared, on: bool) -> io::Result<()> {
        if out.want_out == on {
            return Ok(());
        }
        let mut events = (libc::EPOLLIN | libc::EPOLLRDHUP | libc::EPOLLET) as u32;
        if on {
            events |= libc::EPOLLOUT as u32;
        }
        (shared.ops.epoll_ctl)(
            shared.epoll.as_raw_fd(),
            libc::EPOLL_CTL_MOD,
            self.fd.as_raw_fd(),
            events,
            self.token,
        )?;
        out.want_out = on;
        Ok(())
    }
}

/// The packets of one connection that wait for room, oldest first.
struct OutQueue {
    /// Holds at most [`QUEUE_LIMIT`].
    queue: PacketQueue,
    /// The connection is registered for writability.
    want_out: bool,
    /// The connection is closed: nothing more is queued.
    closed: bool,
    /// Packets dropped because the connection and the queue were full, or
    /// the connection closed.
    dropped: u64,
}

impl OutQueue {
    fn new() -> OutQueue {
        OutQueue {
            queue: PacketQueue::new(Some(QUEUE_LIMIT)),
            want_out: false,
            closed: false,
            dropped: 0,
        }
    }
}

/// A connection in its handshake, owned by the helper thread.
struct Handshake {
    fd: OwnedFd,
    deadline: Instant,
}

/// The helper thread: accepts connections, runs their handshakes, and wakes
/// idle attachments when their connection becomes readable.
fn helper(
    shared: Arc<ListenShared>,
    listener: OwnedFd,
    attacher: Attacher,
    closed: mpsc::Sender<()>,
) {
    let epoll = shared.epoll.as_raw_fd();
    let mut listener = Some(listener);
    // Expiry and shutdown close handshake sockets in token order.
    let mut handshakes: BTreeMap<u64, Handshake> = BTreeMap::new();
    let mut next_token: u64 = 2;
    let mut buf = vec![0u8; relay::MAX_MESSAGE + 1];
    let mut events = [libc::epoll_event { events: 0, u64: 0 }; 64];
    // While the process is out of descriptors or memory, pause accepts to
    // avoid spinning. Keep retrying until the listening socket is watched.
    let mut accept_paused: Option<Instant> = None;
    loop {
        if shared.closing.load(Ordering::Acquire) {
            if let Some(fd) = listener.take() {
                shared.unwatch(fd.as_raw_fd());
                drop(fd);
                handshakes.clear();
                accept_paused = None;
                #[expect(
                    clippy::let_underscore_must_use,
                    reason = "tells Drop the listener is closed; Drop may have stopped waiting"
                )]
                let _ = closed.send(());
            }
            if shared.conns.lock().is_empty() {
                return;
            }
        }
        let now = Instant::now();
        if let (Some(until), Some(fd)) = (accept_paused, &listener)
            && until <= now
        {
            accept_paused = match (shared.ops.epoll_ctl)(
                epoll,
                libc::EPOLL_CTL_ADD,
                fd.as_raw_fd(),
                libc::EPOLLIN as u32,
                LISTEN_TOKEN,
            ) {
                Ok(()) => None,
                Err(_) => Some(now + ACCEPT_RETRY),
            };
        }
        let timeout = handshakes
            .values()
            .map(|h| h.deadline)
            .chain(accept_paused)
            .map(|d| d.saturating_duration_since(now))
            .min()
            .map(|d| d.as_millis().min(i32::MAX as u128) as i32 + 1)
            .unwrap_or(-1);
        // SAFETY: `events` is valid for 64 entries.
        let n =
            unsafe { libc::epoll_wait(epoll, events.as_mut_ptr(), events.len() as i32, timeout) };
        let n = if n < 0 { 0 } else { n as usize };
        for event in &events[..n] {
            let (token, flags) = (event.u64, event.events);
            match token {
                LISTEN_TOKEN => {
                    let Some(fd) = &listener else { continue };
                    if accept_all(fd.as_raw_fd(), &shared, &mut handshakes, &mut next_token)
                        .is_err()
                    {
                        shared.unwatch(fd.as_raw_fd());
                        accept_paused = Some(Instant::now() + ACCEPT_RETRY);
                    }
                }
                WAKE_TOKEN => {
                    let mut count = [0u8; 8];
                    // SAFETY: reads 8 bytes into `count`.
                    unsafe { libc::read(shared.wake_fd.as_raw_fd(), count.as_mut_ptr().cast(), 8) };
                }
                token if handshakes.contains_key(&token) => {
                    let handshake = handshakes.remove(&token).unwrap();
                    if let Some(handshake) =
                        handshake_step(&shared, &attacher, token, handshake, &mut buf)
                    {
                        handshakes.insert(token, handshake);
                    }
                }
                token => {
                    let slot = shared.conns.lock().get(&token).cloned();
                    let Some(slot) = slot else { continue };
                    let hangup = (libc::EPOLLRDHUP | libc::EPOLLHUP | libc::EPOLLERR) as u32;
                    if flags & hangup != 0 {
                        slot.release_name();
                    }
                    if flags & libc::EPOLLOUT as u32 != 0 {
                        let mut out = slot.out.lock();
                        if !out.queue.is_empty() {
                            slot.flush(&mut out, &shared);
                        }
                    }
                    if flags & (libc::EPOLLIN as u32 | hangup) != 0 {
                        let waker = slot.waker.lock().take();
                        if let Some(w) = waker {
                            w.wake();
                        }
                    }
                }
            }
        }
        let now = Instant::now();
        handshakes.retain(|_, h| h.deadline > now);
    }
}

/// How long the helper waits before it accepts again after running out of
/// descriptors or memory.
const ACCEPT_RETRY: std::time::Duration = std::time::Duration::from_millis(100);

/// Accepts every waiting connection. An error means the process is out of
/// descriptors or memory, and the connections still wait.
fn accept_all(
    listener: RawFd,
    shared: &ListenShared,
    handshakes: &mut BTreeMap<u64, Handshake>,
    next_token: &mut u64,
) -> io::Result<()> {
    loop {
        let fd = match (shared.ops.accept4)(listener) {
            Ok(fd) => fd,
            Err(err) => match err.raw_os_error() {
                Some(libc::EINTR) | Some(libc::ECONNABORTED) => continue,
                Some(libc::EMFILE | libc::ENFILE | libc::ENOBUFS | libc::ENOMEM) => {
                    return Err(err);
                }
                _ => return Ok(()),
            },
        };
        unix::raise_buffers(fd.as_raw_fd());
        let token = *next_token;
        *next_token += 1;
        if (shared.ops.epoll_ctl)(
            shared.epoll.as_raw_fd(),
            libc::EPOLL_CTL_ADD,
            fd.as_raw_fd(),
            libc::EPOLLIN as u32,
            token,
        )
        .is_ok()
        {
            handshakes.insert(
                token,
                Handshake {
                    fd,
                    deadline: Instant::now() + relay::HANDSHAKE_TIMEOUT,
                },
            );
        }
    }
}

/// Reads a `hello` if one is there. Gives the handshake back if it still
/// waits for one; otherwise the connection is accepted or closed.
fn handshake_step(
    shared: &Arc<ListenShared>,
    attacher: &Attacher,
    token: u64,
    handshake: Handshake,
    buf: &mut [u8],
) -> Option<Handshake> {
    let fd = handshake.fd.as_raw_fd();
    let n = match unix::recv(fd, buf, true) {
        Ok(0) => return None,
        Ok(n) => n,
        Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Some(handshake),
        Err(_) => return None,
    };
    let refuse = |reason: &str| {
        #[expect(
            clippy::let_underscore_must_use,
            reason = "the handshake is dropped either way; this reply only informs a client that may be gone"
        )]
        let _ = unix::send(fd, &Message::Refuse(reason.to_owned()).encode(), true);
    };
    let hello = match relay::decode(&buf[..n]) {
        Ok(Message::Hello(hello)) => hello,
        // Anything else first, including `auth`, which the local socket
        // does not use, closes the connection.
        _ => return None,
    };
    if hello.version != relay::VERSION {
        refuse(&format!("unsupported protocol version {}", hello.version));
        return None;
    }
    if hello.kind.starts_with("observe") {
        refuse(&format!("unknown attach type {}", hello.kind));
        return None;
    }
    let guard = match attacher.reserve(&hello.name) {
        Ok(guard) => guard,
        Err(crate::AttachError::Taken) => {
            refuse(&format!("{} is already attached", hello.name));
            return None;
        }
        Err(error) => {
            refuse(&error.to_string());
            return None;
        }
    };
    let events = (libc::EPOLLIN | libc::EPOLLRDHUP | libc::EPOLLET) as u32;
    if let Err(error) = (shared.ops.epoll_ctl)(
        shared.epoll.as_raw_fd(),
        libc::EPOLL_CTL_MOD,
        fd,
        events,
        token,
    ) {
        refuse(&format!("cannot watch connection: {error}"));
        return None;
    }
    if unix::send(fd, &Message::Accept.encode(), true).is_err() {
        return None;
    }
    let slot = Arc::new(ConnSlot {
        fd: handshake.fd,
        token,
        waker: Mutex::new(None),
        name: Mutex::new(Some(guard)),
        out: Mutex::new(OutQueue::new()),
    });
    shared.conns.lock().insert(token, slot.clone());
    let memory = Budget::unlimited();
    let link = SocketLink {
        listen: shared.clone(),
        token,
        slot,
        pool: Pool::new(&memory, PACKET_SLOT, POOLED),
        memory,
        memory_waiter: None,
        buf: vec![0u8; relay::MAX_MESSAGE + 1],
        closed: false,
        unpaid: 0,
    };
    attacher.deliver(Arrival::from_socket(hello.name, hello.mtu, link));
    None
}

/// How many bytes of packets may wait for room in a connection, with their
/// records and the queue's places ([`PacketQueue`]). Past that, packets are
/// dropped.
const QUEUE_LIMIT: usize = 32 << 20;

/// The bytes of a block a packet from attach is read into: its tag and an
/// MTU of 1500, with room to spare. A longer packet spills into the link's
/// own buffer and is copied out whole, into storage paid from the same
/// budget before it is made; with no room, it is dropped.
pub(crate) const PACKET_SLOT: usize = 2048;

/// The most blocks a link keeps for reuse.
const POOLED: usize = 16;

/// The connection behind an [`Attachment`] made by [`listen`].
pub(crate) struct SocketLink {
    listen: Arc<ListenShared>,
    token: u64,
    slot: Arc<ConnSlot>,
    /// The blocks packets are read into. A packet goes to the world in its
    /// block, which comes back here when the world drops it.
    pool: Pool,
    /// What the blocks are paid from: the sandbox's budget, given when the
    /// world takes the attachment ([`attach`]), for as long as anything
    /// keeps a block.
    memory: Budget,
    /// Kept while the reader waits for memory, so a release can wake it.
    memory_waiter: Option<Waiter>,
    /// Where a packet longer than a block is read past the block.
    buf: Vec<u8>,
    /// The connection is closed: every `recv` is `Closed`.
    closed: bool,
    /// Packets too long for a block that the budget had no room to
    /// copy out whole, dropped as they were read.
    unpaid: u64,
}

/// Attaches the sandbox called `name` that came through `link` to the
/// world of `fcx`'s run, as a step of the task being polled, and returns
/// the end world code uses for it.
///
/// The attachment is the world's own ([`World::attach`](crate::world::World::attach)),
/// paid for by a node of `budget`'s limit under the world's root: what
/// waits in the world for the sandbox's frames, either way, counts
/// against it, and the world refuses a frame it has no room for. The
/// blocks the frames are read into are paid from `budget` itself. So the
/// same limit is counted twice, and a sandbox can hold up to twice its
/// budget, until M7 pays the block pool from the node and the two counts
/// become one.
///
/// The run moves the attachment's frames each turn ([`Socket`]). Packets
/// come into the world only through the attachment's link, so a sandbox
/// the world does not read is held back at its socket. An attachment the
/// world cannot make, which takes its arenas being full, is closed: its
/// end reads `Closed`.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub(crate) fn attach(fcx: &Cx, name: &str, mtu: u16, budget: &Budget, mut link: SocketLink) -> End {
    link.pay_from(budget);
    let attached = fcx
        .run
        .lend
        .borrow(|env| env.attach_outside(name, mtu, budget.limit()))
        .unwrap_or_else(|| panic!("{}", crate::run::OUTSIDE));
    match attached {
        Ok((id, node, inside)) => {
            fcx.run.attached(Socket {
                id,
                node,
                link,
                ingress: Lane::default(),
                egress: Lane::default(),
                stop: Stop::Parked,
            });
            crate::cable::attached(&fcx.run, inside)
        }
        Err(_) => {
            drop(link);
            let (end, far) = crate::pair();
            drop(far);
            end
        }
    }
}

/// A connection from attach whose sandbox is attached to a run's world:
/// what the run moves its frames with. Each turn, the run reads the
/// connection into the ingress lane while the lane has room
/// ([`read`](Self::read)); its edge offers the world the lane's frames,
/// at most [`TURN`](crate::world::TURN) of them, and leaves the rest
/// while the world refuses; and the run writes what the edge pulled into
/// the egress lane to the connection ([`write`](Self::write)). A full
/// ingress lane leaves the connection unread, so a sandbox whose world
/// has no room for its frames finds its socket full.
pub(crate) struct Socket {
    /// The world's attachment.
    pub(crate) id: AttachId,
    /// The node that pays for it, which the run retires when it goes.
    pub(crate) node: BudgetId,
    link: SocketLink,
    /// Frames read from the connection, for the world.
    pub(crate) ingress: Lane,
    /// Frames from the world, for the connection.
    pub(crate) egress: Lane,
    /// Where the last read stopped.
    stop: Stop,
}

/// One packet taken from a connection.
#[derive(Debug)]
enum Read {
    /// A packet, in storage the sandbox's budget pays for.
    Packet(Packet),
    /// A packet too long for a block that the budget had no room to copy
    /// out whole: dropped as it was read, and counted.
    Dropped,
}

/// Where a read of a connection into its lane stopped
/// ([`SocketLink::read_into`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Stop {
    /// The lane was full.
    Lane,
    /// It took the most packets a turn takes from a connection, kept and
    /// dropped ones together.
    Turn,
    /// It found nothing it could read now, and left the waker to be woken
    /// when it can: none has been read yet, too.
    Parked,
    /// Attach has gone.
    Ended,
}

impl Socket {
    /// Reads the connection into the ingress lane, as
    /// [`SocketLink::read_into`] does. Once the sandbox has gone, it reads
    /// nothing more.
    pub(crate) fn read(&mut self, waker: &Waker) {
        if self.stop != Stop::Ended {
            self.stop = self.link.read_into(&self.ingress, waker);
        }
    }

    /// Whether the connection may hold packets that nothing will wake the
    /// run for: the last read stopped at a full lane that has room now,
    /// or at the most packets a turn takes. The run reads again in the
    /// next turn.
    pub(crate) fn unread(&self) -> bool {
        match self.stop {
            Stop::Lane => self.ingress.has_room(),
            Stop::Turn => true,
            Stop::Parked | Stop::Ended => false,
        }
    }

    /// Writes the frames in the egress lane to the connection. A write
    /// never waits: what the connection has no room for waits in its queue.
    pub(crate) fn write(&mut self) {
        while let Some(popped) = self.egress.pop() {
            self.link.send(popped.frame);
        }
    }

    /// Whether the sandbox has gone and every frame it sent has been
    /// offered to the world.
    pub(crate) fn done(&self) -> bool {
        self.stop == Stop::Ended && self.ingress.is_empty()
    }

    /// How many packets too long for a block the sandbox's budget had no
    /// room to copy out whole, which were dropped as they were read.
    pub(crate) fn unpaid(&self) -> u64 {
        self.link.unpaid
    }
}

impl SocketLink {
    /// Reads packets into blocks paid from `budget` from now on, through a
    /// view of it, so that a refusal here is not taken for another
    /// holder's. Blocks already taken go back to the pool they came from.
    fn pay_from(&mut self, budget: &Budget) {
        self.memory_waiter = None;
        self.memory = budget.view();
        self.pool = Pool::new(&self.memory, PACKET_SLOT, POOLED);
    }

    /// Whether attach is known to have closed the connection.
    pub(crate) fn peer_gone(&self) -> bool {
        self.closed || self.slot.name.lock().is_none()
    }

    fn close(&mut self) {
        self.closed = true;
        {
            let mut out = self.slot.out.lock();
            out.closed = true;
            out.queue.clear();
        }
        unix::shutdown(self.slot.fd.as_raw_fd());
        self.slot.release_name();
    }

    /// Reads the connection into `lane`, at most [`TURN`] packets, and
    /// says where it stopped. Every packet taken from the connection
    /// counts toward the bound, one dropped as it was read too, so a
    /// sandbox that sends nothing the world can keep still hands the
    /// thread back. `waker` is woken when there is more to read once it
    /// stopped with nothing it could read now ([`Stop::Parked`]): when the
    /// connection becomes readable, or when memory frees for a block.
    fn read_into(&mut self, lane: &Lane, waker: &Waker) -> Stop {
        for _ in 0..TURN {
            if !lane.has_room() {
                return Stop::Lane;
            }
            match self.recv(waker) {
                Poll::Ready(Ok(Read::Packet(frame))) => {
                    let pushed = lane.push(frame);
                    assert!(pushed.is_ok(), "the lane had room");
                }
                Poll::Ready(Ok(Read::Dropped)) => {}
                Poll::Ready(Err(_)) => return Stop::Ended,
                Poll::Pending => return Stop::Parked,
            }
        }
        Stop::Turn
    }

    /// The next packet from the connection, read into a block paid from
    /// the sandbox's budget, or [`Read::Dropped`] for one dropped as it
    /// was read. Pending when none can be read now: `waker` is woken when
    /// the connection becomes readable, or when a block returns or memory
    /// frees for one. `Closed` once attach has gone.
    fn recv(&mut self, waker: &Waker) -> Poll<Result<Read, RecvError>> {
        if self.closed {
            return Poll::Ready(Err(RecvError::Closed));
        }
        let fd = self.slot.fd.as_raw_fd();
        let mut registered = false;
        loop {
            let since = self.memory.refusals();
            let Some(mut block) = self.pool.take(&self.memory, 0) else {
                // A block returned to this pool keeps its charge, so it
                // wakes the reader even when no memory frees.
                if self.pool.wait_for_return(waker) {
                    continue;
                }
                // The packets wait in the socket until a block returns
                // or memory frees for a new one.
                let task = || Waiter::task(waker);
                let waiter = self.memory_waiter.get_or_insert_with(task);
                if !waiter.wakes_task(waker) {
                    *waiter = task();
                }
                self.memory.wake_when_freed(waiter, since);
                return Poll::Pending;
            };
            let room = block.room();
            let mut got = Ok(0);
            block.fill(|head| {
                got = unix::recv_parts(fd, head, &mut self.buf, true);
                got.as_ref().map_or(0, |&n| n.min(room))
            });
            match got {
                Ok(n) if (1..=relay::MAX_MESSAGE).contains(&n) && block[0] == relay::PACKET => {
                    let packet = if n <= room {
                        // The packet stays in the block it was read into,
                        // past its tag.
                        block.advance(1);
                        block
                    } else {
                        // Copied out of the link's buffer into storage the
                        // sandbox's budget pays for first. With no room, the
                        // packet is dropped, as on a congested link, and
                        // counted: it is dropped before the world sees it.
                        let Some(mut whole) = Chunk::block(&self.memory, 0, n - 1) else {
                            self.unpaid += 1;
                            return Poll::Ready(Ok(Read::Dropped));
                        };
                        whole
                            .extend_within(&block[1..])
                            .expect("the block holds the packet");
                        whole
                            .extend_within(&self.buf[..n - room])
                            .expect("the block holds the packet");
                        whole
                    };
                    return Poll::Ready(Ok(Read::Packet(Packet::from_chunk(packet))));
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    if registered {
                        return Poll::Pending;
                    }
                    // Hand the connection to the helper thread, then read
                    // once more: a packet may have come in before the
                    // waker was in place.
                    let old = self.slot.waker.lock().replace(waker.clone());
                    drop(old);
                    registered = true;
                }
                _ => {
                    // EOF, oversized datagrams, wrong kinds, and terminal errors close.
                    self.close();
                    return Poll::Ready(Err(RecvError::Closed));
                }
            }
        }
    }

    /// Writes a packet to attach, or queues it while the connection is full.
    pub(crate) fn send(&mut self, packet: Packet) {
        if self.closed {
            return;
        }
        let mut out = self.slot.out.lock();
        if out.closed {
            return;
        }
        if !out.queue.is_empty() {
            self.slot.flush(&mut out, &self.listen);
        }
        if out.queue.is_empty() {
            match unix::send_parts(self.slot.fd.as_raw_fd(), &[&[relay::PACKET], &packet], true) {
                Ok(()) => {
                    drop(out);
                    return;
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                // Attach is gone; the next `recv` says so.
                Err(_) => {
                    out.dropped += 1;
                    return;
                }
            }
        }
        if out.queue.try_push(packet).is_err() {
            out.dropped += 1;
            return;
        }
        if self.slot.watch_out(&mut out, &self.listen, true).is_err() {
            out.dropped += out.queue.len() as u64;
            // The helper must not flush packets counted as dropped.
            out.queue.clear();
            drop(out);
            self.close();
        }
    }
}

impl Drop for SocketLink {
    fn drop(&mut self) {
        self.listen.unwatch(self.slot.fd.as_raw_fd());
        let last = {
            let mut conns = self.listen.conns.lock();
            conns.remove(&self.token);
            conns.is_empty()
        };
        self.slot.release_name();
        if last && self.listen.closing.load(Ordering::Acquire) {
            self.listen.wake_helper();
        }
    }
}

/// A world socket that sandboxes can attach to. Made by [`listen`].
///
/// Dropping it closes the socket. Attachments already made keep working.
pub struct Listening {
    shared: Arc<ListenShared>,
    path: PathBuf,
    /// The helper thread says here that it closed the socket.
    closed: mpsc::Receiver<()>,
}

impl Listening {
    /// Binds a socket with a new attachment channel.
    /// Keep the returned guard alive while accepting attachments.
    /// Existing attachments survive when the guard is dropped.
    pub fn bind(socket: WorldSocket) -> std::io::Result<(Self, crate::Attachments)> {
        let (attacher, attachments) = crate::attachments();
        let listening = listen(socket, attacher)?;
        Ok((listening, attachments))
    }
}

impl Drop for Listening {
    fn drop(&mut self) {
        self.shared.closing.store(true, Ordering::Release);
        self.shared.wake_helper();
        #[expect(
            clippy::let_underscore_must_use,
            reason = "Drop waits a bounded time for the helper to close the listener, then removes the socket file either way"
        )]
        let _ = self.closed.recv_timeout(std::time::Duration::from_secs(5));
        #[expect(
            clippy::let_underscore_must_use,
            reason = "removes the listener's socket file in Drop"
        )]
        let _ = std::fs::remove_file(&self.path);
    }
}

impl std::fmt::Debug for Listening {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Listening")
            .field("path", &self.path)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Seed, attachments, block_on, run};
    use std::future::{Future, poll_fn};
    use std::sync::atomic::AtomicUsize;
    use std::time::Duration;

    const TIMEOUT: Duration = Duration::from_secs(5);

    #[derive(Default)]
    struct Task(AtomicUsize);

    impl std::task::Wake for Task {
        fn wake(self: Arc<Self>) {
            self.0.fetch_add(1, Ordering::AcqRel);
        }
    }

    fn socket(tag: &str) -> WorldSocket {
        WorldSocket::UnixSocket(std::env::temp_dir().join(format!(
            "fictionet-listen-{}-{tag}.sock",
            std::process::id()
        )))
    }

    struct Client(OwnedFd);

    /// A link over one end of a new socket pair, made as `listen` makes one
    /// for a connection it accepted, and a client on the other end that has
    /// finished its handshake. Its reads are the ones a run makes.
    fn socket_link(listening: &Listening) -> (SocketLink, Client) {
        let mut fds = [0; 2];
        // SAFETY: socketpair writes two new descriptors into `fds`.
        cvt(unsafe {
            libc::socketpair(
                libc::AF_UNIX,
                libc::SOCK_SEQPACKET | libc::SOCK_CLOEXEC,
                0,
                fds.as_mut_ptr(),
            )
        })
        .unwrap();
        // SAFETY: socketpair returned both descriptors, and nothing else
        // owns them.
        let (fd, client) = unsafe { (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1])) };
        unix::set_timeout(client.as_raw_fd(), libc::SO_RCVTIMEO, Some(TIMEOUT)).unwrap();
        let token = u64::MAX;
        let slot = Arc::new(ConnSlot {
            fd,
            token,
            waker: Mutex::new(None),
            name: Mutex::new(None),
            out: Mutex::new(OutQueue::new()),
        });
        let memory = Budget::unlimited();
        let link = SocketLink {
            listen: listening.shared.clone(),
            token,
            slot,
            pool: Pool::new(&memory, PACKET_SLOT, POOLED),
            memory,
            memory_waiter: None,
            buf: vec![0u8; relay::MAX_MESSAGE + 1],
            closed: false,
            unpaid: 0,
        };
        (link, Client(client))
    }

    /// The next packet `link` reads, which the client sent already.
    fn recv(link: &mut SocketLink) -> Packet {
        match link.recv(Waker::noop()) {
            Poll::Ready(Ok(Read::Packet(packet))) => packet,
            other => panic!("no packet was read: {other:?}"),
        }
    }

    impl Client {
        fn hello(path: &Path, name: &str) -> Self {
            let fd = unix::connect(path).unwrap();
            unix::set_timeout(fd.as_raw_fd(), libc::SO_RCVTIMEO, Some(TIMEOUT)).unwrap();
            let hello = Message::Hello(relay::Hello {
                version: relay::VERSION,
                mtu: 1500,
                kind: "tun".into(),
                name: name.into(),
            });
            unix::send(fd.as_raw_fd(), &hello.encode(), false).unwrap();
            Self(fd)
        }

        fn recv(&self) -> Vec<u8> {
            let mut buf = vec![0; relay::MAX_MESSAGE + 1];
            let n =
                unix::recv(self.0.as_raw_fd(), &mut buf, false).expect("receive before timeout");
            buf.truncate(n);
            buf
        }
    }

    #[test]
    fn accepts_resume_after_accept_and_registration_resource_errors() {
        static ACCEPTS: AtomicUsize = AtomicUsize::new(0);
        static ADDS: AtomicUsize = AtomicUsize::new(0);
        static PAUSED: std::sync::Mutex<Option<mpsc::Sender<()>>> = std::sync::Mutex::new(None);
        let (paused_tx, paused_rx) = mpsc::channel();
        *PAUSED.lock().unwrap() = Some(paused_tx);
        let ops = ListenOps {
            accept4: |fd| {
                if ACCEPTS.fetch_add(1, Ordering::SeqCst) == 0 {
                    Err(io::Error::from_raw_os_error(libc::EMFILE))
                } else {
                    accept4(fd)
                }
            },
            epoll_ctl: |epoll, op, fd, events, token| {
                if op == libc::EPOLL_CTL_ADD
                    && token == LISTEN_TOKEN
                    && ADDS.fetch_add(1, Ordering::SeqCst) == 1
                {
                    Err(io::Error::from_raw_os_error(libc::ENOMEM))
                } else {
                    epoll_ctl(epoll, op, fd, events, token)?;
                    if op == libc::EPOLL_CTL_DEL
                        && let Some(tx) = PAUSED.lock().unwrap().take()
                    {
                        tx.send(()).unwrap();
                    }
                    Ok(())
                }
            },
        };
        let (attacher, _attachments) = attachments();
        let listening = listen_with_ops(socket("accept-retry"), attacher, ops).unwrap();
        let first = Client::hello(&listening.path, "first");
        paused_rx.recv_timeout(TIMEOUT).expect("accepts paused");
        let late = Client::hello(&listening.path, "late");
        assert_eq!(late.recv(), [relay::ACCEPT]);
        assert_eq!(first.recv(), [relay::ACCEPT]);
        assert_eq!(ADDS.load(Ordering::SeqCst), 3);
        assert!(ACCEPTS.load(Ordering::SeqCst) >= 3);
    }

    #[test]
    fn failed_send_watch_closes_the_attachment_and_drops_queued_packets() {
        static FAILURES: AtomicUsize = AtomicUsize::new(0);
        let ops = ListenOps {
            epoll_ctl: |epoll, op, fd, events, token| {
                if op == libc::EPOLL_CTL_MOD && events & libc::EPOLLOUT as u32 != 0 {
                    FAILURES.fetch_add(1, Ordering::SeqCst);
                    Err(io::Error::from_raw_os_error(libc::ENOMEM))
                } else {
                    epoll_ctl(epoll, op, fd, events, token)
                }
            },
            accept4,
        };
        let (attacher, mut attachments) = attachments();
        let listening = listen_with_ops(socket("send-watch"), attacher.clone(), ops).unwrap();
        let client = Client::hello(&listening.path, "agent");
        assert_eq!(client.recv(), [relay::ACCEPT]);
        let shared = listening.shared.clone();
        let (done_tx, done_rx) = mpsc::channel();
        let world = std::thread::spawn(move || {
            let result = block_on(run(Seed::from_u64(0), move |fcx| async move {
                let mut agent = attachments.get(&fcx, "agent", &Budget::unlimited()).await?;
                let slot = shared.conns.lock().get(&2).unwrap().clone();
                // The client does not drain the burst, so it exceeds even
                // the raised socket buffer and needs EPOLLOUT.
                for _ in 0..10_000 {
                    agent.end().send(Packet::new(vec![0; 1400]));
                }
                assert_eq!(fcx.recv(agent.end()).await, Err(RecvError::Closed));
                let out = slot.out.lock();
                assert!(out.closed);
                assert!(!out.want_out);
                assert!(out.queue.is_empty());
                assert_eq!(out.dropped, 1);
                Ok(())
            }));
            done_tx.send(result).unwrap();
        });
        done_rx
            .recv_timeout(TIMEOUT)
            .expect("the world's receive must report Closed")
            .unwrap();
        world.join().unwrap();
        assert_eq!(FAILURES.load(Ordering::SeqCst), 1);
        assert!(attacher.reserve("agent").is_ok(), "name must be released");
    }

    /// A packet from attach reaches the world in the block it was read
    /// into, which comes back to the link when the world drops it; a
    /// packet longer than a block arrives whole.
    #[test]
    fn packets_from_attach_arrive_in_the_blocks_they_were_read_into() {
        let (attacher, _attachments) = attachments();
        let listening = listen(socket("pooled"), attacher).unwrap();
        let (mut link, client) = socket_link(&listening);
        let short: Vec<u8> = (0..1400).map(|i| i as u8).collect();
        let long: Vec<u8> = (0..3 * PACKET_SLOT).map(|i| (i * 7) as u8).collect();
        for bytes in [&short, &short, &long] {
            unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], bytes], false).unwrap();
        }
        let first = recv(&mut link);
        assert_eq!(first, short[..]);
        assert_eq!(first.chunk().capacity(), PACKET_SLOT, "not copied out");
        let at = first.as_ptr().addr();
        drop(first);
        let second = recv(&mut link);
        assert_eq!(second, short[..]);
        assert_eq!(
            second.as_ptr().addr(),
            at,
            "the same block, read into again"
        );
        assert_eq!(recv(&mut link), long[..]);
    }

    /// Once the world gives the sandbox's budget, the block a packet is
    /// read into is paid from it for as long as anything keeps it; with no
    /// room left the link reads nothing more until memory frees.
    #[test]
    fn packets_from_attach_are_paid_from_the_sandboxs_budget() {
        let (attacher, _attachments) = attachments();
        let listening = listen(socket("paid"), attacher).unwrap();
        let (mut link, client) = socket_link(&listening);
        let packets: Vec<Vec<u8>> = (0..3u8).map(|i| vec![i; 100]).collect();
        for bytes in &packets {
            unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], bytes], false).unwrap();
        }
        let budget = Budget::new(2 * PACKET_SLOT);
        link.pay_from(&budget);
        let first = recv(&mut link);
        assert_eq!(first, packets[0][..]);
        assert!(
            budget.used() >= first.chunk().capacity(),
            "a packet kept is not paid from the sandbox's budget"
        );
        let second = recv(&mut link);
        assert_eq!(second, packets[1][..]);
        let old = Arc::new(Task::default());
        assert!(link.recv(&Waker::from(old.clone())).is_pending());
        let task = Arc::new(Task::default());
        assert!(link.recv(&Waker::from(task.clone())).is_pending());
        drop(first);
        assert!(
            task.0.load(Ordering::Acquire) > 0,
            "freed memory must wake the reader"
        );
        assert_eq!(old.0.load(Ordering::Acquire), 0);
        assert_eq!(recv(&mut link), packets[2][..]);
        drop(second);
    }

    #[test]
    fn a_returned_packet_wakes_a_receiver_with_a_full_budget() {
        let (attacher, _attachments) = attachments();
        let listening = listen(socket("return-wake"), attacher).unwrap();
        let (mut link, client) = socket_link(&listening);
        for _ in 0..3 {
            unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], &[1; 100]], false).unwrap();
        }
        let budget = Budget::new(4 * PACKET_SLOT);
        link.pay_from(&budget);
        drop(recv(&mut link));
        let packet = recv(&mut link);
        let held = budget.charge(budget.limit() - budget.used()).unwrap();
        let used = budget.used();
        let task = Arc::new(Task::default());
        assert!(link.recv(&Waker::from(task.clone())).is_pending());
        drop(packet);
        assert_eq!(budget.used(), used, "the returned block stays paid");
        assert!(
            task.0.load(Ordering::Acquire) > 0,
            "a returned block must wake the reader"
        );
        drop(recv(&mut link));
        drop(held);
    }

    /// A packet longer than a block is copied out of the link's buffer
    /// into storage the sandbox's budget paid for first; with no room for
    /// it, it is dropped, as on a congested link, and the next one comes.
    #[test]
    fn a_packet_longer_than_a_block_is_paid_from_the_sandboxs_budget() {
        let (attacher, mut attachments) = attachments();
        let listening = listen(socket("long-paid"), attacher).unwrap();
        let client = Client::hello(&listening.path, "agent");
        assert_eq!(client.recv(), [relay::ACCEPT]);
        let short: Vec<u8> = (0..100).map(|i| i as u8).collect();
        let long: Vec<u8> = (0..3 * PACKET_SLOT).map(|i| (i * 7) as u8).collect();
        for bytes in [&long, &short, &long, &short] {
            unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], bytes], false).unwrap();
        }
        block_on(run(Seed::from_u64(0), move |fcx| async move {
            let budget = Budget::new(6 * PACKET_SLOT);
            let mut agent = attachments.get(&fcx, "agent", &budget).await?;
            let first = fcx.recv(agent.end()).await?;
            assert_eq!(first, long[..]);
            assert!(
                first.chunk().charged() >= first.len() && budget.used() >= first.len(),
                "a long packet kept is not paid from the sandbox's budget"
            );
            // With the first kept, the budget has no room for the second
            // long one: it is dropped, and the short one after it comes.
            let second = fcx.recv(agent.end()).await?;
            assert_eq!(second, short[..]);
            let third = fcx.recv(agent.end()).await?;
            assert_eq!(third, short[..]);
            assert!(budget.used() <= budget.limit());
            drop((first, second, third));
            Ok(())
        }))
        .unwrap();
    }

    #[test]
    fn failed_handshake_watch_refuses_without_delivering_an_attachment() {
        static FAILURES: AtomicUsize = AtomicUsize::new(0);
        let ops = ListenOps {
            epoll_ctl: |epoll, op, fd, events, token| {
                if op == libc::EPOLL_CTL_MOD {
                    FAILURES.fetch_add(1, Ordering::SeqCst);
                    Err(io::Error::from_raw_os_error(libc::ENOMEM))
                } else {
                    epoll_ctl(epoll, op, fd, events, token)
                }
            },
            accept4,
        };
        let (attacher, mut attachments) = attachments();
        let listening = listen_with_ops(socket("handshake-watch"), attacher.clone(), ops).unwrap();
        let client = Client::hello(&listening.path, "agent");
        let response = client.recv();
        assert!(matches!(
            relay::decode(&response),
            Ok(Message::Refuse(reason)) if reason.starts_with("cannot watch connection:")
        ));
        assert!(client.recv().is_empty(), "the connection must close");
        assert_eq!(FAILURES.load(Ordering::SeqCst), 1);
        assert!(listening.shared.conns.lock().is_empty());
        assert!(attacher.reserve("agent").is_ok(), "name must be released");
        block_on(run(Seed::from_u64(0), move |fcx| async move {
            let budget = Budget::unlimited();
            let mut next = std::pin::pin!(attachments.next(&fcx, &budget));
            poll_fn(|cx| {
                assert!(
                    next.as_mut().poll(cx).is_pending(),
                    "no attachment delivered"
                );
                Poll::Ready(())
            })
            .await;
            Ok(())
        }))
        .unwrap();
    }

    #[test]
    fn failed_watch_removal_keeps_writability_registered() {
        static MODS: AtomicUsize = AtomicUsize::new(0);
        let ops = ListenOps {
            epoll_ctl: |epoll, op, fd, events, token| {
                // Handshake, enable EPOLLOUT, then fail disabling it once.
                if op == libc::EPOLL_CTL_MOD && MODS.fetch_add(1, Ordering::SeqCst) == 2 {
                    Err(io::Error::from_raw_os_error(libc::ENOMEM))
                } else {
                    epoll_ctl(epoll, op, fd, events, token)
                }
            },
            accept4,
        };
        let (attacher, mut attachments) = attachments();
        let listening = listen_with_ops(socket("watch-removal"), attacher, ops).unwrap();
        let client = Client::hello(&listening.path, "agent");
        assert_eq!(client.recv(), [relay::ACCEPT]);
        let shared = listening.shared.clone();
        block_on(run(Seed::from_u64(0), move |fcx| async move {
            let _agent = attachments.get(&fcx, "agent", &Budget::unlimited()).await?;
            let slot = shared.conns.lock().get(&2).unwrap().clone();
            let mut out = slot.out.lock();
            slot.watch_out(&mut out, &shared, true).unwrap();
            slot.flush(&mut out, &shared);
            assert!(out.want_out);
            assert!(!out.closed);
            assert_eq!(MODS.load(Ordering::SeqCst), 3);
            slot.watch_out(&mut out, &shared, false).unwrap();
            assert!(!out.want_out);
            assert_eq!(MODS.load(Ordering::SeqCst), 4);
            Ok(())
        }))
        .unwrap();
    }

    /// The budget nodes and links the run's world holds, read from the
    /// task being polled.
    fn held(fcx: &Cx) -> (usize, usize) {
        fcx.run
            .lend
            .borrow(|env| {
                let view = env.view();
                (view.nodes().count(), view.links().count())
            })
            .expect("read in a task of the run")
    }

    /// A sandbox that attaches and detaches leaves nothing in the world:
    /// once world code has read what it sent and dropped its end, the
    /// node that paid for its attachment is retired and its link is gone,
    /// so a world whose sandboxes come and go does not fill its arenas.
    #[test]
    fn sandboxes_that_attach_and_detach_again_and_again_leave_no_nodes_or_links() {
        const ROUNDS: usize = 40;
        let (attacher, mut attachments) = attachments();
        let listening = listen(socket("again"), attacher).unwrap();
        let path = listening.path.clone();
        let (taken_tx, taken_rx) = mpsc::channel();
        let world = std::thread::spawn(move || {
            block_on(run(Seed::from_u64(0), move |fcx| async move {
                let before = held(&fcx);
                for _ in 0..ROUNDS {
                    let budget = Budget::new(1 << 20);
                    let mut agent = attachments.get(&fcx, "agent", &budget).await?;
                    taken_tx.send(()).unwrap();
                    assert_eq!(fcx.recv(agent.end()).await?, [7][..]);
                    assert_eq!(fcx.recv(agent.end()).await, Err(RecvError::Closed));
                    drop(agent);
                }
                fcx.sleep(Duration::from_millis(1)).await?;
                assert_eq!(
                    held(&fcx),
                    before,
                    "attachments that came and went left nodes or links behind"
                );
                Ok(())
            }))
        });
        for _ in 0..ROUNDS {
            // The last sandbox's name is free once its socket has closed.
            let deadline = std::time::Instant::now() + TIMEOUT;
            let client = loop {
                let client = Client::hello(&path, "agent");
                if client.recv() == [relay::ACCEPT] {
                    break client;
                }
                assert!(
                    std::time::Instant::now() < deadline,
                    "the name stayed taken"
                );
                std::thread::sleep(Duration::from_millis(1));
            };
            taken_rx.recv_timeout(TIMEOUT).unwrap();
            unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], &[7]], false).unwrap();
            drop(client);
        }
        world.join().unwrap().unwrap();
    }

    /// A connection full of packets too long for a block, none of which
    /// the budget can copy out, hands the thread back after a turn's
    /// packets: each is dropped and counted as it is read, a read stops at
    /// the bound with more left in the connection, and the reads after it
    /// go on until every packet sent is counted.
    #[test]
    fn a_read_takes_at_most_a_turn_of_packets_dropped_ones_included() {
        let (attacher, _attachments) = attachments();
        let listening = listen(socket("unpaid-turn"), attacher).unwrap();
        let (mut link, client) = socket_link(&listening);
        unix::raise_buffers(client.0.as_raw_fd());
        unix::raise_buffers(link.slot.fd.as_raw_fd());
        // One block and a byte: the block is paid for, and nothing more.
        link.pay_from(&Budget::new(PACKET_SLOT + 1));
        let long = vec![0x45; PACKET_SLOT];
        let mut sent = 0u64;
        while unix::send_parts(client.0.as_raw_fd(), &[&[relay::PACKET], &long], true).is_ok() {
            sent += 1;
        }
        assert!(
            sent > TURN as u64,
            "the connection holds no more than a turn's packets: {sent}"
        );
        let lane = Lane::default();
        assert_eq!(link.read_into(&lane, Waker::noop()), Stop::Turn);
        assert!(lane.is_empty(), "no packet could be paid for");
        let first = link.unpaid;
        assert!(
            first > 0 && first <= TURN as u64,
            "one read dropped {first} packets"
        );
        let mut reads = 1;
        while link.read_into(&lane, Waker::noop()) == Stop::Turn {
            reads += 1;
        }
        assert!(reads > 1, "the rest waited for the next read");
        assert_eq!(link.unpaid, sent, "every packet sent was counted");
    }
}

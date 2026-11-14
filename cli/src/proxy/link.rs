//! The world's socket as a link [`End`]: the link between attach's own
//! TCP/IP stack and the world.
//!
//! `tun` moves packets between a device and the socket. A proxy type has
//! no device: the packets come from the SDK's userspace stack, which takes
//! an `End`. [`Link::spawn`] starts a task that carries packets between the
//! socket and one end of a pair, and returns the other end for the stack.
//! Each `packet` message from the world is one packet out of that end, and
//! each packet sent into it goes to the world as one `packet` message.
//!
//! Reading never waits on its own: when the socket has nothing, tokio is
//! asked to wake the task once it is readable, and the readiness is
//! cleared only after a read said `WouldBlock`, so no wake-up is lost.
//! Writing never waits either: when the socket is full, packets wait in a
//! queue, in order, and a task writes them out as the world makes room.
//! Unlike `tun`, nothing is dropped on a full socket while the queue has
//! room. A dropped packet costs the stack a retransmit, which is a stall
//! of a second or more, and the queue cannot grow far: each connection
//! has at most 256 KiB in flight.

use std::io;
use std::os::fd::{AsRawFd, OwnedFd};
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};

use fictionet::relay::{self, PacketQueue, unix};
use fictionet::stdlib::network::ports;
use fictionet::{Cx, End, Packet};
use tokio::io::unix::AsyncFd;
use tokio::sync::Notify;

use crate::world;

/// Packets waiting for room in the socket may take this many bytes, each
/// counting its buffer and its record, with the queue's places, as the
/// world's own queue does. Past it, packets are dropped.
const QUEUE_BUDGET: usize = 32 << 20;

/// The world's socket, before [`Link::spawn`] gives the stack its end.
pub(crate) struct Link {
    shared: Arc<Shared>,
    buf: Vec<u8>,
}

/// What the link, its writer task and attach's main loop share.
pub(crate) struct Shared {
    fd: AsyncFd<OwnedFd>,
    queue: Mutex<PacketQueue>,
    /// Wakes the writer task when packets are queued.
    queued: Notify,
    /// The world closed the connection, or it failed.
    closed: AtomicBool,
    /// Why, for attach's last message.
    why: Mutex<Option<String>>,
    dropped: AtomicU64,
}

impl Link {
    /// Takes the socket after the handshake. Must be called inside the
    /// tokio runtime; starts the writer task there.
    pub(crate) fn new(sock: OwnedFd) -> io::Result<Link> {
        let shared = Arc::new(Shared {
            // SAFETY: the owned descriptor stays open with a stable number until deregistration.
            fd: unsafe { AsyncFd::register(sock)? },
            queue: Mutex::new(PacketQueue::new(Some(QUEUE_BUDGET))),
            queued: Notify::new(),
            closed: AtomicBool::new(false),
            why: Mutex::new(None),
            dropped: AtomicU64::new(0),
        });
        tokio::spawn(write_queued(shared.clone()));
        Ok(Link {
            shared,
            buf: vec![0u8; relay::MAX_MESSAGE + 1],
        })
    }

    pub(crate) fn shared(&self) -> Arc<Shared> {
        self.shared.clone()
    }

    /// Starts a task in `fcx`'s region that carries packets between the
    /// socket and one end of a new pair, and returns the other end. The
    /// task stops when the socket closes, when the returned end is
    /// dropped, or when the region is cancelled.
    pub(crate) fn spawn(self, fcx: &Cx) -> End {
        let (outer, inner) = fictionet::pair();
        fcx.spawn(move |fcx| carry(fcx, self, inner));
        outer
    }

    /// The next packet from the world, or `None` once the socket is closed.
    fn poll_recv(&mut self, cx: &mut Context<'_>) -> Poll<Option<Packet>> {
        let shared = &self.shared;
        loop {
            if shared.closed.load(Ordering::SeqCst) {
                return Poll::Ready(None);
            }
            let mut guard = match shared.fd.poll_read_ready(cx) {
                Poll::Ready(Ok(g)) => g,
                Poll::Ready(Err(e)) => {
                    shared.close(Some(format!("waiting to read from the world: {e}")));
                    return Poll::Ready(None);
                }
                Poll::Pending => return Poll::Pending,
            };
            match unix::recv(shared.fd.get_ref().as_raw_fd(), &mut self.buf, true) {
                Ok(0) => {
                    shared.close(None);
                    return Poll::Ready(None);
                }
                Ok(n) => match world::world_packet(&self.buf[..n]) {
                    Ok(p) => return Poll::Ready(Some(Packet::new(p.to_vec()))),
                    Err(why) => {
                        shared.close(Some(why));
                        return Poll::Ready(None);
                    }
                },
                // Nothing to read: clear the readiness, and poll again so
                // tokio registers this task's waker.
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => guard.clear_ready(),
                Err(e) if e.kind() == io::ErrorKind::ConnectionReset => {
                    shared.close(None);
                    return Poll::Ready(None);
                }
                Err(e) => {
                    shared.close(Some(format!("reading from the world: {e}")));
                    return Poll::Ready(None);
                }
            }
        }
    }
}

/// Carries packets between the world's socket and `end` until either
/// closes, or `fcx`'s region is cancelled.
async fn carry(fcx: Cx, mut link: Link, mut end: End) -> fictionet::Result {
    std::future::poll_fn(|cx| {
        // What the stack sent goes out first; a send never waits.
        loop {
            match Future::poll(Pin::new(&mut fcx.recv(&mut end)), cx) {
                Poll::Ready(Ok(packet)) => link.shared.send(packet),
                Poll::Ready(Err(_)) => return Poll::Ready(()),
                Poll::Pending => break,
            }
        }
        for _ in 0..ports::BUDGET {
            match link.poll_recv(cx) {
                Poll::Ready(Some(packet)) => end.send(packet),
                Poll::Ready(None) => return Poll::Ready(()),
                Poll::Pending => return Poll::Pending,
            }
        }
        // A run of packets from the world: give the thread back to the
        // stack's tasks, and come back for the rest.
        cx.waker().wake_by_ref();
        Poll::Pending
    })
    .await;
    Ok(())
}

impl Shared {
    fn close(&self, why: Option<String>) {
        if !self.closed.swap(true, Ordering::SeqCst)
            && let Some(why) = why
        {
            *self.why.lock().unwrap() = Some(why);
        }
        // Wake the writer, so it ends too.
        self.queued.notify_one();
    }

    fn write_error(&self, error: io::Error) {
        // A write can observe the peer closing before the reader sees EOF.
        let why = match error.kind() {
            io::ErrorKind::BrokenPipe | io::ErrorKind::ConnectionReset => None,
            _ => Some(format!("sending to the world: {error}")),
        };
        self.close(why);
    }

    /// Why the link closed, if it closed on an error rather than the
    /// world closing the connection.
    pub(crate) fn error(&self) -> Option<String> {
        self.why.lock().unwrap().clone()
    }

    /// Packets dropped because the queue was full.
    pub(crate) fn dropped(&self) -> u64 {
        self.dropped.load(Ordering::Relaxed)
    }

    fn send(&self, packet: Packet) {
        if self.closed.load(Ordering::Relaxed) {
            return;
        }
        let mut q = self.queue.lock().unwrap();
        if q.is_empty() {
            match send_one(self.fd.get_ref().as_raw_fd(), &packet) {
                Ok(true) => return,
                Ok(false) => {}
                Err(e) => {
                    drop(q);
                    self.write_error(e);
                    return;
                }
            }
        }
        if q.try_push(packet).is_err() {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return;
        }
        drop(q);
        self.queued.notify_one();
    }
}

/// Sends one packet without waiting. `Ok(false)`: the socket is full.
fn send_one(fd: std::os::fd::RawFd, packet: &Packet) -> io::Result<bool> {
    match unix::send_parts(fd, &[&[relay::PACKET], packet], true) {
        Ok(()) => Ok(true),
        Err(e)
            if e.kind() == io::ErrorKind::WouldBlock || e.raw_os_error() == Some(libc::ENOBUFS) =>
        {
            Ok(false)
        }
        Err(e) => Err(e),
    }
}

/// Writes queued packets out, in order, as the socket makes room.
async fn write_queued(shared: Arc<Shared>) {
    loop {
        shared.queued.notified().await;
        loop {
            if shared.closed.load(Ordering::SeqCst) {
                return;
            }
            let mut guard = match shared.fd.writable().await {
                Ok(g) => g,
                Err(e) => {
                    shared.close(Some(format!("waiting to write to the world: {e}")));
                    return;
                }
            };
            let mut q = shared.queue.lock().unwrap();
            let mut full = false;
            while let Some(packet) = q.front() {
                match send_one(shared.fd.get_ref().as_raw_fd(), packet) {
                    Ok(true) => {
                        q.pop().expect("front was there");
                    }
                    Ok(false) => {
                        full = true;
                        break;
                    }
                    Err(e) => {
                        drop(q);
                        shared.write_error(e);
                        return;
                    }
                }
            }
            if !full {
                break;
            }
            drop(q);
            // Wait for the next time the socket says it has room.
            guard.clear_ready();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::relay::{Hello, Message};
    use std::os::fd::FromRawFd;

    fn pair() -> (OwnedFd, OwnedFd) {
        let mut fds = [-1; 2];
        // SAFETY: fds has space for both descriptors, owned from here.
        unsafe {
            assert_eq!(
                libc::socketpair(libc::AF_UNIX, libc::SOCK_SEQPACKET, 0, fds.as_mut_ptr()),
                0
            );
            (OwnedFd::from_raw_fd(fds[0]), OwnedFd::from_raw_fd(fds[1]))
        }
    }

    #[tokio::test]
    async fn closed_world_is_clean_when_a_send_observes_it_first() {
        let (socket, peer) = pair();
        unix::set_nonblocking(socket.as_raw_fd(), true).unwrap();
        let link = Link::new(socket).unwrap();
        drop(peer);
        link.shared.send(Packet::new(vec![1]));
        assert!(link.shared.closed.load(Ordering::SeqCst));
        assert_eq!(link.shared.error(), None);
    }

    #[tokio::test]
    async fn packet_phase_validation_matches_the_device_driver() {
        let mut cases = vec![
            (Message::Packet(&[]).encode(), None),
            (Message::Packet(&[1, 2, 3]).encode(), None),
            (vec![relay::PACKET; relay::MAX_MESSAGE], None),
            (
                vec![relay::PACKET; relay::MAX_MESSAGE + 1],
                Some("the world sent a message longer than 65,536 bytes".to_owned()),
            ),
            (
                vec![99, 1, 2, 3],
                Some("the world sent a bad message: unknown message kind 99; closing".to_owned()),
            ),
            (
                vec![relay::ACCEPT, 1],
                Some("the world sent a bad message: malformed message body; closing".to_owned()),
            ),
        ];
        for message in [
            vec![5, 0, 0, 0, 1, b'{', b'}'],
            vec![6, 0, 0, 0, 1, 2, b'{', b'}'],
        ] {
            let kind = message[0];
            cases.push((
                message,
                Some(format!(
                    "the world sent a bad message: unknown message kind {kind}; closing"
                )),
            ));
        }
        for message in [
            Message::Hello(Hello {
                version: relay::VERSION,
                mtu: 1500,
                kind: "tun".into(),
                name: "test".into(),
            }),
            Message::Accept,
            Message::Refuse("no".into()),
        ] {
            cases.push((
                message.encode(),
                Some(format!("the world sent {message:?} after accept; closing")),
            ));
        }
        crate::proxy::run_world(fictionet::Seed::from_u64(0), |fcx| async move {
            for (message, expected_error) in cases {
                let (sock, peer) = pair();
                unix::raise_buffers(peer.as_raw_fd());
                unix::set_nonblocking(sock.as_raw_fd(), true).unwrap();
                unix::send(peer.as_raw_fd(), &message, false).unwrap();
                let mut buf = vec![0; relay::MAX_MESSAGE + 1];
                let mut received = None;
                let result = world::read_packets(sock.as_raw_fd(), &mut buf, Some(1), |p| {
                    received = Some(p.to_vec());
                    Ok(())
                });
                let error = match result {
                    Ok(true) => None,
                    Err(world::Failure::Error(why)) => Some(why),
                    _ => panic!("packet-phase validation must not report EOF or refusal"),
                };
                assert_eq!(error, expected_error);
                if error.is_none() {
                    assert_eq!(received.as_deref(), Some(&message[1..]));
                } else {
                    assert!(received.is_none());
                }

                unix::send(peer.as_raw_fd(), &message, false).unwrap();
                let link = Link::new(sock).unwrap();
                let shared = link.shared();
                let mut end = link.spawn(&fcx);
                let result = fcx.recv(&mut end).await;
                match result {
                    Ok(packet) => assert_eq!(Some(packet.to_vec()), received),
                    Err(e) => {
                        assert_eq!(e, fictionet::RecvError::Closed);
                        assert!(expected_error.is_some());
                    }
                }
                assert_eq!(shared.error(), expected_error);
                drop(end);
                shared.close(None);
            }
            Ok(())
        })
        .await
        .unwrap();
    }
}

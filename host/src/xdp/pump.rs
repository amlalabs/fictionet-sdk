//! The packet backend that runs an [`XdpSocket`] for a world.
//!
//! Its thread waits in `poll(2)` on the socket and on a wake datagram. The
//! world's transmit queue wakes it through the datagram, by way of the
//! waker it registers when the queue is empty. Statistics are read once a
//! second. While a frame or flush waits on transmit completions, which
//! `poll` does not signal, it polls every millisecond instead.

use std::io;
use std::os::fd::AsFd;
use std::os::unix::net::UnixDatagram;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Waker};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use fictionet::{Error, Result};

use super::{XdpSocket, XskStatistics};
use crate::raw::{DeviceStats, Driver, RawAttachment};

const STATISTICS_PERIOD: Duration = Duration::from_secs(1);
const COMPLETION_POLL: Duration = Duration::from_millis(1);

/// Runs an [`XdpSocket`] on its own thread and gives the world its
/// attachment. Keep it outside `fictionet::run`.
///
/// The thread stops when the world drops its attachment, on
/// [`Self::shutdown`], or on an error, which it records through the
/// attachment's driver so the world's next receive or send reports it.
/// Stopping drops the socket, which takes the XDP program off the
/// interface; frames still queued are discarded.
pub struct Pump {
    shared: Arc<Shared>,
    thread: Option<JoinHandle<Result>>,
}

impl Pump {
    /// Starts the pump thread and returns the world's attachment, with the
    /// interface's MAC address and the socket's loss counters.
    pub fn attach(socket: XdpSocket) -> io::Result<(Self, RawAttachment)> {
        let device = DeviceStats::default();
        let (attachment, mut driver) =
            RawAttachment::driven(socket.attached().mac, Some(device.clone()));
        let (wake, woken) = wake_pair()?;
        let shared = Arc::new(Shared {
            stop: AtomicBool::new(false),
            wake,
            statistics: Mutex::new(None),
            device,
        });
        let thread_shared = shared.clone();
        let thread = std::thread::Builder::new()
            .name("af-xdp".into())
            .spawn(move || {
                let run = std::panic::AssertUnwindSafe(|| {
                    run(socket, &mut driver, &thread_shared, &woken)
                });
                let result = std::panic::catch_unwind(run)
                    .unwrap_or_else(|_| Err(Error::msg("the AF_XDP pump thread panicked")));
                if let Err(error) = &result {
                    driver.fail(error.clone());
                }
                // Dropping the driver after the failure is recorded lets
                // the world's waiters see it.
                drop(driver);
                result
            })?;
        Ok((
            Self {
                shared,
                thread: Some(thread),
            },
            attachment,
        ))
    }

    /// The socket's loss counters as last read, once a second.
    pub fn statistics(&self) -> Option<XskStatistics> {
        *self.shared.statistics.lock().unwrap()
    }

    /// Stops the thread, detaches the program, and reports the error that
    /// stopped the pump, if one did.
    pub fn shutdown(mut self) -> Result {
        self.stop_and_join()
    }

    fn stop_and_join(&mut self) -> Result {
        self.shared.stop.store(true, Ordering::Release);
        std::task::Wake::wake_by_ref(&self.shared.wake);
        match self.thread.take() {
            Some(thread) => thread
                .join()
                .map_err(|_| Error::msg("the AF_XDP pump thread panicked"))?,
            None => Ok(()),
        }
    }
}

impl Drop for Pump {
    fn drop(&mut self) {
        let _ = self.stop_and_join();
    }
}

/// Wakes the pump thread: one datagram on a nonblocking socket pair. A
/// full pair means a wake is already pending, so a failed send is fine.
struct Wake(UnixDatagram);

impl std::task::Wake for Wake {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        let _ = self.0.send(&[1]);
    }
}

/// A wake handle and the socket the pump thread polls for it.
fn wake_pair() -> io::Result<(Arc<Wake>, UnixDatagram)> {
    let (sender, receiver) = UnixDatagram::pair()?;
    sender.set_nonblocking(true)?;
    receiver.set_nonblocking(true)?;
    Ok((Arc::new(Wake(sender)), receiver))
}

/// What the pump thread shares with its owner.
struct Shared {
    stop: AtomicBool,
    wake: Arc<Wake>,
    statistics: Mutex<Option<XskStatistics>>,
    device: DeviceStats,
}

/// Runs until `stop`, the world's side closes, or an error. The socket is
/// dropped on return, which takes the program off the interface.
fn run(
    mut socket: XdpSocket,
    driver: &mut Driver,
    shared: &Shared,
    woken: &UnixDatagram,
) -> Result {
    let waker = Waker::from(shared.wake.clone());
    let mut cx = Context::from_waker(&waker);
    let mut next_read = Instant::now();
    while !shared.stop.load(Ordering::Acquire) {
        let step = socket.datapath.step(driver, &mut cx)?;
        if step.closed {
            break;
        }
        if step.kick {
            socket.kick()?;
        }
        let now = Instant::now();
        if now >= next_read {
            let statistics = socket.statistics()?;
            shared.device.record_rx_dropped(
                statistics
                    .rx_lost()
                    .saturating_add(socket.datapath.discarded()),
            );
            *shared.statistics.lock().unwrap() = Some(statistics);
            next_read = now + STATISTICS_PERIOD;
        }
        let timeout = if step.more_rx {
            Duration::ZERO
        } else if step.kick || step.awaiting_completion {
            COMPLETION_POLL
        } else {
            next_read.saturating_duration_since(now)
        };
        socket.wait(woken.as_fd(), timeout)?;
        // Drain before the next step, so a wake that lands after it stays
        // readable for the next wait.
        let mut buffer = [0u8; 16];
        while woken.recv(&mut buffer).is_ok() {}
    }
    Ok(())
}

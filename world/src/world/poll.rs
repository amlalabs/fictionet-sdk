//! The real loop's wait: an `epoll` instance watching an `eventfd` that
//! device sides ring. Linux only, as the listener is; the lab and the
//! browser never wait here.

use std::io;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::sync::Arc;
use std::time::Duration;

/// The token the bell's `eventfd` is registered under.
const BELL: u64 = 0;

/// Waits for a ring or a timeout.
pub(super) struct Poller {
    epoll: OwnedFd,
    bell: Ringer,
}

/// Rings a [`Poller`]: one end of its `eventfd`, shared.
#[derive(Clone)]
pub(super) struct Ringer(Arc<OwnedFd>);

/// `timeout` in whole milliseconds, rounded up, so a wait never ends
/// before the deadline and turns early for nothing. Past what `epoll`
/// takes, the wait ends early and the loop simply waits again.
fn millis(timeout: Duration) -> libc::c_int {
    let millis = timeout.as_nanos().div_ceil(1_000_000);
    libc::c_int::try_from(millis).unwrap_or(libc::c_int::MAX)
}

/// A system call's result, with -1 turned into the last OS error.
fn cvt(result: libc::c_int) -> io::Result<libc::c_int> {
    if result == -1 {
        Err(io::Error::last_os_error())
    } else {
        Ok(result)
    }
}

impl Poller {
    pub(super) fn new() -> io::Result<Poller> {
        // SAFETY: epoll_create1 takes a flag and returns a new descriptor,
        // checked before it is owned.
        let epoll = unsafe { OwnedFd::from_raw_fd(cvt(libc::epoll_create1(libc::EPOLL_CLOEXEC))?) };
        // SAFETY: eventfd takes a count and flags and returns a new
        // descriptor, checked before it is owned.
        let bell = unsafe {
            OwnedFd::from_raw_fd(cvt(libc::eventfd(
                0,
                libc::EFD_NONBLOCK | libc::EFD_CLOEXEC,
            ))?)
        };
        let mut event = libc::epoll_event {
            events: libc::EPOLLIN as u32,
            u64: BELL,
        };
        // SAFETY: both descriptors are open and owned here, and `event` is
        // a live, initialized struct the kernel only reads.
        cvt(unsafe {
            libc::epoll_ctl(
                epoll.as_raw_fd(),
                libc::EPOLL_CTL_ADD,
                bell.as_raw_fd(),
                &mut event,
            )
        })?;
        Ok(Poller {
            epoll,
            bell: Ringer(Arc::new(bell)),
        })
    }

    pub(super) fn ringer(&self) -> Ringer {
        self.bell.clone()
    }

    /// Waits until the bell rings or `timeout` passes, or for a ring alone
    /// with no timeout, then clears the rings it saw. A ring before the
    /// wait makes it return at once: the `eventfd` stays readable until
    /// it is cleared.
    pub(super) fn wait(&self, timeout: Option<Duration>) -> io::Result<()> {
        let millis = timeout.map_or(-1, millis);
        let mut events = [libc::epoll_event { events: 0, u64: 0 }; 1];
        // SAFETY: `events` is a live buffer of one entry, and maxevents
        // says one, so the kernel writes only inside it.
        let ready =
            unsafe { libc::epoll_wait(self.epoll.as_raw_fd(), events.as_mut_ptr(), 1, millis) };
        if ready == -1 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                return Ok(());
            }
            return Err(error);
        }
        if ready > 0 {
            self.bell.clear();
        }
        Ok(())
    }
}

impl Ringer {
    pub(super) fn ring(&self) {
        let one: u64 = 1;
        // SAFETY: the descriptor is open while this handle lives, and the
        // kernel reads exactly the eight bytes of `one`. A full counter
        // (EAGAIN) means a ring is already waiting, which is all a ring
        // is for, so the result is not needed.
        unsafe { libc::write(self.0.as_raw_fd(), (&raw const one).cast(), 8) };
    }

    /// Reads the counter back to zero, so the next wait waits.
    fn clear(&self) {
        let mut count: u64 = 0;
        // SAFETY: the descriptor is open while this handle lives, and the
        // kernel writes at most the eight bytes of `count`. Nothing to read
        // (EAGAIN) means there was no ring, which is fine.
        unsafe { libc::read(self.0.as_raw_fd(), (&raw mut count).cast(), 8) };
    }
}

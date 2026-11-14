//! Plain data: values that hold no charge. This is the one list of
//! primitive and standard types for both [`Audit`] and [`Fork`].

use crate::budget::{Refusals, Starved, Waiter};
use crate::wake::{ChildWake, StackWake, Visit, Visits, WakeTarget};
use crate::{Audit, Fork, Held};

/// Values that hold no charge and that a fork copies: an audit finds
/// nothing in them, and a fork is a clone.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {
        $(impl Audit for $ty {
            fn audit(&self, _: &mut Held) {}
        }
        impl Fork for $ty {
            fn fork(&self) -> $ty {
                Clone::clone(self)
            }
        })*
    };
}

/// Values that hold no charge and whose fork is not a clone. A `String`
/// and a `PathBuf` have room beyond their length, which a clone drops, so
/// their forks are written below. The rest have no fork: an unsized
/// string, which no fork can return by value, and types that are there to
/// be shared, across threads or with a budget, so that a clone would be
/// another handle to the same thing.
macro_rules! holds_nothing {
    ($($ty:ty),* $(,)?) => {
        $(impl Audit for $ty {
            fn audit(&self, _: &mut Held) {}
        })*
    };
}

plain!(
    (),
    bool,
    char,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    f32,
    f64,
    std::num::NonZeroU8,
    std::num::NonZeroU16,
    std::num::NonZeroU32,
    std::num::NonZeroU64,
    std::num::NonZeroUsize,
    std::cmp::Ordering,
    std::convert::Infallible,
    std::time::Duration,
    std::time::Instant,
    std::time::SystemTime,
    std::net::IpAddr,
    std::net::Ipv4Addr,
    std::net::Ipv6Addr,
    std::net::SocketAddr,
    std::net::SocketAddrV4,
    std::net::SocketAddrV6,
    std::any::TypeId,
    std::panic::Location<'static>,
    Refusals,
    Starved,
);

// In the browser (wasm32-unknown-unknown) the standard clocks panic, so
// code there reads web-time's, which are their own types on that target.
#[cfg(all(target_family = "wasm", target_os = "unknown"))]
plain!(web_time::Instant, web_time::SystemTime);

holds_nothing!(
    String,
    std::path::PathBuf,
    str,
    std::sync::atomic::AtomicBool,
    std::sync::atomic::AtomicU8,
    std::sync::atomic::AtomicU16,
    std::sync::atomic::AtomicU32,
    std::sync::atomic::AtomicU64,
    std::sync::atomic::AtomicUsize,
    std::sync::atomic::AtomicI64,
    std::task::Waker,
    Waiter,
    WakeTarget,
    StackWake,
    ChildWake,
    Visit,
    Visits,
);

/// A string forks into storage with the original's capacity.
impl Fork for String {
    fn fork(&self) -> String {
        let mut forked = String::with_capacity(self.capacity());
        forked.push_str(self);
        forked
    }
}

/// A path forks into storage with the original's capacity.
impl Fork for std::path::PathBuf {
    fn fork(&self) -> std::path::PathBuf {
        let mut forked = std::path::PathBuf::with_capacity(self.capacity());
        forked.as_mut_os_string().push(self.as_os_str());
        forked
    }
}

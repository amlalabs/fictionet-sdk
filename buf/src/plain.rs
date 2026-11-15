//! Plain data: the primitive and standard types whose [`Fork`] is a copy.

use crate::Fork;

/// Values whose fork is a clone.
macro_rules! plain {
    ($($ty:ty),* $(,)?) => {
        $(impl Fork for $ty {
            fn fork(&self) -> $ty {
                Clone::clone(self)
            }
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
);

// In the browser (wasm32-unknown-unknown) the standard clocks panic, so
// code there reads web-time's, which are their own types on that target.
#[cfg(all(target_family = "wasm", target_os = "unknown"))]
plain!(web_time::Instant, web_time::SystemTime);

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

//! Typed memory for a borrowed network, declared once for the largest
//! limits: [`net_storage!`](crate::net_storage).

/// Declares module `$name` with the typed memory of a
/// [`BorrowedNet`](crate::BorrowedNet) for the limits `$max`, a constant
/// [`Limits`](crate::Limits) of the module the macro is called in:
///
/// - `$name::Buffers`: every octet, run and queue entry, with no borrow in
///   its type, so it can live in a `static` and serve one network after
///   another.
/// - `$name::Rows<'a>`: the rows of both tables, a few words each, made
///   afresh for each network, since a row borrows its buffers for the
///   network's life.
/// - `$name::LAYOUT`: the length of each arena.
///
/// `rows.storage(&mut buffers)` gives the arenas `Builder::build_in` takes. A
/// network may hold fewer sockets than `$max`, chosen at run time; every
/// arena is checked before any is written. Limits with no layout are a
/// compile error. The macro makes no `static` and takes no exclusive
/// borrow of one: the program's startup hands the buffers over.
///
/// ```
/// use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource};
/// use fictionet_net::{Limits, Net, Config, net_storage};
/// # use fictionet_net::LinkSources;
/// # use fictionet_net::phy::{Loopback, Medium};
/// # use fictionet_net::time::Instant;
/// # use fictionet_net::wire::HardwareAddress;
///
/// // At module level: the module the macro declares sees `MAX` there.
/// const MAX: Limits = Limits::new().tcp(2, 2048, 2048);
/// net_storage!(ram, MAX);
///
/// # fn main() {
/// # let mut device = Loopback::new(Medium::Ip);
/// # let config = || Config::new(
/// #     HardwareAddress::Ip,
/// #     IsnKey::new([1; 32]),
/// #     PortSource::new([2; 32]),
/// #     LinkSources { nd: NdSource::new([3; 32]), dad: DadSource::new([4; 32]) },
/// #     Ipv4IdKey::new([6; 32]),
/// # );
/// let mut buffers = ram::Buffers::new();
/// for run in 0..2 {
///     // Fresh rows each time; the same buffers.
///     let mut rows = ram::Rows::new();
///     let limits = Limits::new().tcp(1 + run, 2048, 2048);
///     let net = Net::builder(config()).limits(limits).build_in(rows.storage(&mut buffers), &mut device, Instant::ZERO);
///     assert!(net.is_ok());
/// }
/// # }
/// ```
#[macro_export]
macro_rules! net_storage {
    ($vis:vis $name:ident, $max:expr) => {
        /// Typed memory for a network's sockets, declared by
        /// `net_storage!`.
        $vis mod $name {
            use super::*;

            /// The length of each arena.
            pub const LAYOUT: $crate::memory::SocketLayout = match ($max).layout() {
                ::core::result::Result::Ok(layout) => layout,
                ::core::result::Result::Err(_) => {
                    ::core::panic!("net_storage!: no memory size can be computed for these limits")
                }
            };

            /// The octets, runs and queue entries of a network's sockets:
            /// no borrow in the type.
            pub struct Buffers {
                tcp_entries: [$crate::memory::TcpEntry; LAYOUT.tcp_entries],
                tcp_bytes: [u8; LAYOUT.tcp_bytes],
                tcp_runs: [$crate::memory::TcpRun; LAYOUT.tcp_runs],
                tcp_owed: [$crate::memory::TcpOwed; LAYOUT.tcp_owed],
                udp_entries: [$crate::memory::UdpEntry; LAYOUT.udp_entries],
                udp_meta: [$crate::memory::UdpMeta; LAYOUT.udp_meta],
                udp_bytes: [u8; LAYOUT.udp_bytes],
            }

            impl Buffers {
                /// The buffers, empty.
                #[must_use]
                pub const fn new() -> Self {
                    Self {
                        tcp_entries: [$crate::memory::TcpEntry::EMPTY; LAYOUT.tcp_entries],
                        tcp_bytes: [0; LAYOUT.tcp_bytes],
                        tcp_runs: [$crate::memory::TcpRun::EMPTY; LAYOUT.tcp_runs],
                        tcp_owed: [$crate::memory::NO_RESET; LAYOUT.tcp_owed],
                        udp_entries: [$crate::memory::UdpEntry::EMPTY; LAYOUT.udp_entries],
                        udp_meta: [$crate::memory::UdpMeta::EMPTY; LAYOUT.udp_meta],
                        udp_bytes: [0; LAYOUT.udp_bytes],
                    }
                }
            }

            impl ::core::default::Default for Buffers {
                fn default() -> Self {
                    Self::new()
                }
            }

            /// The rows of a network's sockets: made afresh for each
            /// network.
            pub struct Rows<'a> {
                tcp: [$crate::memory::TcpRow<'a>; LAYOUT.tcp_rows],
                udp: [$crate::memory::UdpRow<'a>; LAYOUT.udp_rows],
            }

            impl<'a> Rows<'a> {
                /// The rows, empty.
                #[must_use]
                pub const fn new() -> Self {
                    Self {
                        tcp: [const { $crate::memory::tcp_row() }; LAYOUT.tcp_rows],
                        udp: [const { $crate::memory::udp_row() }; LAYOUT.udp_rows],
                    }
                }

                /// These rows on `buffers`: the arenas of one network.
                pub fn storage(&'a mut self, buffers: &'a mut Buffers) -> $crate::memory::SocketArenas<'a> {
                    $crate::memory::SocketArenas {
                        tcp_rows: &mut self.tcp,
                        tcp_entries: &mut buffers.tcp_entries,
                        tcp_bytes: &mut buffers.tcp_bytes,
                        tcp_runs: &mut buffers.tcp_runs,
                        tcp_owed: &mut buffers.tcp_owed,
                        udp_rows: &mut self.udp,
                        udp_entries: &mut buffers.udp_entries,
                        udp_meta: &mut buffers.udp_meta,
                        udp_bytes: &mut buffers.udp_bytes,
                    }
                }
            }

            impl ::core::default::Default for Rows<'_> {
                fn default() -> Self {
                    Self::new()
                }
            }
        }
    };
}

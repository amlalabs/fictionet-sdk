//! The set's memory as the TCP host's: the caller's one slice of
//! [`SocketStorage`], where a TCP slot is a place for a row and the other
//! slots hold the set's other sockets.

use fictionet_core::layer::{Places, Rows};
use fictionet_layer_tcp::{Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Tcp};

use super::{RunTable, Seat};
use crate::iface::SocketStorage;
use crate::socket::Socket;
use crate::storage::ManagedSlice;

/// A row of the set's host: one TCP socket's two buffers and two run
/// tables.
pub type Row<'a> = Conn<ManagedSlice<'a, u8>, RunTable>;

/// The host's rows in the set's storage. Only a seated row is the host's
/// ([`Rows::row`]); [`Places::place`] and [`Places::take`], which the host
/// calls from `seat` and `unseat`, put a row into a TCP slot and take it
/// out. `end` is one past the highest place a row was ever seated in, so
/// a scan of the rows skips the slots after it, which hold none.
pub struct SocketRows<'a> {
    pub(crate) storage: ManagedSlice<'a, SocketStorage<'a>>,
    end: usize,
}

impl<'a> SocketRows<'a> {
    pub(crate) const fn new(storage: ManagedSlice<'a, SocketStorage<'a>>) -> Self {
        Self { storage, end: 0 }
    }
}

impl<'a> Rows<Row<'a>> for SocketRows<'a> {
    #[inline]
    fn count(&self) -> usize {
        self.end
    }
    #[inline]
    fn row(&self, at: usize) -> Option<&Row<'a>> {
        match self.storage.as_ref().get(at) {
            Some(SocketStorage {
                socket:
                    Some(Socket::Tcp(super::Socket {
                        seat: Seat::Seated(row, _),
                    })),
            }) => Some(row),
            _ => None,
        }
    }
    #[inline]
    fn row_mut(&mut self, at: usize) -> Option<&mut Row<'a>> {
        match self.storage.as_mut().get_mut(at) {
            Some(SocketStorage {
                socket:
                    Some(Socket::Tcp(super::Socket {
                        seat: Seat::Seated(row, _),
                    })),
            }) => Some(row),
            _ => None,
        }
    }
}

impl<'a> Places<Row<'a>> for SocketRows<'a> {
    /// Puts `row` into the TCP slot at `at`, which must hold no row.
    fn place(&mut self, at: usize, row: Row<'a>) -> Result<(), Row<'a>> {
        match self.storage.as_mut().get_mut(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => {
                s.put_row(row, true)?;
                if at >= self.end {
                    self.end = at.saturating_add(1);
                }
                Ok(())
            }
            _ => Err(row),
        }
    }

    /// Takes the seated row out of the TCP slot at `at`.
    fn take(&mut self, at: usize) -> Option<Row<'a>> {
        match self.storage.as_mut().get_mut(at) {
            Some(SocketStorage {
                socket: Some(Socket::Tcp(s)),
            }) => s.take_row(true),
            _ => None,
        }
    }
}

/// The TCP layer's memory in a socket set: the set's storage, and a fixed
/// ring of resets.
pub struct TcpArena<'a>(core::marker::PhantomData<&'a ()>);

impl<'a> Memory for TcpArena<'a> {
    type Buffer = ManagedSlice<'a, u8>;
    type Runs = RunTable;
    type Rows = SocketRows<'a>;
    type Owed = [Owed; RESETS];
}

/// The set's TCP host.
pub type Host<'a> = Tcp<TcpArena<'a>>;

/// The configuration the set's host is made with: no rows asked for, as
/// every row is seated after (`Tcp::seat`), and the default ring of
/// resets.
///
/// Each socket brings buffers of its own size, so a row need not fit
/// `row_fits(&row, &layout(&CONFIG))`: a receive buffer over 65,535 octets
/// has a window scale the layout's does not. Such a row runs, but it is
/// outside what the top theorem covers until the spec takes rows of
/// several sizes in one host.
pub const CONFIG: Config = Config {
    connections: 0,
    receive_bytes: 0,
    send_bytes: 0,
    runs: 0,
    early_runs: 0,
    resets: RESETS,
};

/// A host made by `Tcp::new` on `storage`, with the ISN key `key`. No row
/// is seated in it.
#[allow(clippy::unreachable)]
pub fn host_on<'a>(storage: ManagedSlice<'a, SocketStorage<'a>>, key: [u8; 32]) -> Host<'a> {
    let arenas = Arenas {
        rows: SocketRows::new(storage),
        owed: [NO_RESET; RESETS],
    };
    match Tcp::new(&CONFIG, arenas, key) {
        Some(host) => host,
        None => unreachable!("CONFIG asks for no row and the default ring"),
    }
}

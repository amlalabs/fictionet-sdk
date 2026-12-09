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

/// The storage laws of `SocketRows`, clause by clause
/// (`crate::storage::laws`): each harness checks one clause of
/// `RowsLawful` or `PlacesLawful` on `SLOTS` slots of every kind and any
/// count `place` and `take` reach on them (`each_socket_rows`), for every
/// index (`each_index`), with the other index read and the rows' octets
/// symbolic.
#[cfg(kani)]
mod kani_proofs {
    use core::mem::ManuallyDrop;

    use fictionet_core::layer::{Places, Rows};

    use super::super::{Seat, Settings, Shell, Socket as TcpSocket};
    use super::{Row, RunTable, SocketRows};
    use crate::iface::SocketStorage;
    use crate::socket::Socket;
    use crate::storage::ManagedSlice;
    use crate::storage::laws::{
        Whole, places_empty_take_keeps, places_place_into_empty_reads_back,
        places_refused_place_keeps, places_take_was_there, rows_empty_write_back_keeps,
        rows_none_from_count, rows_row_mut_reads_row, rows_write_back_reads_back, shape,
    };

    /// Places in the set's storage.
    const SLOTS: usize = 2;

    /// What a slot shows the rows and places: its kind (none, a TCP socket
    /// with its row kept, seated or none, a UDP socket, another), where its
    /// row is, and a UDP row's port.
    fn slot(s: &SocketStorage<'_>) -> (u8, usize, u16) {
        match &s.socket {
            None => (0, 0, 0),
            Some(Socket::Tcp(socket)) => match &socket.seat {
                Seat::Kept(row, _) => (1, core::ptr::from_ref(row).addr(), 0),
                Seat::Seated(row, _) => (2, core::ptr::from_ref(row).addr(), 0),
                Seat::Vacant(_) => (3, 0, 0),
            },
            Some(Socket::Udp(socket)) => {
                (4, core::ptr::from_ref(&socket.row).addr(), socket.row.port)
            }
            Some(_) => (5, 0, 0),
        }
    }

    impl Whole for SocketRows<'_> {
        type Was = (usize, (usize, usize, [(u8, usize, u16); SLOTS]));
        fn keep(&self) -> Self::Was {
            (self.count(), shape(self.storage.as_ref(), slot, (0, 0, 0)))
        }
    }

    /// A TCP row has no field to read from here.
    const fn no_key(_: &Row<'_>) {}

    /// The buffers one slot's socket may take.
    struct Bufs {
        rx: [u8; 1],
        tx: [u8; 1],
    }

    impl Bufs {
        const NEW: Self = Self {
            rx: [0; 1],
            tx: [0; 1],
        };
    }

    /// A run table of no places.
    #[cfg(feature = "alloc")]
    fn no_runs() -> RunTable {
        RunTable::new()
    }

    /// A run table of empty places.
    #[cfg(not(feature = "alloc"))]
    fn no_runs() -> RunTable {
        core::array::from_fn(|_| fictionet_layer_tcp::Run::EMPTY)
    }

    /// A CLOSED row on `rx` and `tx`, holding symbolic octets.
    fn any_row<'a>(rx: &'a mut [u8; 1], tx: &'a mut [u8; 1]) -> Row<'a> {
        *rx = kani::any();
        *tx = kani::any();
        fictionet_layer_tcp::Conn::closed(
            ManagedSlice::from(&mut rx[..]),
            ManagedSlice::from(&mut tx[..]),
            no_runs(),
            no_runs(),
        )
    }

    /// A shell with nothing asked.
    const fn shell() -> Shell {
        Shell::new(Settings::NEW, 1, 1)
    }

    /// The kinds of slot `SocketRows` tells apart: one holding no TCP
    /// socket (it reads every such slot alike, `_` in each match, so an
    /// empty one stands for all), and a TCP socket with its row kept in
    /// it, with no row, or with its row seated.
    const KINDS: u8 = 4;
    /// The kind of a slot whose row is seated.
    const SEATED: u8 = 3;

    /// A slot of kind `kind`.
    fn slot_of(kind: u8, bufs: &mut Bufs) -> SocketStorage<'_> {
        let seat = match kind {
            0 => return SocketStorage::EMPTY,
            1 => Seat::Kept(any_row(&mut bufs.rx, &mut bufs.tx), shell()),
            2 => Seat::Vacant(shell()),
            _ => Seat::Seated(any_row(&mut bufs.rx, &mut bufs.tx), shell()),
        };
        SocketStorage {
            socket: Some(Socket::Tcp(TcpSocket { seat })),
        }
    }

    /// Runs `$body` with `$at` bound to each place of the slots, then to
    /// two places past them. A call `SocketRows` gets for a place past its
    /// slots reads none and changes nothing whichever it is (`get` and
    /// `get_mut` give none), so the two stand for every such index. The
    /// index of `row_mut`, `place` and `take` is walked: a symbolic one
    /// makes Kani's formula larger than memory (over 45 GB) with slots of
    /// 1,808 octets. An index only read stays symbolic.
    macro_rules! each_index {
        ($at:ident => $body:block) => {
            for $at in [0, 1, SLOTS, usize::MAX] {
                $body
            }
        };
    }

    /// Runs `$body` with `$rows` bound to `SocketRows` over `SLOTS` slots,
    /// for every kind of each slot and every count `SocketRows::new`,
    /// `place` and `take` reach on them: past every seated slot (a place
    /// raises it past the slot) and at most the slots (it is raised only
    /// past a slot that is there), the count symbolic. The kinds are walked
    /// rather than left symbolic: a symbolic kind merges the slots' states
    /// into one formula larger than memory, and the walk covers the same
    /// states. The slots are never dropped: a slot's drop glue covers every
    /// kind of socket, and Kani cannot bound the loops of the kinds never
    /// made.
    macro_rules! each_socket_rows {
        ($rows:ident => $body:block) => {
            for k0 in 0..KINDS {
                for k1 in 0..KINDS {
                    let end: usize = kani::any_where(|end: &usize| {
                        *end <= SLOTS && (k0 != SEATED || *end >= 1) && (k1 != SEATED || *end >= 2)
                    });
                    let mut b0 = Bufs::NEW;
                    let mut b1 = Bufs::NEW;
                    let mut storage =
                        ManuallyDrop::new([slot_of(k0, &mut b0), slot_of(k1, &mut b1)]);
                    #[allow(unused_mut, reason = "some clauses only read the rows")]
                    let mut $rows = SocketRows {
                        storage: ManagedSlice::from(&mut storage[..]),
                        end,
                    };
                    $body
                }
            }
        };
    }

    #[kani::proof]
    fn socket_rows_slots2_rows_row_mut_reads_row() {
        each_index!(at => {
            each_socket_rows!(rows => {
                rows_row_mut_reads_row(&mut rows, at);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_rows_write_back_reads_back() {
        each_index!(at => {
            each_socket_rows!(rows => {
                let mut rx = [0u8; 1];
                let mut tx = [0u8; 1];
                let new = any_row(&mut rx, &mut tx);
                rows_write_back_reads_back(&mut rows, at, kani::any(), new, no_key);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_rows_none_from_count() {
        each_socket_rows!(rows => {
            rows_none_from_count(&rows, kani::any());
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_rows_empty_write_back_keeps() {
        each_index!(at => {
            each_socket_rows!(rows => {
                rows_empty_write_back_keeps(&mut rows, at);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_places_place_into_empty_reads_back() {
        each_index!(at => {
            each_socket_rows!(rows => {
                let mut rx = [0u8; 1];
                let mut tx = [0u8; 1];
                let row = any_row(&mut rx, &mut tx);
                places_place_into_empty_reads_back(&mut rows, at, kani::any(), row, no_key);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_places_refused_place_keeps() {
        each_index!(at => {
            each_socket_rows!(rows => {
                let mut rx = [0u8; 1];
                let mut tx = [0u8; 1];
                let row = any_row(&mut rx, &mut tx);
                places_refused_place_keeps(&mut rows, at, row);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_places_take_was_there() {
        each_index!(at => {
            each_socket_rows!(rows => {
                places_take_was_there(&mut rows, at, kani::any(), no_key);
            });
        });
    }

    #[kani::proof]
    fn socket_rows_slots2_places_empty_take_keeps() {
        each_index!(at => {
            each_socket_rows!(rows => {
                places_empty_take_keeps(&mut rows, at);
            });
        });
    }
}

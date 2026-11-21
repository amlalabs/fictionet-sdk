//! A connection record and the lists threaded through the records.
//!
//! Every record lives in the caller's pool. What finds a record (the index
//! of `index.rs`), what wakes it (the timer table of `timers.rs`) and the
//! records with something for IP or for the application (`Fifo`) are links
//! inside the records themselves, so none of them holds memory of its own
//! that grows with the number of connections, and each step on them touches
//! a fixed number of records.
//!
//! Clones of types with an `Option` field are written as copies: a derived
//! clone would call `Option`'s, which Aeneas leaves as an axiom.

use fictionet_core::net::Address;
use fictionet_core::pool::Pool;

use crate::Mptcp;

/// RFC 9293 section 3.9.1.1: an address and a port, one end of a
/// connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Socket {
    /// The address.
    pub address: Address,
    /// The port.
    pub port: u16,
}

impl Socket {
    /// The same socket.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        (self.port == other.port) & self.address.same(&other.address)
    }
}

/// RFC 9293 sections 3.3.1 and 3.9.1.1: a connection's two sockets.
#[derive(Clone, Copy, Debug)]
pub struct SocketPair {
    /// This host's socket.
    pub local: Socket,
    /// The peer's socket.
    pub remote: Socket,
}

impl SocketPair {
    /// The same pair.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        self.local.same(&other.local) & self.remote.same(&other.remote)
    }
}

/// Written out, as `Binding`'s is.
impl PartialEq for SocketPair {
    fn eq(&self, other: &Self) -> bool {
        self.same(other)
    }
}

impl Eq for SocketPair {}

/// RFC 9293 section 3.9.1.1: what a passive OPEN listens on. The local
/// address may be left open (any of this host's addresses), and so may the
/// remote socket; the local port may not.
#[derive(Debug)]
pub struct Listening {
    /// The local address, or `None` for any.
    pub address: Option<Address>,
    /// The local port.
    pub port: u16,
    /// The only remote socket this record answers, or `None` for any.
    pub remote: Option<Socket>,
}

impl Clone for Listening {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Listening {}

/// Written out: a derived one would call `Option`'s, which Aeneas leaves
/// as an axiom.
impl PartialEq for Listening {
    fn eq(&self, other: &Self) -> bool {
        self.same(other)
    }
}

impl Eq for Listening {}

/// Whether two optional addresses are the same.
const fn same_address(a: &Option<Address>, b: &Option<Address>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.same(y),
        (None, None) => true,
        _ => false,
    }
}

/// Whether two optional sockets are the same.
const fn same_socket(a: &Option<Socket>, b: &Option<Socket>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x.same(y),
        (None, None) => true,
        _ => false,
    }
}

impl Listening {
    /// The same listening endpoint.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        (self.port == other.port)
            & same_address(&self.address, &other.address)
            & same_socket(&self.remote, &other.remote)
    }
}

/// What finds a record: a connection by its socket pair, or a record in
/// LISTEN by what it listens on (RFC 9293 section 3.10.7: a segment goes
/// to the TCB of its socket pair, else to a LISTEN record that takes it).
#[derive(Debug)]
pub enum Key {
    /// A connection past LISTEN.
    Pair(SocketPair),
    /// A record in LISTEN.
    Listen(Listening),
}

impl Clone for Key {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Key {}

/// The two neighbours of a record in one doubly linked list.
#[derive(Debug)]
pub struct Links<H> {
    /// The record before, or `None` at the head.
    pub prev: Option<H>,
    /// The record after, or `None` at the tail.
    pub next: Option<H>,
}

impl<H: Copy> Clone for Links<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy> Copy for Links<H> {}

impl<H> Links<H> {
    /// In no list.
    #[must_use]
    pub const fn unlinked() -> Self {
        Self {
            prev: None,
            next: None,
        }
    }
}

/// Where a record sits in the timer table (`timers::Wheel`).
#[derive(Debug)]
pub struct Timer<H> {
    /// The deadline, in milliseconds.
    pub at: u64,
    /// The list it is in: level times 64 plus slot.
    pub place: usize,
    /// Its neighbours in that list.
    pub links: Links<H>,
}

impl<H: Copy> Clone for Timer<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy> Copy for Timer<H> {}

/// Where a record is in what it has told above of its connection being
/// open (`Event::Opened`) and closed (`Event::Closed`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Told {
    /// The connection has not finished its handshake.
    Waiting,
    /// It finished its handshake; `Opened` is still to be told.
    Due,
    /// `Opened` was told; octets ready and room to write are told as they
    /// grow.
    Open,
    /// `Closed` was told: nothing more is.
    Closed,
}

/// Which segments carry the MPTCP options given from above
/// (`Row::mptcp_down`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cover {
    /// The next segment the connection sends: a SEND with no octets gave
    /// them.
    Next,
    /// Every segment with SYN, until the handshake is over: an OPEN gave
    /// them ("[, options]", RFC 9293 section 3.9.1.1).
    Syn,
    /// Every segment that carries the octet at this sequence number, the
    /// first of the SEND that gave them, until it is acknowledged.
    Octet(u64),
}

/// One connection record: the connection engine `C`, the key that finds
/// it, and its place in each of the host's lists. `H` is the pool's
/// handle, which names a record for its whole life and nothing after.
#[derive(Debug)]
pub struct Row<C, H> {
    /// The connection.
    pub(super) engine: C,
    /// What finds it, while it is in the index.
    pub(super) key: Key,
    /// RFC 9293 section 3.10.7.4: a connection a passive OPEN made returns
    /// to LISTEN on a reset in SYN-RECEIVED. What it listened on.
    pub(super) origin: Option<Listening>,
    /// Whether the record is in the index under `key`.
    pub(super) indexed: bool,
    /// Its neighbours under `key` in the index.
    pub(super) chain: Links<H>,
    /// Whether the record is in the index of paths (connections only).
    pub(super) on_path: bool,
    /// Its neighbours under its path in the index of paths.
    pub(super) path: Links<H>,
    /// Its neighbours in the list of all records.
    pub(super) all: Links<H>,
    /// Its place in the timer table. The place may be earlier than the
    /// connection's deadline, never later: a deadline that moves later
    /// leaves the place as it is, and is checked when the place comes.
    pub(super) timer: Option<Timer<H>>,
    /// The connection's deadline, as last read.
    pub(super) deadline: Option<u64>,
    /// Whether it is in the list of records with requests for IP.
    pub(super) sending: bool,
    /// The record after it in that list.
    pub(super) next_sending: Option<H>,
    /// Whether it is in the list of records with notices for the
    /// application.
    pub(super) telling: bool,
    /// The record after it in that list.
    pub(super) next_telling: Option<H>,
    /// The connection is closed: no segment reaches it any more, and the
    /// record stays only until what it holds is taken.
    pub(super) retired: bool,
    /// What it has told of the connection being open and closed.
    pub(super) told: Told,
    /// The octets ready to read it last told, lowered as RECEIVE takes
    /// them: `Readable` is told when the count rises above it.
    pub(super) ready_told: u64,
    /// The room to write it last told, lowered as SEND fills it:
    /// `Writable` is told when the room grows above it.
    pub(super) room_told: u64,
    /// The MPTCP options of a segment it took, not yet told above.
    pub(super) mptcp_up: Mptcp,
    /// The MPTCP options an OPEN or a SEND gave, for the segments `cover`
    /// names.
    pub(super) mptcp_down: Mptcp,
    /// Which segments carry `mptcp_down`.
    pub(super) cover: Cover,
}

impl<C, H> Row<C, H> {
    /// A record for `engine` under `key`, in no list yet.
    pub const fn new(engine: C, key: Key, origin: Option<Listening>) -> Self {
        Self {
            engine,
            key,
            origin,
            indexed: false,
            chain: Links::unlinked(),
            on_path: false,
            path: Links::unlinked(),
            all: Links::unlinked(),
            timer: None,
            deadline: None,
            sending: false,
            next_sending: None,
            telling: false,
            next_telling: None,
            retired: false,
            told: Told::Waiting,
            ready_told: 0,
            room_told: 0,
            mptcp_up: Mptcp::empty(),
            mptcp_down: Mptcp::empty(),
            cover: Cover::Next,
        }
    }
}

/// Which of a record's two first-in, first-out lists.
#[derive(Clone, Copy, Debug)]
pub enum Line {
    /// Records with requests for IP.
    Sending,
    /// Records with notices for the application.
    Telling,
}

/// A first-in, first-out list of records, each at most once, threaded
/// through the records (`Row::next_sending`, `Row::next_telling`).
#[derive(Debug)]
pub struct Fifo<H> {
    line: Line,
    head: Option<H>,
    tail: Option<H>,
}

impl<H: Copy> Clone for Fifo<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy> Copy for Fifo<H> {}

impl<H: Copy> Fifo<H> {
    /// An empty list.
    #[must_use]
    pub const fn new(line: Line) -> Self {
        Self {
            line,
            head: None,
            tail: None,
        }
    }

    /// Whether the list is empty.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.head.is_none()
    }

    /// The first record.
    #[must_use]
    pub const fn head(&self) -> Option<H> {
        self.head
    }

    /// Adds `id` at the tail unless it is in the list already.
    pub fn push<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let line = self.line;
        match rows.get_mut(&id) {
            Some(row) => {
                let queued = match line {
                    Line::Sending => row.sending,
                    Line::Telling => row.telling,
                };
                if queued {
                    return;
                }
                match line {
                    Line::Sending => {
                        row.sending = true;
                        row.next_sending = None;
                    }
                    Line::Telling => {
                        row.telling = true;
                        row.next_telling = None;
                    }
                }
            }
            None => return,
        }
        let tail = self.tail;
        if let Some(last) = tail {
            if let Some(row) = rows.get_mut(&last) {
                match line {
                    Line::Sending => row.next_sending = Some(id),
                    Line::Telling => row.next_telling = Some(id),
                }
            }
        } else {
            self.head = Some(id);
        }
        self.tail = Some(id);
    }

    /// Takes the first record off the list.
    pub fn pop<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P) -> Option<H> {
        let line = self.line;
        let Some(first) = self.head else {
            return None;
        };
        let after = match rows.get_mut(&first) {
            Some(row) => match line {
                Line::Sending => {
                    row.sending = false;
                    row.next_sending.take()
                }
                Line::Telling => {
                    row.telling = false;
                    row.next_telling.take()
                }
            },
            None => None,
        };
        self.head = after;
        if after.is_none() {
            self.tail = None;
        }
        Some(first)
    }

    /// Empties the list. The records keep stale links, which `push`
    /// overwrites.
    pub const fn clear(&mut self) {
        self.head = None;
        self.tail = None;
    }
}

/// A doubly linked list of every record, so the host can find them all
/// when it forgets everything (RFC 9293 section 3.4.3).
#[derive(Debug)]
pub struct All<H> {
    head: Option<H>,
    count: usize,
}

impl<H: Copy> Clone for All<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Copy> Copy for All<H> {}

impl<H: Copy> All<H> {
    /// No records.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            head: None,
            count: 0,
        }
    }

    /// How many records there are.
    #[must_use]
    pub const fn count(&self) -> usize {
        self.count
    }

    /// The first record.
    #[must_use]
    pub const fn head(&self) -> Option<H> {
        self.head
    }

    /// Adds `id` at the head.
    pub fn link<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let head = self.head;
        if let Some(row) = rows.get_mut(&id) {
            row.all = Links {
                prev: None,
                next: head,
            };
        } else {
            return;
        }
        if let Some(first) = head {
            if let Some(row) = rows.get_mut(&first) {
                row.all.prev = Some(id);
            }
        }
        self.head = Some(id);
        self.count += 1;
    }

    /// Takes `id` out of the list.
    pub fn unlink<C, P: Pool<Row<C, H>, Handle = H>>(&mut self, rows: &mut P, id: H) {
        let links = match rows.get_mut(&id) {
            Some(row) => {
                let links = row.all;
                row.all = Links::unlinked();
                links
            }
            None => return,
        };
        match links.prev {
            Some(before) => {
                if let Some(row) = rows.get_mut(&before) {
                    row.all.next = links.next;
                }
            }
            None => self.head = links.next,
        }
        if let Some(after) = links.next {
            if let Some(row) = rows.get_mut(&after) {
                row.all.prev = links.prev;
            }
        }
        if self.count > 0 {
            self.count -= 1;
        }
    }
}

impl<H: Copy> Default for All<H> {
    fn default() -> Self {
        Self::new()
    }
}

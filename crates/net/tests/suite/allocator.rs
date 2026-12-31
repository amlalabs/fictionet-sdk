//! A network on an allocator of the program: where its memory comes from,
//! and what a refusal leaves behind.

use std::alloc::{AllocError, Allocator, Global, Layout};
use std::cell::{Cell, RefCell};
use std::ptr::NonNull;
use std::rc::Rc;

use fictionet_net::address::HardwareAddress;
use fictionet_net::error::BuildError;
use fictionet_net::phy::{Device, Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Builder, Net, OwnedNet, Secrets};

/// Grants `room` requests, then refuses, and holds every block to the
/// layout it was made with.
pub struct Ledger {
    room: Cell<usize>,
    pub granted: Cell<usize>,
    asked: Cell<usize>,
    before_refusal: Cell<Option<usize>>,
    tables_stay: Cell<bool>,
    live: RefCell<Vec<(NonNull<u8>, Layout)>>,
}

impl Ledger {
    pub const fn new(room: usize) -> Self {
        Self {
            room: Cell::new(room),
            granted: Cell::new(0),
            asked: Cell::new(0),
            before_refusal: Cell::new(None),
            tables_stay: Cell::new(false),
            live: RefCell::new(Vec::new()),
        }
    }

    pub fn live(&self) -> usize {
        self.live.borrow().len()
    }

    /// The octets of the blocks that are live.
    pub fn octets(&self) -> usize {
        let live = self.live.borrow();
        live.iter().map(|(_, layout)| layout.size()).sum()
    }

    /// How many requests there were, the refused ones too.
    pub const fn asked(&self) -> usize {
        self.asked.get()
    }

    /// Grants `more` requests from now on, then refuses.
    pub fn grant(&self, more: usize) {
        self.room.set(self.granted.get().saturating_add(more));
    }

    /// Refuses to make a block larger from now on: a table with sockets has no
    /// more places.
    pub fn keep_tables(&self) {
        self.tables_stay.set(true);
    }

    /// Grants `more` requests from now on, refuses one, then grants again.
    pub fn refuse_one_after(&self, more: usize) {
        self.before_refusal.set(Some(more));
    }
}

// SAFETY: the blocks are the global allocator's.
#[allow(unsafe_code)]
unsafe impl Allocator for Ledger {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        assert_ne!(layout.size(), 0, "nothing is asked for no octets");
        self.asked.set(self.asked.get() + 1);
        let before = self.before_refusal.take();
        if self.granted.get() == self.room.get() || before == Some(0) {
            return Err(AllocError);
        }
        self.before_refusal.set(before.map(|more| more - 1));
        self.granted.set(self.granted.get() + 1);
        let block = Global.allocate(layout)?;
        self.live.borrow_mut().push((block.cast(), layout));
        Ok(block)
    }

    unsafe fn grow(
        &self,
        first: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if self.tables_stay.get() {
            return Err(AllocError);
        }
        let block = self.allocate(new)?;
        // SAFETY: both blocks are live and apart, and `new` is no smaller. The
        // old one came from this allocator with the layout `old`.
        unsafe {
            block
                .cast::<u8>()
                .copy_from_nonoverlapping(first, old.size());
            self.deallocate(first, old);
        }
        Ok(block)
    }

    unsafe fn deallocate(&self, first: NonNull<u8>, layout: Layout) {
        let at = self
            .live
            .borrow()
            .iter()
            .position(|&block| block == (first, layout))
            .expect("a live block, with the layout it was made with");
        self.live.borrow_mut().swap_remove(at);
        // SAFETY: the block is the global allocator's, of this layout.
        unsafe { Global.deallocate(first, layout) };
    }
}

/// How many blocks the network of [`builder`] is made of: the tables of the
/// rows, the entries and the resets owed; the link's two tables of neighbors,
/// its notices, its own addresses, the IPv6 destinations and the frames owed;
/// and IP's reassembly, its places for messages, their octets, the places for
/// datagrams, and the two tables each of routes and of path MTUs. A row has
/// none yet.
const BLOCKS: usize = 5 + 6 + 8;

pub const fn builder() -> Builder {
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .udp_capacity(2)
}

/// A network whose tables have no more places: it has the sockets of its
/// capacities, and no more.
pub type FullNet = OwnedNet<Rc<Ledger>>;

/// The network of `builder`, whose tables stay as they are after this.
pub fn build_full<D: Device>(builder: Builder, device: &mut D) -> FullNet {
    let ledger = Rc::new(Ledger::new(usize::MAX));
    let net = builder
        .allocator(Rc::clone(&ledger))
        .build(device, Instant::ZERO)
        .expect("a network");
    ledger.keep_tables();
    net
}

#[test]
fn every_block_comes_from_the_allocator_and_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let mut device = Loopback::new(Medium::Ip);
    let net = builder()
        .allocator(&ledger)
        .build(&mut device, Instant::ZERO)
        .expect("a network");
    assert_eq!(ledger.live(), BLOCKS);
    let copy = net.clone();
    assert_eq!(ledger.live(), 2 * BLOCKS);
    drop(net);
    drop(copy);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_refusal_at_any_request_gives_everything_back() {
    for room in 0..BLOCKS {
        let ledger = Ledger::new(room);
        let mut device = Loopback::new(Medium::Ip);
        let refused = builder()
            .allocator(&ledger)
            .build(&mut device, Instant::ZERO);
        assert_eq!(refused.err(), Some(BuildError::Allocation), "after {room}");
        assert_eq!((ledger.granted.get(), ledger.live()), (room, 0));
    }
    let ledger = Ledger::new(BLOCKS);
    let mut device = Loopback::new(Medium::Ip);
    let net = builder()
        .allocator(&ledger)
        .build(&mut device, Instant::ZERO);
    assert!(net.is_ok());
}

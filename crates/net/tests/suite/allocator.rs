//! A network on an allocator of the program: where its memory comes from,
//! and what a refusal leaves behind.

use std::alloc::{AllocError, Allocator, Global, Layout};
use std::cell::{Cell, RefCell};
use std::ptr::NonNull;

use fictionet_net::address::HardwareAddress;
use fictionet_net::error::BuildError;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::time::Instant;
use fictionet_net::{Builder, Limits, Net, Secrets};

/// Grants `room` requests, then refuses, and holds every block to the
/// layout it was made with.
pub struct Ledger {
    room: Cell<usize>,
    pub granted: Cell<usize>,
    before_refusal: Cell<Option<usize>>,
    live: RefCell<Vec<(NonNull<u8>, Layout)>>,
}

impl Ledger {
    pub const fn new(room: usize) -> Self {
        Self {
            room: Cell::new(room),
            granted: Cell::new(0),
            before_refusal: Cell::new(None),
            live: RefCell::new(Vec::new()),
        }
    }

    pub fn live(&self) -> usize {
        self.live.borrow().len()
    }

    /// Grants `more` requests from now on, then refuses.
    pub fn grant(&self, more: usize) {
        self.room.set(self.granted.get().saturating_add(more));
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

/// How many blocks the network of [`builder`] is made of: three TCP rows of
/// five, two UDP rows of four, the tables of the rows, the entries and the
/// resets owed, the link's two tables of neighbours and its notices, and IP's
/// reassembly, its places for messages and their octets.
const BLOCKS: usize = 3 * 5 + 2 * 4 + 5 + 3 + 3;

pub const fn builder() -> Builder {
    let limits = Limits::new().tcp_sockets(3).udp_sockets(2);
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    Net::builder(HardwareAddress::Ip, secrets, limits)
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

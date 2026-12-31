//! Shared test fixtures for `fictionet-net` integration tests: a zero-allocation
//! Ethernet pipe (`FixedPipe`) and DHCPv4 / DNS server builders.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

pub mod fixed_pipe {
    use std::cell::RefCell;
    use std::rc::Rc;

    use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
    use fictionet_net::time::Instant;

    const FRAME_CAP: usize = 1536;
    const RING_CAP: usize = 32;

    struct FixedRing {
        frames: [[u8; FRAME_CAP]; RING_CAP],
        lens: [usize; RING_CAP],
        head: usize,
        len: usize,
    }

    impl FixedRing {
        fn new_shared() -> Rc<RefCell<Self>> {
            Rc::new(RefCell::new(Self {
                frames: [[0u8; FRAME_CAP]; RING_CAP],
                lens: [0usize; RING_CAP],
                head: 0,
                len: 0,
            }))
        }

        fn push(&mut self, data: &[u8]) {
            assert!(self.len < RING_CAP, "test frame ring overflow");
            assert!(data.len() <= FRAME_CAP, "frame exceeds test buffer");
            let slot = (self.head + self.len) % RING_CAP;
            self.frames[slot][..data.len()].copy_from_slice(data);
            self.lens[slot] = data.len();
            self.len += 1;
        }

        fn pop_into(&mut self, out: &mut [u8; FRAME_CAP]) -> Option<usize> {
            if self.len == 0 {
                return None;
            }
            let slot = self.head;
            let n = self.lens[slot];
            out[..n].copy_from_slice(&self.frames[slot][..n]);
            self.head = (self.head + 1) % RING_CAP;
            self.len -= 1;
            Some(n)
        }
    }

    pub struct FixedPipe {
        rx: Rc<RefCell<FixedRing>>,
        tx: Rc<RefCell<FixedRing>>,
        /// The frame lent: one received, copied out of the ring, or one to
        /// send, copied into the ring by `send`.
        scratch: [u8; FRAME_CAP],
        tx_len: usize,
    }

    impl FixedPipe {
        pub fn pair() -> (Self, Self) {
            let a_to_b = FixedRing::new_shared();
            let b_to_a = FixedRing::new_shared();
            let a = Self {
                rx: Rc::clone(&b_to_a),
                tx: Rc::clone(&a_to_b),
                scratch: [0u8; FRAME_CAP],
                tx_len: 0,
            };
            let b = Self {
                rx: a_to_b,
                tx: b_to_a,
                scratch: [0u8; FRAME_CAP],
                tx_len: 0,
            };
            (a, b)
        }
    }

    impl Device for FixedPipe {
        fn receive(&mut self, _: Instant) -> Option<&[u8]> {
            let n = self.rx.borrow_mut().pop_into(&mut self.scratch)?;
            Some(&self.scratch[..n])
        }

        fn release(&mut self) {}

        fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
            let buf = &mut self.scratch[..len];
            buf.fill(0);
            self.tx_len = len;
            Some(buf)
        }

        fn send(&mut self) {
            self.tx.borrow_mut().push(&self.scratch[..self.tx_len]);
        }

        fn capabilities(&self) -> DeviceCapabilities {
            DeviceCapabilities {
                medium: Medium::Ethernet,
                max_transmission_unit: 1514,
                ..DeviceCapabilities::default()
            }
        }
    }
}

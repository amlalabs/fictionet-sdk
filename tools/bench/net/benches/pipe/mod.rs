//! The link the `against`, `phases` and `workloads` benches run over: two
//! queues of frames, one each way, with storage given back and used again,
//! so a warm link allocates nothing. Each stack gets the device its own
//! `phy` asks for: smoltcp's tokens, or Fictionet's lent frame bytes.
//!
//! `pipe!(net, capacity)` defines, in the calling module, `Link`, `Shared`,
//! `Pipe` (fields `rx`, `tx` and `medium`), `Device for Pipe`, `link()` and
//! `pipes(medium)`, and imports what they use.

macro_rules! pipe {
    (smoltcp, $capacity:expr) => {
        use std::cell::RefCell;
        use std::collections::VecDeque;
        use std::rc::Rc;

        use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
        use smoltcp::time::Instant;

        struct Link {
            queue: VecDeque<Vec<u8>>,
            spare: Vec<Vec<u8>>,
        }

        type Shared = Rc<RefCell<Link>>;

        /// One end of the link.
        pub struct Pipe {
            rx: Shared,
            tx: Shared,
            medium: Medium,
        }

        pub struct Rx(Vec<u8>, Shared);
        pub struct Tx(Shared);

        impl RxToken for Rx {
            fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
                let r = f(&self.0);
                self.1.borrow_mut().spare.push(self.0);
                r
            }
        }

        impl TxToken for Tx {
            fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
                let mut link = self.0.borrow_mut();
                let mut packet = link.spare.pop().unwrap_or_default();
                packet.clear();
                packet.resize(len, 0);
                let r = f(&mut packet);
                link.queue.push_back(packet);
                r
            }
        }

        impl Device for Pipe {
            type RxToken<'a> = Rx;
            type TxToken<'a> = Tx;
            fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
                let packet = self.rx.borrow_mut().queue.pop_front()?;
                Some((Rx(packet, self.rx.clone()), Tx(self.tx.clone())))
            }
            fn transmit(&mut self, _: Instant) -> Option<Tx> {
                Some(Tx(self.tx.clone()))
            }
            fn capabilities(&self) -> DeviceCapabilities {
                let mut caps = DeviceCapabilities::default();
                caps.medium = self.medium;
                caps.max_transmission_unit = match self.medium {
                    Medium::Ethernet => 1514,
                    _ => 1500,
                };
                caps
            }
        }

        fn link() -> Shared {
            let mut spare = Vec::with_capacity($capacity);
            for _ in 0..$capacity {
                spare.push(Vec::with_capacity(1600));
            }
            Rc::new(RefCell::new(Link {
                queue: VecDeque::with_capacity($capacity),
                spare,
            }))
        }

        /// The two ends of a link of `medium`.
        fn pipes(medium: Medium) -> (Pipe, Pipe) {
            let (x, y) = (link(), link());
            let a = Pipe {
                rx: x.clone(),
                tx: y.clone(),
                medium,
            };
            (
                a,
                Pipe {
                    rx: y,
                    tx: x,
                    medium,
                },
            )
        }
    };
    (fictionet_net, $capacity:expr) => {
        use std::cell::RefCell;
        use std::collections::VecDeque;
        use std::rc::Rc;

        use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
        use fictionet_net::time::Instant;

        struct Link {
            queue: VecDeque<Vec<u8>>,
            spare: Vec<Vec<u8>>,
        }

        type Shared = Rc<RefCell<Link>>;

        /// One end of the link. `held` is the last frame received: its
        /// storage goes back to the link when the next one comes. `out` is
        /// the storage the next frame sent is written in.
        pub struct Pipe {
            rx: Shared,
            tx: Shared,
            medium: Medium,
            held: Vec<u8>,
            out: Vec<u8>,
        }

        impl Device for Pipe {
            fn capabilities(&self) -> DeviceCapabilities {
                let mut caps = DeviceCapabilities::default();
                caps.medium = self.medium;
                caps.max_transmission_unit = match self.medium {
                    Medium::Ethernet => 1514,
                    _ => 1500,
                };
                caps
            }
            #[inline(always)]
            fn receive(&mut self, _: Instant) -> Option<&[u8]> {
                let mut link = self.rx.borrow_mut();
                let frame = link.queue.pop_front()?;
                let done = std::mem::replace(&mut self.held, frame);
                link.spare.push(done);
                drop(link);
                Some(&self.held)
            }
            #[inline(always)]
            fn release(&mut self) {}
            /// Storage shrinks to `len` without a write, and only octets it
            /// never held before are filled.
            #[inline(always)]
            fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
                if len <= self.out.len() {
                    self.out.truncate(len);
                } else {
                    self.out.resize(len, 0);
                }
                Some(&mut self.out)
            }
            #[inline(always)]
            fn send(&mut self) {
                let mut link = self.tx.borrow_mut();
                let next = link.spare.pop().unwrap_or_default();
                let frame = std::mem::replace(&mut self.out, next);
                link.queue.push_back(frame);
            }
        }

        fn link() -> Shared {
            let mut spare = Vec::with_capacity($capacity);
            for _ in 0..$capacity {
                spare.push(Vec::with_capacity(1600));
            }
            Rc::new(RefCell::new(Link {
                queue: VecDeque::with_capacity($capacity),
                spare,
            }))
        }

        /// The two ends of a link of `medium`.
        fn pipes(medium: Medium) -> (Pipe, Pipe) {
            let (x, y) = (link(), link());
            let end = |rx: Shared, tx: Shared| Pipe {
                rx,
                tx,
                medium,
                held: Vec::with_capacity(1600),
                out: Vec::with_capacity(1600),
            };
            (end(x.clone(), y.clone()), end(y, x))
        }
    };
}

pub(crate) use pipe;

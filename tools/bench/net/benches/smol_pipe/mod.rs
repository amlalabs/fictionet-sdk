//! smoltcp's end of the link of the `pipe` module: `pipe!(capacity)` defines the
//! same there, with the tokens smoltcp's `phy` asks for.

macro_rules! pipe {
    ($capacity:expr) => {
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
}

pub(crate) use pipe;

//! How much call stack it takes to make a network from C.

use std::thread;

use super::common::{Host, OK, limits, loopback};
use fictionet_c::fnet_destroy;

/// The stack of the thread below, in octets. A call that needs more ends the
/// tests.
const STACK: usize = 108 * 1024;

/// The network is made close to where it stays: its larger tables go
/// straight to the memory lent, and the rest is moved once.
#[test]
fn fnet_new_takes_little_stack() {
    let small = thread::Builder::new().stack_size(STACK);
    let made = small.spawn(|| {
        let mut host = Host::new(loopback().0, 1, &limits());
        // SAFETY: the network is live.
        assert_eq!(unsafe { fnet_destroy(&raw mut host.net) }, OK);
    });
    made.unwrap().join().unwrap();
}

//! What a transport's proc keeps charged to its own node, and the random
//! stream it lends its stack: shared by the procs of TCP connections and
//! UDP sockets.

use fictionet::Stream;
use fictionet::sync::Mutex;
use fictionet::world::{Charge, Env};
use fictionet_buf::Fork;

/// The charges a proc holds on its own node, each with its bytes. It
/// covers what the proc holds before the proc comes to hold it, and gives
/// back what the proc holds no longer. A charge is given back whole, so
/// the node may stand for up to one charge more than the proc holds.
#[derive(Default, Fork, PartialEq, Eq, Hash)]
pub(crate) struct Charges(Vec<(usize, Charge)>);

impl Charges {
    /// The bytes the charges stand for.
    pub(crate) fn bytes(&self) -> usize {
        self.0.iter().map(|(bytes, _)| bytes).sum()
    }

    /// Makes the charges stand for at least `bytes`. False when the node
    /// has no room for the rest, and the proc then waits for that room.
    pub(crate) fn cover<S, P>(&mut self, env: &mut Env<'_, S, P>, bytes: usize) -> bool {
        let more = bytes.saturating_sub(self.bytes());
        if more == 0 {
            return true;
        }
        match env.charge(more) {
            Some(charge) => {
                self.0.push((more, charge));
                true
            }
            None => false,
        }
    }

    /// Gives back charges, the last made first, while those left stand
    /// for at least `bytes`.
    pub(crate) fn release<S, P>(&mut self, env: &mut Env<'_, S, P>, bytes: usize) {
        let mut charged = self.bytes();
        while let Some(&(last, _)) = self.0.last()
            && charged - last >= bytes
        {
            let (_, charge) = self.0.pop().expect("the last charge");
            env.release(charge);
            charged -= last;
        }
    }
}

/// Each charge names its node to the basis.
impl fictionet::world::Rebase for Charges {
    fn rebase(&mut self, basis: &mut fictionet::world::Basis) {
        self.0.rebase(basis);
    }
}

/// A proc's random stream, lent to its stack for one call as the
/// [`Entropy`](fictionet::Entropy) a layer draws from. A layer draws
/// through `&self`, so the stream is behind a lock for the call, until a
/// layer's environment lends its entropy by `&mut`.
pub(crate) struct Draws<'a>(Mutex<&'a mut Stream>);

impl<'a> Draws<'a> {
    /// The stream `stream`, lent for one call.
    pub(crate) fn new(stream: &'a mut Stream) -> Draws<'a> {
        Draws(Mutex::new(stream))
    }
}

impl fictionet::Entropy for Draws<'_> {
    fn fill_random(&self, out: &mut [u8]) {
        self.0.lock().fill(out);
    }
}

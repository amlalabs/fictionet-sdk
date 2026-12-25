//! A function as a rule.

use super::{Hop, Refusal, Rule};
use crate::view::Packet;

impl<F> Rule for F
where
    F: FnMut(&mut Packet<'_>, &mut Hop) -> Result<(), Refusal>,
{
    fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
        self(packet, hop)
    }
}

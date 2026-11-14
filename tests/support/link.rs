//! A link element put between an end and a new one, in the run's fabric.

use fictionet::stdlib::network::LINK_OUTPUT;
use fictionet::stdlib::network::net::Role;
use fictionet::stdlib::world::net::WorldElem;
use fictionet::{Cx, End};

/// Puts `element` in `fcx`'s run's fabric between `inner`, in
/// [`Role::Attachment`], and a new end, in [`Role::Gateway`], and returns
/// the new end's other side, which holds at most [`LINK_OUTPUT`] each way
/// while it waits to be read. Use it where you would have used `inner`.
pub fn link(fcx: &Cx, element: impl Into<WorldElem>, inner: impl Into<End>) -> End {
    let (end, mine) = fictionet::pair_with_limit(LINK_OUTPUT);
    fictionet::fabric::add(
        fcx,
        element,
        vec![(inner.into(), Role::Attachment), (mine, Role::Gateway)],
    );
    end
}

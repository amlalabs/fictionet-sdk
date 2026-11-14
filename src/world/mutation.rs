//! [`Mutation`]: one rule of the core taken out, for the explorer to show
//! that its properties catch the core that breaks it. Only builds with the
//! `explore` feature have it.

use fictionet_buf::Fork;

/// A rule of the world core taken out, chosen at run time with
/// [`World::set_mutation`](super::World::set_mutation). The explorer runs
/// the world with each, and must find the property the rule keeps broken.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Fork)]
pub enum Mutation {
    /// Every rule kept.
    #[default]
    None,
    /// [`World::deadline`](super::World::deadline) gives the earliest wake
    /// even while a proc is ready, so a loop that waits for the deadline
    /// leaves ready work waiting.
    DeadlineIgnoresReady,
    /// Taking a proc off the ready queue leaves its queued flag set, so a
    /// later readying finds it queued and does nothing.
    KeepsQueued,
    /// A proc that arms a wake again keeps the arming number of the wake it
    /// had when its step began, so it fires before wakes at the same time
    /// armed after that one.
    KeepsArming,
    /// [`World::advance`](super::World::advance) takes a time earlier than
    /// the last step's.
    MovesBack,
    /// A cancelled proc's part is dropped without its
    /// [`cancel`](super::Step::cancel), as if it had finished.
    DropsCancelled,
    /// A proc that retires leaves the link ends it owns open.
    EndsLeftOpen,
    /// A cancelled proc's own cancel runs before its children's.
    ParentFirst,
    /// Closing an end does not ready the proc that owns it and waits there.
    CloseSkipsOwner,
    /// A wake that comes takes the wake out, and does not ready its proc.
    FireSkipsReady,
    /// Closing an end does not ready the proc that owns the other end and
    /// waits there.
    CloseSkipsPeer,
    /// A receive that finds its end empty does not note that the proc
    /// waits there. A larger break than the race the old cable model took
    /// out, where a packet sent between the receiver's look and its park
    /// was slept on: here every wait at an empty end is forgotten.
    RecvForgetsWait,
    /// A send to a queue full to its link's limit drops the packet and
    /// says it went, instead of handing it back.
    FullLinkDrops,
    /// A take from a queue does not ready the proc waiting to send to it,
    /// whose packet now fits.
    TakeSkipsSender,
    /// A take from a queue readies the proc waiting to send to it, but
    /// not the proc waiting for a take there ([`Env::wait_taken`]).
    ///
    /// [`Env::wait_taken`]: super::Env::wait_taken
    TakeSkipsTaker,
    /// A proc that ends a proc under it ends that proc's siblings too.
    CancelsSiblings,
    /// A charge counts against its own node only, and not the nodes above
    /// it.
    CountsOwnOnly,
    /// A charge, or bytes queued on a link, is let through when its own
    /// node has room, whatever room the nodes above it have.
    AdmitsOwnOnly,
    /// A refused charge leaves its bytes counted against the proc's own
    /// node.
    RefusalKeepsCount,
    /// A proc spawned into the slot of a retired proc gets the retired
    /// proc's id: the procs' arena is renumbered as each proc retires, so
    /// no generation passes zero, and every id the core holds stays good.
    ReusesIds,
    /// A proc that finishes retires, with its budget node and the nodes
    /// under it, without cancelling its children first.
    RetireLeavesChildren,
    /// A paid receive whose charge is refused takes the packet all the
    /// same, with no charge: the packet is read before there is room to
    /// keep it ([`Env::recv_paid`](super::Env::recv_paid)).
    PaidTakeDrops,
    /// A charge folded into another goes out of the tree's held charges
    /// without its bytes going to the charge that took it: the proc holds
    /// fewer bytes than the two charges did
    /// ([`Env::absorb`](super::Env::absorb)).
    FoldDropsBytes,
    /// A charge moved from one node to another stays counted against its
    /// old node and the nodes above it: a node above both counts the bytes
    /// twice ([`Room::admit`](super::Room::admit)).
    MoveCountsTwice,
}

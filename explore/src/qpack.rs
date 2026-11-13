//! The QPACK properties, stated once for exploration, replay and a future
//! fuzz driver.
//!
//! Each part of QPACK has one function here, and [`check`] takes any of
//! them. The properties the deleted models named are checked before the
//! checks of call results, so a broken rule reports the property it breaks
//! rather than a call result that follows from it.

use crate::{qpack_feedback, qpack_storage, qpack_sync, qpack_table};
use fictionet::stdlib::protocols::qpack::{BlockedSection, DecoderInstruction, ENTRY_OVERHEAD};
use std::collections::BTreeSet;

/// The production and caller state to check.
pub enum State<'a> {
    /// The encoder against the decoder's table.
    Sync(&'a qpack_sync::SyncState),
    /// The decoder's feedback and the caller's queue.
    Feedback(&'a qpack_feedback::FeedbackState),
    /// One dynamic table and its charge.
    Table(&'a qpack_table::State),
    /// The blocked-section store and its caller.
    Storage(&'a qpack_storage::State),
}

/// A failed QPACK property.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Violation {
    /// An encoder synchronization property.
    Sync(qpack_sync::SyncViolation),
    /// A feedback property.
    Feedback(qpack_feedback::FeedbackViolation),
    /// A table property.
    Table(qpack_table::Violation),
    /// A blocked storage property.
    Storage(qpack_storage::Violation),
}

/// Checks every QPACK property of `state`, however the calls were chosen.
pub fn check(state: State<'_>) -> Result<(), Violation> {
    match state {
        State::Sync(s) => sync(s).map_err(Violation::Sync),
        State::Feedback(s) => feedback(s).map_err(Violation::Feedback),
        State::Table(s) => table(s).map_err(Violation::Table),
        State::Storage(s) => storage(s).map_err(Violation::Storage),
    }
}

/// The encoder references only acknowledged entries, keeps every entry a
/// section or the decoder may still need, counts only what was inserted,
/// and agrees with the decoder's table.
pub(crate) fn sync(s: &qpack_sync::SyncState) -> Result<(), qpack_sync::SyncViolation> {
    use qpack_sync::SyncViolation;

    let table = s.encoder.table();
    if table.first_index() > s.known {
        return Err(SyncViolation::Unreceived);
    }
    if s.outstanding.iter().any(|&(_, i)| table.get(i).is_none()) {
        return Err(SyncViolation::Reference);
    }
    if let Some(
        fault @ (SyncViolation::Blocking
        | SyncViolation::AcknowledgmentsOrdered
        | SyncViolation::CancellationPreservesCount),
    ) = &s.fault
    {
        return Err(fault.clone());
    }
    if s.known != s.encoder.known_received_count() || s.known > table.insert_count() {
        return Err(SyncViolation::Count);
    }
    if let Some(fault) = &s.fault {
        return Err(fault.clone());
    }
    let expected: Vec<_> = s
        .outstanding
        .iter()
        .map(|&(stream, index)| (stream, index + 1, index))
        .collect();
    if s.encoder.snapshot().outstanding != expected {
        return Err(SyncViolation::Outstanding);
    }
    if table.insert_count() != s.decoder.insert_count()
        || table.first_index() != s.decoder.first_index()
        || (table.first_index()..table.insert_count()).any(|i| table.get(i) != s.decoder.get(i))
    {
        return Err(SyncViolation::Result);
    }
    Ok(())
}

/// The server never makes a second decoder instruction while one waits,
/// and the waiting one, once delivered, brings the peer to exactly the
/// count the decoder reported.
pub(crate) fn feedback(
    s: &qpack_feedback::FeedbackState,
) -> Result<(), qpack_feedback::FeedbackViolation> {
    use qpack_feedback::FeedbackViolation;

    if let Some(fault) = &s.fault {
        return Err(fault.clone());
    }
    if s.peer.known > s.table.insert_count() {
        return Err(FeedbackViolation::KnownBound);
    }
    let mut peer = s.peer.clone();
    if let Some(waiting) = s.waiting {
        peer.apply(waiting)?;
    }
    if peer.known != s.table.snapshot().reported {
        return Err(FeedbackViolation::Accounting);
    }
    Ok(())
}

/// The entries fit the capacity and the capacity the maximum, every
/// allocation peak is paid for, and retained storage is what the table
/// reports and within its published bound.
pub(crate) fn table(state: &qpack_table::State) -> Result<(), qpack_table::Violation> {
    use qpack_table::{MAX_CAPACITY, Violation};

    let table = state.table.snapshot();
    let wire_size = table
        .entries
        .iter()
        .map(|(name, value)| (name.len() + value.len()) as u64 + ENTRY_OVERHEAD)
        .sum::<u64>();
    if wire_size != table.size || wire_size > table.capacity || table.capacity > MAX_CAPACITY {
        return Err(Violation::WireBound);
    }
    if state.peak > state.reservation + state.scratch {
        return Err(Violation::TablePaid);
    }
    if state.live != state.table.held() as i128 {
        return Err(Violation::TableTracked);
    }
    if state.table.held() > state.table.most_held() {
        return Err(Violation::HeldBound);
    }
    if let Some(fault) = &state.fault {
        return Err(fault.clone());
    }
    Ok(())
}

/// Every allocation is paid for before it is made, the store and the
/// feedback queue stay within their limits, and the charges track what
/// is held.
pub(crate) fn storage(state: &qpack_storage::State) -> Result<(), qpack_storage::Violation> {
    use qpack_storage::{BYTES, FEEDBACK, LIMIT, SECTIONS, STREAMS, Violation};

    if let Some(fault) = state.fault {
        return Err(fault);
    }
    let sections = state.sections.state();
    if state.sections.buffered() > BYTES {
        return Err(Violation::BodiesBounded);
    }
    if state.sections.len() > SECTIONS {
        return Err(Violation::SectionsBounded);
    }
    let streams: BTreeSet<_> = sections.sections.iter().map(|s| s.stream).collect();
    if streams.len() > STREAMS {
        return Err(Violation::StreamsBounded);
    }
    if state.output.len() > FEEDBACK {
        return Err(Violation::FeedbackBounded);
    }
    let resident = sections.capacity * size_of::<BlockedSection>()
        + sections
            .sections
            .iter()
            .map(|s| s.body_capacity)
            .sum::<usize>()
        + state.output.capacity() * size_of::<DecoderInstruction>();
    if sections.bytes
        != sections
            .sections
            .iter()
            .map(|s| s.body.len())
            .sum::<usize>()
        || state.live != resident as i128
        || state.budget.used()
            != state.slots.bytes() + state.bodies.bytes() + state.feedback.bytes()
    {
        return Err(Violation::StorageTracked);
    }
    if state.budget.used() > LIMIT {
        return Err(Violation::StorageBounded);
    }
    Ok(())
}

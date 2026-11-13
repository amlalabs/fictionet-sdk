//! What resumption allocates on a server: the tickets it makes, the
//! tickets it opens, and the application data a resumed session carries.
//!
//! A session is encoded from what the connection holds and read from a
//! ticket's plaintext where it lies ([`ServerSessionValue`]), so the only
//! allocations are the encoding, the ticket, its nonce and the plaintext,
//! each charged to the connection's budget before it is made. Refusal
//! sends no ticket, or declines the resumption: the connection goes on.

use alloc::vec::Vec;

use super::crypto::{CryptoBytes, CryptoRoom};
use super::Account;
use crate::crypto::SecureRandom;
use crate::error::Error;
use crate::msgs::codec::Codec;
use crate::msgs::persist::ServerSessionValue;
use crate::server::{ProducesTickets, StoresServerSessions};

/// A ticket that names a session in the server's store: 32 random bytes.
pub(crate) const SESSION_ID: usize = 32;

/// A TLS 1.3 ticket's nonce: 32 random bytes.
pub(crate) const TICKET_NONCE: usize = 32;

/// A TLS 1.3 NewSessionTicket around its ticket: the message header,
/// lifetime, age_add, the nonce and its length, the ticket's length, and
/// the extensions with early_data. TLS 1.2's is smaller.
pub(crate) const NEW_SESSION_TICKET: usize = 4 + 4 + 4 + 1 + TICKET_NONCE + 2 + 2 + 8;

/// How a server makes a ticket.
pub(crate) enum Issue<'a> {
    /// Seals the session into the ticket.
    Seal(&'a mut dyn ProducesTickets),
    /// Keeps the session in the store under a fresh id, the ticket.
    Store(&'a mut dyn StoresServerSessions),
}

/// A ticket made, and its nonce (empty in TLS 1.2), paid until freed.
pub(crate) struct Ticket {
    pub(crate) nonce: CryptoBytes,
    pub(crate) ticket: CryptoBytes,
}

/// The room a ticket takes: the nonce, the session's encoding of
/// `encoded` bytes, and the ticket, the ticketer's output or an id. All
/// three are live while the session is sealed or stored.
pub(crate) fn ticket_room(issue: &Issue<'_>, nonce: usize, encoded: usize) -> Option<usize> {
    let ticket = match issue {
        Issue::Seal(ticketer) => ticketer.sealed_len(encoded),
        Issue::Store(_) => SESSION_ID,
    };
    nonce.checked_add(encoded)?.checked_add(ticket)
}

/// Makes a ticket for `session`, with a copy of `nonce` (the one its
/// secret is derived from), in the [`ticket_room`] charged to `account` before anything is made.
/// The encoding is freed once the session is sealed or stored. `None`,
/// sending no ticket, if the budget refuses, the ticketer fails or
/// returns more than [`ProducesTickets::sealed_len`], or the store does
/// not keep the session.
pub(crate) fn make_ticket(
    account: &Account,
    session: &ServerSessionValue<'_>,
    issue: Issue<'_>,
    nonce: &[u8],
    random: &mut dyn SecureRandom,
    now: pki_types::UnixTime,
) -> Result<Option<Ticket>, Error> {
    let encoded = session.encoded_len();
    let mut room = CryptoRoom::new(account.clone());
    match ticket_room(&issue, nonce.len(), encoded) {
        Some(bytes) if room.reserve(bytes) => {}
        _ => return Ok(None),
    }
    let nonce = {
        let mut copy = room.bytes(nonce.len())?.zeroed();
        copy.copy_from_slice(nonce);
        copy
    };
    let Some(plain) = encode(&mut room, session, encoded)? else {
        return Ok(None);
    };
    let ticket = match issue {
        Issue::Seal(ticketer) => {
            let payment = room.bytes(ticketer.sealed_len(encoded))?;
            match ticketer
                .encrypt(&plain, random, now)
                .map(|sealed| payment.adopt(sealed))
            {
                Some(Ok(ticket)) => ticket,
                _ => return Ok(None),
            }
        }
        Issue::Store(store) => {
            let mut id = room.bytes(SESSION_ID)?.zeroed();
            random.fill(&mut id)?;
            if !store.put(&id, &plain) {
                return Ok(None);
            }
            id
        }
    };
    drop(plain);
    Ok(Some(Ticket { nonce, ticket }))
}

/// Keeps `session` in `store` under `id`, its encoding charged to
/// `account` before it is made and freed once the store has copied it.
/// `false` if the budget refuses or the store does not keep it.
#[cfg(feature = "tls12")]
pub(crate) fn store_session(
    account: &Account,
    session: &ServerSessionValue<'_>,
    store: &mut dyn StoresServerSessions,
    id: &[u8],
) -> Result<bool, Error> {
    let encoded = session.encoded_len();
    let mut room = CryptoRoom::new(account.clone());
    if !room.reserve(encoded) {
        return Ok(false);
    }
    Ok(match encode(&mut room, session, encoded)? {
        Some(plain) => store.put(id, &plain),
        None => false,
    })
}

/// `session`'s encoding, made at its `encoded` length with the room's
/// payment for it. `None` if it does not fit that length.
fn encode(
    room: &mut CryptoRoom,
    session: &ServerSessionValue<'_>,
    encoded: usize,
) -> Result<Option<CryptoBytes>, Error> {
    let payment = room.bytes(encoded)?;
    let mut plain = Vec::with_capacity(encoded);
    session.encode(&mut plain);
    Ok(payment.adopt(plain).ok())
}

/// Where the session a client's ticket names is.
pub(crate) enum Lookup<'a> {
    /// Sealed in the ticket.
    Unseal(&'a mut dyn ProducesTickets),
    /// In the store, used once (a TLS 1.3 ticket).
    Take(&'a mut dyn StoresServerSessions),
    /// In the store, kept (a TLS 1.2 session id).
    #[cfg(feature = "tls12")]
    Get(&'a dyn StoresServerSessions),
}

/// Opens the session `ticket` names into storage charged to `account`
/// before it is made: the ticket's length for a ticketer, whose
/// plaintext is never longer, and the store's [`most_value`] for a store.
/// `None`, declining the resumption, if the budget refuses, nothing is
/// found, or what is found is larger than was charged: it is freed before
/// the charge is given back.
///
/// [`most_value`]: StoresServerSessions::most_value
pub(crate) fn open_ticket(
    account: &Account,
    ticket: &[u8],
    lookup: Lookup<'_>,
    random: &mut dyn SecureRandom,
    now: pki_types::UnixTime,
) -> Option<CryptoBytes> {
    let most = match &lookup {
        Lookup::Unseal(_) => ticket.len(),
        Lookup::Take(store) => store.most_value(),
        #[cfg(feature = "tls12")]
        Lookup::Get(store) => store.most_value(),
    };
    let mut room = CryptoRoom::new(account.clone());
    if !room.reserve(most) {
        return None;
    }
    let payment = room.bytes(most).ok()?;
    let plain = match lookup {
        Lookup::Unseal(ticketer) => ticketer.decrypt(ticket, random, now),
        Lookup::Take(store) => store.take(ticket),
        #[cfg(feature = "tls12")]
        Lookup::Get(store) => store.get(ticket),
    }?;
    payment.adopt(plain).ok()
}

/// A copy of `bytes` in storage charged to `account` before it is made.
/// `None`, making nothing, if the budget refuses.
pub(crate) fn copy_bytes(account: &Account, bytes: &[u8]) -> Option<CryptoBytes> {
    let mut room = CryptoRoom::new(account.clone());
    if !room.reserve(bytes.len()) {
        return None;
    }
    let mut copy = room.bytes(bytes.len()).ok()?.zeroed();
    copy.copy_from_slice(bytes);
    Some(copy)
}

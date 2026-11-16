//! QUIC client opens, server decisions, and connection routing over one UDP socket.
//! The world owns the connections. Local identifiers have eight bytes and are
//! issued once per endpoint lifetime; restart with a fresh reset secret.

use crate::shape::{Gives, Row, Takes, Timed, drive, sweep};
use alloc::vec::Vec;
use core::marker::PhantomData;
use fictionet_codec::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time, Timers};
use fictionet_crypto::{Aead, Hash, Random};
use fictionet_protocols::quic::{
    Packet, ReadPacket, VERSION_1, VERSION_2,
    route::{ReadRoute, Route},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Conn(pub u64);

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Peer {
    pub address: [u8; 16],
    pub port: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Capacity,
    Encoding,
    Crypto,
    Exhausted,
}

/// A bounded QUIC identifier. Empty peer identifiers are permitted.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Id {
    bytes: [u8; 20],
    length: u8,
}

impl Id {
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        let length = u8::try_from(bytes.len()).or(Err(Error::Encoding))?;
        if length > 20 {
            return Err(Error::Encoding);
        }
        let mut id = Self {
            bytes: [0; 20],
            length,
        };
        let Some(target) = id.bytes.get_mut(..bytes.len()) else {
            return Err(Error::Encoding);
        };
        target.copy_from_slice(bytes);
        Ok(id)
    }

    pub fn bytes(&self) -> &[u8] {
        match self.bytes.get(..usize::from(self.length)) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

pub struct Settings {
    pub capacity: usize,
    pub request_timeout: u64,
    /// At least three current probe timeouts, in world clock units.
    pub draining_period: u64,
    pub retry: bool,
}

pub struct Datagram<B> {
    pub peer: Peer,
    pub bytes: Piece<B>,
}

pub enum Network<B> {
    Datagram(Datagram<B>),
}

pub enum NetworkOutput<B> {
    Datagram(Datagram<B>),
    /// A control packet assembled from table state when UDP pulls it.
    Control {
        peer: Peer,
        bytes: [u8; 544],
        length: usize,
    },
}

pub enum Command {
    Open {
        peer: Peer,
        version: u32,
        initial_id: Id,
    },
    Accept {
        conn: Conn,
    },
    Reject {
        conn: Conn,
    },
}

pub enum Event {
    Opened {
        conn: Conn,
        peer: Peer,
        version: u32,
        local_id: [u8; 8],
        initial_id: Id,
    },
    Request {
        conn: Conn,
        peer: Peer,
        version: u32,
        local_id: [u8; 8],
        peer_id: Id,
        original_id: Id,
        initial_id: Id,
        retried: bool,
        reset_token: [u8; 16],
    },
}

/// A token is installed only for a peer identifier already used on this path;
/// retirement removes it. Failed decryption returns the original datagram.
pub enum ConnectionInput<B> {
    Authenticated {
        conn: Conn,
    },
    Send {
        conn: Conn,
        datagram: Datagram<B>,
    },
    ResetToken {
        conn: Conn,
        peer: Peer,
        token: Option<[u8; 16]>,
    },
    Undecryptable {
        conn: Conn,
        datagram: Datagram<B>,
    },
    Closed {
        conn: Conn,
    },
}

pub enum ConnectionOutput<B> {
    Restart {
        conn: Conn,
        version: u32,
        peer_id: Id,
        token: Piece<B>,
    },
    Datagram {
        conn: Conn,
        datagram: Datagram<B>,
    },
    Reset {
        conn: Conn,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Vacant,
    Retry,
    Retrying,
    Pending,
    Active,
    Draining,
    Negotiation,
    Reset,
}

#[derive(Clone, Copy)]
enum Signal {
    Incoming,
    Negotiate,
    StatelessReset,
    Open,
    Challenge,
    Sent,
    Validated,
    Accept,
    Reject,
    PeerReset,
    Expire,
    Close,
}

fn transition(state: State, signal: Signal) -> State {
    match (state, signal) {
        (State::Vacant, Signal::Incoming) => State::Pending,
        (State::Vacant, Signal::Negotiate) => State::Negotiation,
        (State::Vacant, Signal::StatelessReset) => State::Reset,
        (State::Vacant, Signal::Open) => State::Active,
        (State::Retry, Signal::Sent) => State::Retrying,
        (State::Retrying, Signal::Validated) => State::Pending,
        (State::Pending, Signal::Accept) => State::Active,
        (State::Active, Signal::PeerReset) => State::Draining,
        (State::Pending, Signal::Challenge) => State::Retry,
        (State::Pending, Signal::Reject)
        | (State::Retry, Signal::Expire)
        | (State::Retrying, Signal::Expire)
        | (State::Pending, Signal::Expire)
        | (State::Draining, Signal::Expire)
        | (State::Active, Signal::Close)
        | (State::Draining, Signal::Close)
        | (State::Negotiation, Signal::Expire)
        | (State::Reset, Signal::Expire)
        | (State::Negotiation, Signal::Sent)
        | (State::Reset, Signal::Sent) => State::Vacant,
        _ => state,
    }
}

fn reserve(next: u64) -> Result<(Conn, u64), Error> {
    match next.checked_add(1) {
        Some(after) => Ok((Conn(next), after)),
        None => Err(Error::Exhausted),
    }
}

fn equal_token(left: &[u8; 16], right: &[u8; 16]) -> bool {
    let mut difference = 0;
    let mut at = 0usize;
    while at < 16 {
        if let (Some(a), Some(b)) = (left.get(at), right.get(at)) {
            difference |= a ^ b;
        }
        at = at.saturating_add(1);
    }
    difference == 0
}

#[derive(Clone, Copy)]
struct Identity {
    conn: Conn,
    peer: Peer,
    version: u32,
    peer_id: Id,
    original_id: Id,
    initial_id: Id,
    retried: bool,
}

#[derive(Clone, Copy)]
struct Slot {
    state: State,
    identity: Identity,
    reported: bool,
    reset_reported: bool,
    token: [u8; 32],
    reset_peer: Peer,
    reset_token: Option<[u8; 16]>,
    trigger_length: usize,
    client: bool,
    authenticated: bool,
    negotiated: bool,
    restart: bool,
}

impl Slot {
    fn matches_reset(self, peer: Peer, suffix: [u8; 16]) -> bool {
        match self.reset_token {
            Some(token) => {
                self.state == State::Active
                    && self.reset_peer == peer
                    && equal_token(&token, &suffix)
            }
            None => false,
        }
    }

    fn matches_route(self, dcid: Id, peer: Peer, long: bool) -> (bool, bool) {
        let identity = self.identity;
        let live = matches!(
            self.state,
            State::Retry | State::Retrying | State::Pending | State::Active | State::Draining
        );
        let local = live && identity.conn.0.to_be_bytes() == dcid.bytes();
        let alias =
            live && !self.client && long && identity.peer == peer && identity.original_id == dcid;
        (local, alias)
    }

    fn new() -> Self {
        let peer = Peer {
            address: [0; 16],
            port: 0,
        };
        let id = Id {
            bytes: [0; 20],
            length: 0,
        };
        Self {
            state: State::Vacant,
            identity: Identity {
                conn: Conn(0),
                peer,
                version: 0,
                peer_id: id,
                original_id: id,
                initial_id: id,
                retried: false,
            },
            reported: false,
            reset_reported: false,
            token: [0; 32],
            reset_peer: peer,
            reset_token: None,
            trigger_length: 0,
            client: false,
            authenticated: false,
            negotiated: false,
            restart: false,
        }
    }
}

impl Row<Signal> for Slot {
    fn on(mut self, signal: Signal) -> (Self, bool) {
        let next = transition(self.state, signal);
        let changed = next != self.state;
        self.state = next;
        (self, changed)
    }
}

/// A bounded table, not a collection of owned connection machines.
/// `A` supplies RFC AES-128-GCM for Retry, `H` a keyed reset PRF, and `R`
/// unpredictable bytes. The world supplies an initially empty timer store.
pub struct Endpoint<B, A: Aead, H: Hash, R: Random, T: Timers<usize>> {
    settings: Settings,
    slots: Vec<Slot>,
    received: Vec<Option<Datagram<B>>>,
    send: Vec<Option<Datagram<B>>>,
    next: u64,
    event_cursor: usize,
    connection_cursor: usize,
    network_cursor: usize,
    now: Time,
    deadline: Option<Time>,
    secret: [u8; 32],
    random: R,
    timers: T,
    dropped: u64,
    crypto: PhantomData<(A, H)>,
}

fn decode(bytes: &[u8]) -> Result<Route, Error> {
    let mut parser = ReadRoute::new(8).or(Err(Error::Encoding))?;
    parser.step(Time(0), &mut Piece::new(bytes));
    match parser.next() {
        Some(Ok(Fed::Last(route))) => Ok(route),
        _ => Err(Error::Encoding),
    }
}

fn put(out: &mut [u8], at: &mut usize, bytes: &[u8]) -> Result<(), Error> {
    let end = at.checked_add(bytes.len()).ok_or(Error::Encoding)?;
    let Some(target) = out.get_mut(*at..end) else {
        return Err(Error::Encoding);
    };
    target.copy_from_slice(bytes);
    *at = end;
    Ok(())
}

fn check_header(identity: Identity, route: Route, bytes: &[u8]) -> Result<(), Error> {
    if route.first & 128 != 0 {
        let scid = route.source.of(bytes).ok_or(Error::Encoding)?;
        if route.version != identity.version || scid != identity.peer_id.bytes() {
            return Err(Error::Encoding);
        }
    }
    Ok(())
}

fn reset_route(slots: &[Slot], peer: Peer, suffix: [u8; 16]) -> Option<usize> {
    let mut found = None;
    let mut at = 0usize;
    while at < slots.len() {
        let Some(slot) = slots.get(at).copied() else {
            return found;
        };
        if slot.matches_reset(peer, suffix) {
            found = Some(at);
        }
        at = at.saturating_add(1);
    }
    found
}

fn connection_route(slots: &[Slot], dcid: Id, peer: Peer, long: bool) -> Option<usize> {
    let mut local_match = None;
    let mut alias_match = None;
    let mut at = 0usize;
    while at < slots.len() {
        let Some(slot) = slots.get(at).copied() else {
            return local_match.or(alias_match);
        };
        let (local, alias) = slot.matches_route(dcid, peer, long);
        if local {
            local_match = Some(at);
        }
        if alias {
            alias_match = Some(at);
        }
        at = at.saturating_add(1);
    }
    local_match.or(alias_match)
}

fn retry_parameters(version: u32) -> Result<([u8; 16], [u8; 12]), Error> {
    match version {
        VERSION_1 => Ok((
            [
                0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68,
                0xc8, 0x4e,
            ],
            [
                0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb,
            ],
        )),
        VERSION_2 => Ok((
            [
                0x8f, 0xb4, 0xb0, 0x1b, 0x56, 0xac, 0x48, 0xe2, 0x60, 0xfb, 0xcb, 0xce, 0xad, 0x7c,
                0xcc, 0x92,
            ],
            [
                0xd8, 0x69, 0x69, 0xbc, 0x2d, 0x7c, 0x6d, 0x99, 0x90, 0xef, 0xb0, 0x4a,
            ],
        )),
        _ => Err(Error::Encoding),
    }
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Endpoint<B, A, H, R, T> {
    pub fn new(settings: Settings, mut random: R, timers: T) -> Result<Self, Error> {
        if settings.capacity == 0
            || settings.request_timeout == 0
            || settings.draining_period == 0
            || A::KEY != 16
            || H::LEN < 16
        {
            return Err(Error::Capacity);
        }
        let mut slots = Vec::new();
        let mut received = Vec::new();
        let mut send = Vec::new();
        slots
            .try_reserve_exact(settings.capacity)
            .or(Err(Error::Capacity))?;
        received
            .try_reserve_exact(settings.capacity)
            .or(Err(Error::Capacity))?;
        send.try_reserve_exact(settings.capacity)
            .or(Err(Error::Capacity))?;
        let mut count = 0usize;
        while count < settings.capacity {
            slots.push(Slot::new());
            received.push(None);
            send.push(None);
            count = count.saturating_add(1);
        }
        let mut secret = [0; 32];
        random.fill(&mut secret);
        Ok(Self {
            settings,
            slots,
            received,
            send,
            next: 1,
            event_cursor: 0,
            connection_cursor: 0,
            network_cursor: 0,
            now: Time(0),
            deadline: None,
            secret,
            random,
            timers,
            dropped: 0,
            crypto: PhantomData,
        })
    }

    pub fn dropped(&self) -> u64 {
        self.dropped
    }

    fn advance(&mut self, at: usize, signal: Signal) {
        if let Some(slot) = self.slots.get_mut(at) {
            *slot = slot.on(signal).0;
            if matches!(slot.state, State::Vacant | State::Draining) {
                if let Some(received) = self.received.get_mut(at) {
                    *received = None;
                }
                if let Some(send) = self.send.get_mut(at) {
                    *send = None;
                }
            }
        }
    }

    fn discard(&mut self) {
        self.dropped = self.dropped.saturating_add(1);
    }

    fn clock(&mut self, now: Time) -> bool {
        let mut changed = false;
        if now > self.now {
            self.now = now;
        }
        let mut running = true;
        while running {
            match self.timers.pop_due(self.now) {
                None => running = false,
                Some(at) => {
                    self.advance(at, Signal::Expire);
                    changed = true;
                }
            }
        }
        self.deadline = self.timers.next_deadline();
        changed
    }

    fn find(&self, conn: Conn) -> Option<usize> {
        let mut found = None;
        let mut at = 0usize;
        while at < self.slots.len() {
            if let Some(slot) = self.slots.get(at).copied() {
                let identity = slot.identity;
                let state = slot.state;
                if state != State::Vacant && identity.conn == conn {
                    found = Some(at);
                }
            }
            at = at.saturating_add(1);
        }
        found
    }

    fn vacant(&self) -> Option<usize> {
        let mut found = None;
        let mut at = 0usize;
        while at < self.slots.len() && found.is_none() {
            if let Some(slot) = self.slots.get(at).copied() {
                let state = slot.state;
                if state == State::Vacant {
                    found = Some(at);
                }
            }
            at = at.saturating_add(1);
        }
        found
    }

    fn reset_token(&self, id: &[u8]) -> Result<[u8; 16], Error> {
        let digest = H::hmac(&self.secret, &[b"reset", id]);
        let bytes = digest.as_ref().get(..16).ok_or(Error::Crypto)?;
        let mut token = [0; 16];
        token.copy_from_slice(bytes);
        Ok(token)
    }

    fn reset_match(&self, datagram: &Datagram<B>) -> Option<usize> {
        let bytes = datagram.bytes.as_ref();
        if bytes.len() < 21 {
            return None;
        }
        let start = bytes.len().checked_sub(16)?;
        let suffix: [u8; 16] = bytes.get(start..)?.try_into().ok()?;
        reset_route(&self.slots, datagram.peer, suffix)
    }

    fn drain(&mut self, at: usize) {
        if self.slots.get(at).is_some() {
            self.advance(at, Signal::PeerReset);
            self.timers.set(
                at,
                Time(self.now.0.saturating_add(self.settings.draining_period)),
            );
        }
    }

    fn route(&self, route: Route, datagram: &Datagram<B>) -> Option<usize> {
        let dcid = route.destination.of(datagram.bytes.as_ref())?;
        let dcid = Id::new(dcid).ok()?;
        connection_route(&self.slots, dcid, datagram.peer, route.first & 128 != 0)
    }

    fn receive_known(
        &mut self,
        at: usize,
        route: Route,
        datagram: Datagram<B>,
    ) -> Result<(), Error> {
        let slot = self.slots.get(at).copied().ok_or(Error::Encoding)?;
        let identity = slot.identity;
        if slot.client {
            if identity.peer != datagram.peer || slot.restart {
                return Err(Error::Encoding);
            }
            if self.client_control(at, route, &datagram)? {
                if let Some(received) = self.received.get_mut(at) {
                    *received = Some(datagram);
                }
                return Ok(());
            }
            if route.first & 128 != 0 {
                let source = route
                    .source
                    .of(datagram.bytes.as_ref())
                    .ok_or(Error::Encoding)?;
                if !slot.authenticated
                    && let Some(slot) = self.slots.get_mut(at)
                {
                    slot.identity.peer_id = Id::new(source)?;
                }
            }
        }
        check_header(
            self.slots.get(at).ok_or(Error::Capacity)?.identity,
            route,
            datagram.bytes.as_ref(),
        )?;
        match slot.state {
            State::Retrying => {
                let kind = (route.first >> 4) & 3;
                let initial = (route.version == VERSION_1 && kind == 0)
                    || (route.version == VERSION_2 && kind == 1);
                let token = route
                    .token
                    .of(datagram.bytes.as_ref())
                    .ok_or(Error::Encoding)?;
                if !initial
                    || datagram.bytes.len() < 1200
                    || identity.peer != datagram.peer
                    || token.len() != 32
                {
                    return Err(Error::Encoding);
                }
                let (left, right) = token.split_at(16);
                let left: [u8; 16] = left.try_into().or(Err(Error::Encoding))?;
                let right: [u8; 16] = right.try_into().or(Err(Error::Encoding))?;
                let expected_left = slot.token.get(..16).ok_or(Error::Encoding)?;
                let expected_right = slot.token.get(16..).ok_or(Error::Encoding)?;
                let expected_left = expected_left.try_into().or(Err(Error::Encoding))?;
                let expected_right = expected_right.try_into().or(Err(Error::Encoding))?;
                if !(equal_token(&left, &expected_left) & equal_token(&right, &expected_right)) {
                    return Err(Error::Encoding);
                }
                self.advance(at, Signal::Validated);
                let Some(place) = self.received.get_mut(at) else {
                    return Err(Error::Capacity);
                };
                *place = Some(datagram);
                self.timers.set(
                    at,
                    Time(self.now.0.saturating_add(self.settings.request_timeout)),
                );
            }
            State::Pending | State::Active => {
                if self.received.get(at).ok_or(Error::Capacity)?.is_some() {
                    return Err(Error::Capacity);
                }
                let Some(place) = self.received.get_mut(at) else {
                    return Err(Error::Capacity);
                };
                *place = Some(datagram);
            }
            _ => return Err(Error::Encoding),
        }
        Ok(())
    }

    fn receive(&mut self, datagram: Datagram<B>) -> Result<(), Error> {
        if datagram.bytes.is_empty() || datagram.bytes.len() > 65_527 {
            return Err(Error::Encoding);
        }
        if let Some(at) = self.reset_match(&datagram) {
            self.drain(at);
            return Ok(());
        }
        let bytes = datagram.bytes.as_ref();
        let route = decode(bytes)?;
        if let Some(at) = self.route(route, &datagram) {
            return self.receive_known(at, route, datagram);
        }
        let at = self.vacant().ok_or(Error::Capacity)?;
        let first = route.first;
        let version = route.version;
        let dcid = route.destination.of(bytes).ok_or(Error::Encoding)?;
        let scid = route.source.of(bytes).ok_or(Error::Encoding)?;
        let supported = matches!(version, VERSION_1 | VERSION_2);
        let state = if first & 128 == 0 {
            if bytes.len() <= 21 {
                return Err(Error::Encoding);
            }
            let value = u64::from_be_bytes(dcid.try_into().or(Err(Error::Encoding))?);
            if value == 0 || value >= self.next {
                return Err(Error::Encoding);
            }
            State::Reset
        } else if version == 0 {
            return Err(Error::Encoding);
        } else if !supported {
            if bytes.len() < 1200 {
                return Err(Error::Encoding);
            }
            State::Negotiation
        } else {
            let kind = (first >> 4) & 3;
            let initial =
                (version == VERSION_1 && kind == 0) || (version == VERSION_2 && kind == 1);
            if !initial || bytes.len() < 1200 || dcid.len() < 8 || !route.token.is_empty() {
                return Err(Error::Encoding);
            }
            if let Ok(local) = <[u8; 8]>::try_from(dcid) {
                let issued = u64::from_be_bytes(local);
                if issued > 0 && issued < self.next {
                    return Err(Error::Encoding);
                }
            }
            State::Pending
        };
        // Negotiation echoes even the maximum invariant identifier lengths.
        if matches!(state, State::Negotiation) {
            let Some(slot) = self.slots.get_mut(at) else {
                return Err(Error::Capacity);
            };
            *slot = slot.on(Signal::Negotiate).0;
            let Some(place) = self.received.get_mut(at) else {
                return Err(Error::Capacity);
            };
            *place = Some(datagram);
            return Ok(());
        }
        if matches!(state, State::Reset) {
            let original_id = Id::new(dcid)?;
            let Some(slot) = self.slots.get_mut(at) else {
                return Err(Error::Capacity);
            };
            *slot = slot.on(Signal::StatelessReset).0;
            slot.identity.original_id = original_id;
            slot.identity.peer = datagram.peer;
            slot.trigger_length = bytes.len();
            return Ok(());
        }
        let original_id = Id::new(dcid)?;
        let peer_id = Id::new(scid)?;
        let (mut conn, mut next) = reserve(self.next)?;
        // Retry must change the destination identifier, including on collision
        // with an identifier chosen by an unauthenticated client.
        if self.settings.retry && conn.0.to_be_bytes() == dcid {
            (conn, next) = reserve(next)?;
        }
        self.next = next;
        let retried = self.settings.retry;
        let initial_id = if retried {
            Id::new(&conn.0.to_be_bytes())?
        } else {
            original_id
        };
        let Some(slot) = self.slots.get_mut(at) else {
            return Err(Error::Capacity);
        };
        *slot = Slot::new();
        *slot = slot.on(Signal::Incoming).0;
        slot.identity = Identity {
            conn,
            peer: datagram.peer,
            version,
            peer_id,
            original_id,
            initial_id,
            retried,
        };
        if retried {
            self.random.fill(&mut slot.token);
            *slot = slot.on(Signal::Challenge).0;
        } else {
            let Some(place) = self.received.get_mut(at) else {
                return Err(Error::Capacity);
            };
            *place = Some(datagram);
        }
        self.timers.set(
            at,
            Time(self.now.0.saturating_add(self.settings.request_timeout)),
        );
        Ok(())
    }

    fn open(&mut self, peer: Peer, version: u32, initial_id: Id) -> Result<(), Error> {
        if !matches!(version, VERSION_1 | VERSION_2) || initial_id.bytes().len() < 8 {
            return Err(Error::Encoding);
        }
        let at = self.vacant().ok_or(Error::Capacity)?;
        let (conn, next) = reserve(self.next)?;
        let mut slot = Slot::new();
        slot = slot.on(Signal::Open).0;
        slot.client = true;
        slot.identity = Identity {
            conn,
            peer,
            version,
            peer_id: initial_id,
            original_id: initial_id,
            initial_id,
            retried: false,
        };
        *self.slots.get_mut(at).ok_or(Error::Capacity)? = slot;
        self.next = next;
        Ok(())
    }

    fn client_control(
        &mut self,
        at: usize,
        route: Route,
        datagram: &Datagram<B>,
    ) -> Result<bool, Error> {
        let slot = self.slots.get(at).copied().ok_or(Error::Capacity)?;
        let identity = slot.identity;
        let kind = (route.first >> 4) & 3;
        let retry = route.first & 128 != 0
            && ((route.version == VERSION_1 && kind == 3)
                || (route.version == VERSION_2 && kind == 0));
        if route.version != 0 && !retry {
            return Ok(false);
        }
        if slot.authenticated || identity.retried || slot.restart {
            return Err(Error::Encoding);
        }
        let bytes = datagram.bytes.as_ref();
        let source = route.source.of(bytes).ok_or(Error::Encoding)?;
        let peer_id;
        let version;
        if retry {
            if route.version != identity.version || source == identity.initial_id.bytes() {
                return Err(Error::Encoding);
            }
            let end = bytes.len().checked_sub(16).ok_or(Error::Encoding)?;
            if end <= route.end {
                return Err(Error::Encoding);
            }
            let (key, nonce) = retry_parameters(identity.version)?;
            let mut pseudo = [0u8; 65_548];
            let mut length = 0;
            put(&mut pseudo, &mut length, &[identity.original_id.length])?;
            put(&mut pseudo, &mut length, identity.original_id.bytes())?;
            put(
                &mut pseudo,
                &mut length,
                bytes.get(..end).ok_or(Error::Encoding)?,
            )?;
            let mut empty = [];
            let tag = bytes
                .get(end..)
                .ok_or(Error::Encoding)?
                .try_into()
                .or(Err(Error::Encoding))?;
            A::new(&key)
                .or(Err(Error::Crypto))?
                .open(
                    &nonce,
                    pseudo.get(..length).ok_or(Error::Encoding)?,
                    &mut empty,
                    tag,
                )
                .or(Err(Error::Crypto))?;
            peer_id = Id::new(source)?;
            version = identity.version;
        } else {
            if slot.negotiated || source != identity.initial_id.bytes() {
                return Err(Error::Encoding);
            }
            let mut parser = ReadPacket::new(8).or(Err(Error::Encoding))?;
            parser.step(Time(0), &mut Piece::new(bytes));
            parser.end().or(Err(Error::Encoding))?;
            let Some(Ok(Fed::Last(Packet::VersionNegotiation { versions, .. }))) = parser.next()
            else {
                return Err(Error::Encoding);
            };
            let mut selected = None;
            let mut current = false;
            for offered in versions.items(bytes) {
                let offered = offered.value;
                current |= offered == identity.version;
                if matches!(offered, VERSION_1 | VERSION_2) && selected.is_none() {
                    selected = Some(offered);
                }
            }
            if current {
                return Err(Error::Encoding);
            }
            version = selected.ok_or(Error::Encoding)?;
            let mut fresh = [0; 8];
            self.random.fill(&mut fresh);
            peer_id = Id::new(&fresh)?;
        }
        let slot = self.slots.get_mut(at).ok_or(Error::Capacity)?;
        slot.identity.version = version;
        slot.identity.peer_id = peer_id;
        slot.identity.initial_id = peer_id;
        slot.identity.retried = retry;
        if !retry {
            slot.identity.original_id = peer_id;
            slot.negotiated = true;
        }
        slot.restart = true;
        if let Some(send) = self.send.get_mut(at) {
            *send = None;
        }
        Ok(true)
    }

    fn command(&mut self, command: Command) {
        if let Command::Open {
            peer,
            version,
            initial_id,
        } = command
        {
            if self.open(peer, version, initial_id).is_err() {
                self.discard();
            }
            return;
        }
        let (conn, signal) = match command {
            Command::Open { .. } => return,
            Command::Accept { conn } => (conn, Signal::Accept),
            Command::Reject { conn } => (conn, Signal::Reject),
        };
        let Some(at) = self.find(conn) else {
            return;
        };
        let Some(slot) = self.slots.get(at).copied() else {
            return;
        };
        if slot.state == State::Pending && slot.reported {
            self.advance(at, signal);
            self.timers.cancel(&at);
        }
    }

    fn connection(&mut self, input: ConnectionInput<B>) -> Result<(), Error> {
        let conn = match &input {
            ConnectionInput::Authenticated { conn }
            | ConnectionInput::Send { conn, .. }
            | ConnectionInput::ResetToken { conn, .. }
            | ConnectionInput::Undecryptable { conn, .. }
            | ConnectionInput::Closed { conn } => *conn,
        };
        let Some(at) = self.find(conn) else {
            return Ok(());
        };
        if let ConnectionInput::Undecryptable { datagram, .. } = input {
            if let Some(matched) = self.reset_match(&datagram) {
                self.drain(matched);
            }
            return Ok(());
        }
        let Some(slot) = self.slots.get_mut(at) else {
            return Err(Error::Encoding);
        };
        match input {
            ConnectionInput::Authenticated { .. } => {
                slot.authenticated = true;
            }
            ConnectionInput::Send { datagram, .. } => {
                if slot.state == State::Active {
                    if self.send.get(at).ok_or(Error::Capacity)?.is_some() {
                        return Err(Error::Capacity);
                    }
                    let Some(place) = self.send.get_mut(at) else {
                        return Err(Error::Capacity);
                    };
                    *place = Some(datagram);
                }
            }
            ConnectionInput::ResetToken { peer, token, .. } => {
                if slot.state == State::Active {
                    slot.reset_peer = peer;
                    slot.reset_token = token;
                }
            }
            ConnectionInput::Closed { .. } => {
                self.advance(at, Signal::Close);
                if self.slots.get(at).ok_or(Error::Capacity)?.state == State::Vacant {
                    self.timers.cancel(&at);
                }
            }
            ConnectionInput::Undecryptable { .. } => {}
        }
        Ok(())
    }

    fn control(&mut self, at: usize) -> Result<Option<NetworkOutput<B>>, Error> {
        let slot = self.slots.get(at).copied().ok_or(Error::Capacity)?;
        let state = slot.state;
        let identity = slot.identity;
        let mut bytes = [0; 544];
        let mut length = 0usize;
        let mut peer = identity.peer;
        match state {
            State::Retry => {
                let first = if identity.version == VERSION_1 {
                    0xf0
                } else {
                    0xc0
                };
                put(&mut bytes, &mut length, &[first])?;
                put(&mut bytes, &mut length, &identity.version.to_be_bytes())?;
                put(&mut bytes, &mut length, &[identity.peer_id.length])?;
                put(&mut bytes, &mut length, identity.peer_id.bytes())?;
                put(&mut bytes, &mut length, &[8])?;
                put(&mut bytes, &mut length, &identity.conn.0.to_be_bytes())?;
                put(&mut bytes, &mut length, &slot.token)?;
                let mut pseudo = [0; 128];
                let mut used = 0;
                put(&mut pseudo, &mut used, &[identity.original_id.length])?;
                put(&mut pseudo, &mut used, identity.original_id.bytes())?;
                put(
                    &mut pseudo,
                    &mut used,
                    bytes.get(..length).ok_or(Error::Encoding)?,
                )?;
                let (key, nonce) = retry_parameters(identity.version)?;
                let mut tag = [0; 16];
                let mut empty = [0u8; 0];
                A::new(&key)
                    .or(Err(Error::Crypto))?
                    .seal(
                        &nonce,
                        pseudo.get(..used).ok_or(Error::Encoding)?,
                        &mut empty,
                        &mut tag,
                    )
                    .or(Err(Error::Crypto))?;
                put(&mut bytes, &mut length, &tag)?;
            }
            State::Negotiation => {
                let datagram = self
                    .received
                    .get(at)
                    .ok_or(Error::Capacity)?
                    .as_ref()
                    .ok_or(Error::Encoding)?;
                peer = datagram.peer;
                let wire = datagram.bytes.as_ref();
                let route = decode(wire)?;
                let dcid = route.destination.of(wire).ok_or(Error::Encoding)?;
                let scid = route.source.of(wire).ok_or(Error::Encoding)?;
                let mut random = [0];
                self.random.fill(&mut random);
                put(
                    &mut bytes,
                    &mut length,
                    &[128 | random.first().copied().ok_or(Error::Encoding)?],
                )?;
                put(&mut bytes, &mut length, &0u32.to_be_bytes())?;
                put(
                    &mut bytes,
                    &mut length,
                    &[u8::try_from(scid.len()).or(Err(Error::Encoding))?],
                )?;
                put(&mut bytes, &mut length, scid)?;
                put(
                    &mut bytes,
                    &mut length,
                    &[u8::try_from(dcid.len()).or(Err(Error::Encoding))?],
                )?;
                put(&mut bytes, &mut length, dcid)?;
                put(&mut bytes, &mut length, &VERSION_1.to_be_bytes())?;
                put(&mut bytes, &mut length, &VERSION_2.to_be_bytes())?;
            }
            State::Reset => {
                length = slot.trigger_length.saturating_sub(1).min(43);
                let id = identity.original_id;
                let token = self.reset_token(id.bytes())?;
                let prefix = length.checked_sub(16).ok_or(Error::Encoding)?;
                let Some(prefix_bytes) = bytes.get_mut(..prefix) else {
                    return Err(Error::Encoding);
                };
                self.random.fill(prefix_bytes);
                let Some(first) = bytes.first_mut() else {
                    return Err(Error::Encoding);
                };
                *first = (*first & 63) | 64;
                let mut position = prefix;
                put(&mut bytes, &mut position, &token)?;
            }
            _ => return Ok(None),
        }
        self.advance(at, Signal::Sent);
        Ok(Some(NetworkOutput::Control {
            peer,
            bytes,
            length,
        }))
    }
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Timed
    for Endpoint<B, A, H, R, T>
{
    fn tick(&mut self, now: Time) -> bool {
        self.clock(now)
    }
    fn wake(&self) -> Option<Time> {
        self.deadline
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Takes<Network<B>>
    for Endpoint<B, A, H, R, T>
{
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, input: Network<B>) {
        let Network::Datagram(datagram) = input;
        if self.receive(datagram).is_err() {
            self.discard();
        }
        self.deadline = self.timers.next_deadline();
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> SM<Network<B>>
    for Endpoint<B, A, H, R, T>
{
    fn step<I: Source<Network<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Takes<Command>
    for Endpoint<B, A, H, R, T>
{
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, command: Command) {
        self.command(command);
        self.deadline = self.timers.next_deadline();
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> SM<Command>
    for Endpoint<B, A, H, R, T>
{
    fn step<I: Source<Command>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Takes<ConnectionInput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, input: ConnectionInput<B>) {
        if self.connection(input).is_err() {
            self.discard();
        }
        self.deadline = self.timers.next_deadline();
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> SM<ConnectionInput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn step<I: Source<ConnectionInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Gives<Event>
    for Endpoint<B, A, H, R, T>
{
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, at: usize) -> Option<Event> {
        let mut output = None;
        let candidate = match self.slots.get(at).copied() {
            Some(slot) => {
                let state = slot.state;
                let reported = slot.reported;
                if (state == State::Pending || state == State::Active && slot.client) && !reported {
                    Some(slot.identity)
                } else {
                    None
                }
            }
            None => None,
        };
        if let Some(identity) = candidate {
            let local_id = identity.conn.0.to_be_bytes();
            match self.reset_token(&local_id) {
                Err(_) => self.discard(),
                Ok(reset_token) => {
                    if let Some(slot) = self.slots.get_mut(at) {
                        slot.reported = true;
                    }
                    output = Some(if self.slots.get(at)?.client {
                        Event::Opened {
                            conn: identity.conn,
                            peer: identity.peer,
                            version: identity.version,
                            local_id,
                            initial_id: identity.initial_id,
                        }
                    } else {
                        Event::Request {
                            conn: identity.conn,
                            peer: identity.peer,
                            version: identity.version,
                            local_id,
                            peer_id: identity.peer_id,
                            original_id: identity.original_id,
                            initial_id: identity.initial_id,
                            retried: identity.retried,
                            reset_token,
                        }
                    });
                }
            }
        }

        output
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Source<Event>
    for Endpoint<B, A, H, R, T>
{
    fn next(&mut self) -> Option<Event> {
        let (row, output) = sweep(self, self.event_cursor)?;
        self.event_cursor = row.saturating_add(1);
        Some(output)
    }
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Gives<ConnectionOutput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, at: usize) -> Option<ConnectionOutput<B>> {
        let mut output = None;
        if let Some(slot) = self.slots.get(at).copied() {
            let state = slot.state;
            let reset_reported = slot.reset_reported;
            if state == State::Active {
                if slot.restart {
                    let mut datagram = self.received.get_mut(at)?.take()?;
                    let route = decode(datagram.bytes.as_ref()).ok()?;
                    let (start, length) = if route.version == 0 {
                        (0, 0)
                    } else {
                        let tag = datagram.bytes.len().checked_sub(16)?;
                        (route.end, tag.checked_sub(route.end)?)
                    };
                    for _ in 0..start {
                        let _ = Source::<u8>::next(&mut datagram.bytes);
                    }
                    datagram.bytes.truncate(length);
                    self.slots.get_mut(at)?.restart = false;
                    output = Some(ConnectionOutput::Restart {
                        conn: slot.identity.conn,
                        version: slot.identity.version,
                        peer_id: slot.identity.peer_id,
                        token: datagram.bytes,
                    });
                } else if let Some(received) = self.received.get_mut(at)
                    && let Some(datagram) = received.take()
                {
                    output = Some(ConnectionOutput::Datagram {
                        conn: slot.identity.conn,
                        datagram,
                    });
                }
            } else if state == State::Draining && !reset_reported {
                if let Some(slot) = self.slots.get_mut(at) {
                    slot.reset_reported = true;
                }
                output = Some(ConnectionOutput::Reset {
                    conn: slot.identity.conn,
                });
            }
        }

        output
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Source<ConnectionOutput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn next(&mut self) -> Option<ConnectionOutput<B>> {
        let (row, output) = sweep(self, self.connection_cursor)?;
        self.connection_cursor = row.saturating_add(1);
        Some(output)
    }
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Gives<NetworkOutput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, at: usize) -> Option<NetworkOutput<B>> {
        let mut output = None;
        let slot = self.slots.get(at).copied()?;
        let state = slot.state;
        if state == State::Active {
            if let Some(send) = self.send.get_mut(at)
                && let Some(datagram) = send.take()
            {
                output = Some(NetworkOutput::Datagram(datagram));
            }
        } else {
            match self.control(at) {
                Ok(value) => output = value,
                Err(_) => {
                    self.discard();
                    self.advance(at, Signal::Expire);
                }
            }
        }

        output
    }
}
impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Source<NetworkOutput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn next(&mut self) -> Option<NetworkOutput<B>> {
        let (row, output) = sweep(self, self.network_cursor)?;
        self.network_cursor = row.saturating_add(1);
        Some(output)
    }
}

#[cfg(test)]
#[path = "quic-endpoint/tests.rs"]
mod tests;

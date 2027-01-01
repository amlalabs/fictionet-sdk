//! The resolver: its calls, and what it does at each moment.
//!
//! Nothing waits in a queue. [`Resolver::give`] looks for the next thing to do
//! when it is asked, so a query counts as sent when the program has it.

use fictionet_core::{Address, Endpoint, Time};

use crate::connections::{self, ConnectionRow, Link, Way};
use crate::lookup::{self, Attempt, LookupRow, ServerRow, State};
use crate::message::{Found, Message};
use crate::round_trips::{self, RoundTrip};
use crate::{
    Answer, Application, Draw, EdnsMode, Failure, Lookup, NO_ENDPOINT, Name, Output, Question,
    Refused, Route, Taken,
};

/// The longest wait for a reply over UDP, in milliseconds. RFC 1123 section
/// 6.1.3.3 asks for more than twice the longest life of a segment, which RFC
/// 9293 sets to 2 minutes, and the server's own delay.
const RETRY_MOST_MS: u64 = 300_000;

/// The memory of one resolver, named by one type. [`Owned`](crate::Owned) is
/// the resolver's own, from an allocator.
pub trait Memory: Sized {
    type Lookups: AsRef<[LookupRow]> + AsMut<[LookupRow]>;
    /// The servers of each lookup.
    type Servers: AsRef<[ServerRow]> + AsMut<[ServerRow]>;
    /// The queries in flight of each lookup.
    type Attempts: AsRef<[Attempt]> + AsMut<[Attempt]>;
    type Connections: AsRef<[ConnectionRow]> + AsMut<[ConnectionRow]>;
    /// How long servers took to reply.
    type RoundTrips: AsRef<[RoundTrip]> + AsMut<[RoundTrip]>;
    /// The addresses given to [`Resolver::builder`].
    type Addresses: AsRef<[Address]> + AsMut<[Address]>;
    /// The ports of [`Builder::excluded_ports`](crate::Builder::excluded_ports).
    type Ports: AsRef<[u16]> + AsMut<[u16]>;
}

/// The memory of one resolver, for
/// [`Builder::build_in`](crate::Builder::build_in), each part as long as
/// [`Builder::layout`](crate::Builder::layout) says. What the parts hold is
/// dropped.
pub struct Arenas<M: Memory> {
    pub lookups: M::Lookups,
    pub servers: M::Servers,
    pub attempts: M::Attempts,
    pub connections: M::Connections,
    pub round_trips: M::RoundTrips,
    pub addresses: M::Addresses,
    pub ports: M::Ports,
}

/// The settings of a resolver, in its units.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Settings {
    /// The places each lookup has for servers, and for attempts: its work.
    pub servers: usize,
    pub work: usize,
    pub udp_reply_bytes: u16,
    pub retry_least_ms: u64,
    pub first_round_trip_ms: u64,
    pub sends_per_server: u32,
    pub tcp_wait_ms: u64,
}

/// A stub resolver, from [`Resolver::builder`].
pub struct Resolver<M: Memory> {
    opened: u64,
    /// The time since `opened`, in milliseconds, as every time in here.
    now: u64,
    draw: Option<Draw>,
    /// The place in `round_trips` that a new pair takes.
    oldest: usize,
    settings: Settings,
    lookups: M::Lookups,
    /// `settings.servers` places for each lookup.
    servers: M::Servers,
    /// `settings.work` places for each lookup.
    attempts: M::Attempts,
    connections: M::Connections,
    round_trips: M::RoundTrips,
    addresses: M::Addresses,
    ports: M::Ports,
}

impl<M: Memory> Clone for Resolver<M>
where
    M::Lookups: Clone,
    M::Servers: Clone,
    M::Attempts: Clone,
    M::Connections: Clone,
    M::RoundTrips: Clone,
    M::Addresses: Clone,
    M::Ports: Clone,
{
    fn clone(&self) -> Self {
        Self {
            opened: self.opened,
            now: self.now,
            draw: self.draw,
            oldest: self.oldest,
            settings: self.settings,
            lookups: self.lookups.clone(),
            servers: self.servers.clone(),
            attempts: self.attempts.clone(),
            connections: self.connections.clone(),
            round_trips: self.round_trips.clone(),
            addresses: self.addresses.clone(),
            ports: self.ports.clone(),
        }
    }
}

/// Fills `rows` with `value`.
fn fill<T: Copy>(rows: &mut [T], value: T) {
    let mut at = 0;
    while at < rows.len() {
        rows[at] = value;
        at += 1;
    }
}

/// Whether `rows` holds `value`.
fn holds(rows: &[u16], value: u16) -> bool {
    let mut at = 0;
    while at < rows.len() {
        if rows[at] == value {
            return true;
        }
        at += 1;
    }
    false
}

/// The address of this host that queries to `server` go from.
fn local_for(addresses: &[Address], server: &crate::Server) -> Option<Address> {
    let mut at = 0;
    while at < addresses.len() {
        let own = addresses[at];
        let fits = match server.local {
            Some(wanted) => wanted == own,
            None => true,
        };
        if fits & (own.is_v4() == server.remote.address.is_v4()) {
            return Some(own);
        }
        at += 1;
    }
    None
}

/// The servers a lookup may have: at least one, at most `most`, each once and
/// with a port.
fn servers_sound(servers: &[crate::Server], most: usize) -> bool {
    if servers.is_empty() | (servers.len() > most) {
        return false;
    }
    let mut sound = true;
    let mut at = 0;
    while at < servers.len() {
        sound &= servers[at].remote.port != 0;
        let mut before = 0;
        while before < at {
            sound &= servers[before].remote != servers[at].remote;
            before += 1;
        }
        at += 1;
    }
    sound
}

impl Settings {
    /// The longest a lookup can take: each unit of its work with the longest
    /// wait.
    fn lookup_most_ms(&self) -> u64 {
        let wait = if self.tcp_wait_ms > RETRY_MOST_MS {
            self.tcp_wait_ms
        } else {
            RETRY_MOST_MS
        };
        match wait.checked_mul(self.work as u64) {
            Some(most) => most,
            None => u64::MAX,
        }
    }
}

impl<M: Memory> Resolver<M> {
    /// A resolver with these settings, in `arenas` of the right lengths.
    pub(crate) fn new(
        now: Time,
        settings: Settings,
        addresses: &[Address],
        ports: &[u16],
        arenas: Arenas<M>,
    ) -> Self {
        let mut arenas = arenas;
        fill(arenas.lookups.as_mut(), LookupRow::EMPTY);
        fill(arenas.connections.as_mut(), ConnectionRow::EMPTY);
        fill(arenas.round_trips.as_mut(), RoundTrip::EMPTY);
        arenas.addresses.as_mut().copy_from_slice(addresses);
        arenas.ports.as_mut().copy_from_slice(ports);
        Self {
            opened: now.as_millis(),
            now: 0,
            draw: None,
            oldest: 0,
            settings,
            lookups: arenas.lookups,
            servers: arenas.servers,
            attempts: arenas.attempts,
            connections: arenas.connections,
            round_trips: arenas.round_trips,
            addresses: arenas.addresses,
            ports: arenas.ports,
        }
    }

    /// The last reading of the clock, in whole milliseconds.
    pub fn now(&self) -> Time {
        Time::from_millis(self.opened + self.now)
    }

    /// When [`step`](Self::step) has something to do with no new input, or
    /// `None` for never. Call [`give`](Self::give) until it gives nothing
    /// before you wait for this. It is now while a lookup is due and no draw is
    /// held. A lookup that waits for a connection counts only its deadline.
    pub fn wake(&self) -> Option<Time> {
        let mut wake = None;
        let rows = self.lookups.as_ref();
        let mut at = 0;
        while at < rows.len() {
            if matches!(rows[at].state, State::Live) {
                wake = earlier(wake, rows[at].deadline);
                if rows[at].next > self.now {
                    wake = earlier(wake, rows[at].next);
                } else if self.draw.is_none() {
                    wake = earlier(wake, self.now);
                }
            }
            at += 1;
        }
        let links = self.connections.as_ref();
        let mut at = 0;
        while at < links.len() {
            let link = links[at].link;
            if let Link::Opening { deadline } = link {
                wake = earlier(wake, deadline);
            }
            at += 1;
        }
        match wake {
            Some(at) => Some(Time::from_millis(self.opened.saturating_add(at))),
            None => None,
        }
    }

    /// Moves the clock on to `now`, and ends the lookups whose time or work is
    /// over. A reading before the last one gives false and changes nothing.
    pub fn step(&mut self, now: Time) -> bool {
        let now_ms = now.as_millis();
        if now_ms < self.opened {
            return false;
        }
        let at = now_ms - self.opened;
        if at < self.now {
            return false;
        }
        self.now = at;
        let rows = self.lookups.as_mut();
        let mut slot = 0;
        while slot < rows.len() {
            if let Some(why) = lookup::over(&rows[slot], at) {
                rows[slot].state = State::Ended(why);
            }
            slot += 1;
        }
        let links = self.connections.as_mut();
        let mut place = 0;
        while place < links.len() {
            let link = links[place].link;
            if let Link::Opening { deadline } = link {
                if deadline <= at {
                    links[place].link = Link::Free;
                }
            }
            place += 1;
        }
        true
    }

    /// Takes a reply that came at `now` on `route`, after what is due then. A
    /// reply at its lookup's deadline comes too late.
    ///
    /// # Errors
    ///
    /// [`Refused`] when [`step`](Self::step) would refuse `now`.
    pub fn take_below(
        &mut self,
        now: Time,
        route: Route,
        reply: Message<'_>,
    ) -> Result<Taken, Refused> {
        if !self.step(now) {
            return Err(Refused);
        }
        Ok(match self.answered(&route, reply) {
            Some((slot, attempt)) => self.reply(slot, attempt, reply),
            None => Taken::Unmatched,
        })
    }

    /// Takes what the program has to say, at the time of the last reading.
    pub fn take_above(&mut self, input: Application<'_>) -> Answer {
        match input {
            Application::Lookup(lookup) => self.lookup(lookup),
            Application::Cancel(handle) => match self.with_handle(handle) {
                Some(slot) => {
                    self.lookups.as_mut()[slot].state = State::Free;
                    Answer::Consumed
                }
                None => Answer::Refused,
            },
            Application::ReduceUdp { handle, bytes } => self.reduce_udp(handle, bytes),
            Application::Entropy(draw) => match self.draw {
                Some(_) => Answer::Busy,
                None => {
                    self.draw = Some(draw);
                    Answer::Consumed
                }
            },
            Application::Connected { key, local, remote } => {
                if connections::with_key(self.connections.as_ref(), key).is_some() {
                    return Answer::Refused;
                }
                self.opened_or_not(&local, &remote, Link::Open { key })
            }
            Application::ConnectFailed { local, remote } => {
                self.opened_or_not(&local, &remote, Link::Free)
            }
            Application::Closed(key) => self.closed(key, Link::Free),
            Application::Abort(key) => self.closed(key, Link::Closing { key }),
        }
    }

    /// The next thing to do, or `None` when there is nothing until the next
    /// input or [`wake`](Self::wake). A lookup that is over ends before another
    /// one asks.
    pub fn give(&mut self) -> Option<Output> {
        let ended = self.next_end();
        if ended.is_some() {
            return ended;
        }
        let mut slot = 0;
        while slot < self.lookups.as_ref().len() {
            let row = &self.lookups.as_ref()[slot];
            if matches!(row.state, State::Live) & (row.next <= self.now) {
                let output = self.act(slot);
                if output.is_some() {
                    return output;
                }
            }
            slot += 1;
        }
        self.next_close()
    }

    /// Gives the next lookup that is over, and frees its handle.
    fn next_end(&mut self) -> Option<Output> {
        let mut slot = 0;
        while slot < self.lookups.as_ref().len() {
            let row = &mut self.lookups.as_mut()[slot];
            let ended = match row.state {
                State::Free => None,
                State::Ended(why) => Some(why),
                State::Live => lookup::over(row, self.now),
            };
            if let Some(why) = ended {
                row.state = State::Free;
                return Some(Output::Failed {
                    handle: row.handle,
                    why,
                });
            }
            slot += 1;
        }
        None
    }

    /// Closes the next connection to close: one the program gave up, or one
    /// that serves no lookup.
    fn next_close(&mut self) -> Option<Output> {
        let mut at = 0;
        while at < self.connections.as_ref().len() {
            let row = self.connections.as_ref()[at];
            let close = match row.link {
                Link::Free | Link::Opening { .. } => None,
                Link::Closing { key } => Some(key),
                Link::Open { key } => {
                    if self.serves(key, &row.remote) {
                        None
                    } else {
                        Some(key)
                    }
                }
            };
            if let Some(key) = close {
                self.connections.as_mut()[at].link = Link::Free;
                return Some(Output::Close { key });
            }
            at += 1;
        }
        None
    }

    /// Whether a lookup has a query in flight on the connection `key` to
    /// `remote`, or may send one there.
    fn serves(&self, key: u64, remote: &Endpoint) -> bool {
        let rows = self.lookups.as_ref();
        let mut slot = 0;
        while slot < rows.len() {
            if matches!(rows[slot].state, State::Live) & rows[slot].tcp {
                if lookup::has_server(self.servers_of(slot), remote)
                    | lookup::on_connection(self.attempts_of(slot), key)
                {
                    return true;
                }
            }
            slot += 1;
        }
        false
    }

    /// The row that holds this handle.
    fn with_handle(&self, handle: u64) -> Option<usize> {
        let rows = self.lookups.as_ref();
        let mut at = 0;
        while at < rows.len() {
            if !matches!(rows[at].state, State::Free) & (rows[at].handle == handle) {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// The first free row.
    fn free_row(&self) -> Option<usize> {
        let rows = self.lookups.as_ref();
        let mut at = 0;
        while at < rows.len() {
            if matches!(rows[at].state, State::Free) {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Takes in a lookup (RFC 1034 section 5.2.1). A transfer is none (RFC 1035
    /// section 3.2.3).
    fn lookup(&mut self, asked: Lookup<'_>) -> Answer {
        let transfer = (asked.question.qtype == 251) | (asked.question.qtype == 252);
        if transfer | !servers_sound(asked.servers, self.settings.servers) {
            return Answer::Refused;
        }
        if self.with_handle(asked.handle).is_some() {
            return Answer::Refused;
        }
        match self.free_row() {
            None => Answer::Busy,
            Some(slot) => {
                self.begin(slot, asked);
                Answer::Consumed
            }
        }
    }

    /// Starts the lookup in a free row. A server that no address of this host
    /// fits starts out removed.
    fn begin(&mut self, slot: usize, asked: Lookup<'_>) {
        let first = slot * self.settings.servers;
        let deadline = asked
            .deadline
            .as_micros()
            .div_ceil(1000)
            .saturating_sub(self.opened);
        let most = self.now.saturating_add(self.settings.lookup_most_ms());
        let servers = asked.servers;
        let mut at = 0;
        while at < servers.len() {
            let server = servers[at];
            let local = local_for(self.addresses.as_ref(), &server);
            self.servers.as_mut()[first + at] = ServerRow {
                remote: server.remote,
                local: match local {
                    Some(address) => address,
                    None => NO_ENDPOINT.address,
                },
                removed: local.is_none(),
                ..ServerRow::EMPTY
            };
            at += 1;
        }
        self.lookups.as_mut()[slot] = LookupRow {
            state: State::Live,
            handle: asked.handle,
            question: asked.question,
            deadline: if deadline < most { deadline } else { most },
            mode: asked.edns,
            tcp_first: asked.tcp_first,
            servers: servers.len(),
            attempts: 0,
            next: self.now,
            remaining: self.settings.work,
            tcp: asked.tcp_first,
            edns: !matches!(asked.edns, EdnsMode::Off),
            udp_bytes: self.settings.udp_reply_bytes,
            middle_size_tried: false,
            preferred: None,
        };
    }

    fn reduce_udp(&mut self, handle: u64, bytes: u16) -> Answer {
        let Some(slot) = self.with_handle(handle) else {
            return Answer::Refused;
        };
        let (now, most) = (self.now, self.settings.udp_reply_bytes);
        let row = &mut self.lookups.as_mut()[slot];
        if !matches!(row.state, State::Live) | !lookup::may_reduce(row, now, bytes, most) {
            return Answer::Refused;
        }
        row.udp_bytes = bytes;
        self.spend(slot);
        Answer::Consumed
    }

    /// One unit of the lookup's work, if any is left.
    fn spend(&mut self, slot: usize) {
        let row = &mut self.lookups.as_mut()[slot];
        if row.remaining > 0 {
            row.remaining -= 1;
        }
    }

    /// A connection that was being opened is now `link`.
    fn opened_or_not(&mut self, local: &Address, remote: &Endpoint, link: Link) -> Answer {
        match connections::being_opened(self.connections.as_ref(), local, remote) {
            Some(at) => {
                self.connections.as_mut()[at].link = link;
                Answer::Consumed
            }
            None => Answer::Refused,
        }
    }

    /// The open connection `key` is gone: its place becomes `after`. Its
    /// queries are forgotten.
    fn closed(&mut self, key: u64, after: Link) -> Answer {
        let Some(at) = connections::with_key(self.connections.as_ref(), key) else {
            return Answer::Refused;
        };
        if self.connections.as_ref()[at].open().is_none() {
            return Answer::Refused;
        }
        self.connections.as_mut()[at].link = after;
        let rows = self.lookups.as_mut();
        let mut slot = 0;
        while slot < rows.len() {
            let first = slot * self.settings.work;
            let own = &mut self.attempts.as_mut()[first..first + self.settings.work];
            lookup::forget(&mut rows[slot], own, key, self.now);
            slot += 1;
        }
        Answer::Consumed
    }

    /// The lookup's servers.
    fn servers_of(&self, slot: usize) -> &[ServerRow] {
        let first = slot * self.settings.servers;
        &self.servers.as_ref()[first..first + self.lookups.as_ref()[slot].servers]
    }

    /// The lookup's queries in flight.
    fn attempts_of(&self, slot: usize) -> &[Attempt] {
        let first = slot * self.settings.work;
        &self.attempts.as_ref()[first..first + self.lookups.as_ref()[slot].attempts]
    }

    /// Lets a lookup act that is due.
    fn act(&mut self, slot: usize) -> Option<Output> {
        let row = &self.lookups.as_ref()[slot];
        let servers = self.servers_of(slot);
        let sends = self.settings.sends_per_server;
        let over = lookup::round_over(servers, row.tcp, sends);
        if lookup::first_next(row, servers, sends, over).is_none() {
            let handle = row.handle;
            self.lookups.as_mut()[slot].state = State::Free;
            return Some(Output::Failed {
                handle,
                why: Failure::NoServers,
            });
        }
        if row.tcp {
            self.act_tcp(slot, over)
        } else {
            self.act_udp(slot, over)
        }
    }

    /// Sends the next query over UDP, to the first server whose own wait is
    /// over, when there is a draw. A draw whose port cannot be used is dropped
    /// (RFC 5452 section 9.2).
    fn act_udp(&mut self, slot: usize, over: bool) -> Option<Output> {
        let row = &self.lookups.as_ref()[slot];
        let sends = self.settings.sends_per_server;
        let server = match lookup::first_ready(row, self.servers_of(slot), sends, over, self.now) {
            Ok(server) => server,
            Err(earliest) => {
                self.lookups.as_mut()[slot].next = earliest;
                return None;
            }
        };
        let Some(draw) = self.draw else {
            return None;
        };
        let low = (draw.port != 53) & (draw.port < 1024);
        if low | holds(self.ports.as_ref(), draw.port) | self.port_taken(draw.port) {
            self.draw = None;
            return None;
        }
        let row = self.servers_of(slot)[server];
        let route = Route::Udp {
            local: Endpoint {
                address: row.local,
                port: draw.port,
            },
            remote: row.remote,
        };
        // RFC 1035 section 7.2: 50% above the expected round trip, within the
        // bounds of RFC 1123 section 6.1.3.3.
        let expected = match round_trips::mean(self.round_trips.as_ref(), &row.local, &row.remote) {
            Some(mean) => mean,
            None => self.settings.first_round_trip_ms,
        };
        let wait = expected + (expected + 1) / 2;
        let wait = if wait < self.settings.retry_least_ms {
            self.settings.retry_least_ms
        } else if wait > RETRY_MOST_MS {
            RETRY_MOST_MS
        } else {
            wait
        };
        Some(self.send(slot, server, route, draw, wait))
    }

    /// Sends the next query over TCP, on the first open connection to a server
    /// that can be next, when there is a draw. Without such a connection it
    /// asks for one, unless one is being opened. When there is no place for it,
    /// a connection that is not in use gives up its own.
    /// A draw whose ID is in use on the connection is dropped (RFC 7766
    /// section 6.2.1).
    fn act_tcp(&mut self, slot: usize, over: bool) -> Option<Output> {
        let row = &self.lookups.as_ref()[slot];
        let sends = self.settings.sends_per_server;
        let servers = self.servers_of(slot);
        let links = self.connections.as_ref();
        let mut opening = false;
        let mut at = 0;
        while at < servers.len() {
            if lookup::is_next(row, servers, at, sends, over) {
                match connections::way_to(links, &servers[at].remote) {
                    Way::Open(key) => {
                        let Some(draw) = self.draw else {
                            return None;
                        };
                        if self.id_taken(key, draw.id) {
                            self.draw = None;
                            return None;
                        }
                        let wait = self.settings.tcp_wait_ms;
                        return Some(self.send(slot, at, Route::Tcp { key }, draw, wait));
                    }
                    Way::Opening => opening = true,
                    Way::None => {}
                }
            }
            at += 1;
        }
        if opening {
            return None;
        }
        let Some(server) = lookup::first_next(row, servers, sends, over) else {
            return None;
        };
        match connections::free(links) {
            Some(place) => Some(self.connect(slot, server, place)),
            None => match self.out_of_use() {
                Some(key) => {
                    let _ = self.closed(key, Link::Free);
                    Some(Output::Close { key })
                }
                None => None,
            },
        }
    }

    /// The first open connection that is not in use.
    fn out_of_use(&self) -> Option<u64> {
        let links = self.connections.as_ref();
        let mut at = 0;
        while at < links.len() {
            if let Some(key) = links[at].open() {
                if !self.in_use(key, &links[at].remote) {
                    return Some(key);
                }
            }
            at += 1;
        }
        None
    }

    /// Whether a lookup still waits for a reply on the connection `key`, or can
    /// ask its server `remote` next.
    fn in_use(&self, key: u64, remote: &Endpoint) -> bool {
        let rows = self.lookups.as_ref();
        let (sends, wait) = (self.settings.sends_per_server, self.settings.tcp_wait_ms);
        let mut slot = 0;
        while slot < rows.len() {
            let row = &rows[slot];
            if matches!(row.state, State::Live) & row.tcp {
                let servers = self.servers_of(slot);
                let over = lookup::round_over(servers, true, sends);
                if lookup::can_ask(row, servers, remote, sends, over)
                    | lookup::waits(self.attempts_of(slot), key, self.now, wait)
                {
                    return true;
                }
            }
            slot += 1;
        }
        false
    }

    /// Asks for a connection, for one unit of the lookup's work.
    fn connect(&mut self, slot: usize, server: usize, place: usize) -> Output {
        let row = self.servers_of(slot)[server];
        self.connections.as_mut()[place] = ConnectionRow {
            link: Link::Opening {
                deadline: self.now + self.settings.tcp_wait_ms,
            },
            local: row.local,
            remote: row.remote,
        };
        self.spend(slot);
        Output::Connect {
            handle: self.lookups.as_ref()[slot].handle,
            local: row.local,
            remote: row.remote,
        }
    }

    /// The query of the lookup to its server at place `server`, with the draw,
    /// which is used up.
    fn send(&mut self, slot: usize, server: usize, route: Route, draw: Draw, wait: u64) -> Output {
        self.draw = None;
        let row = &mut self.lookups.as_mut()[slot];
        let opt = if row.edns { Some(row.udp_bytes) } else { None };
        let (first, work) = (slot * self.settings.servers, slot * self.settings.work);
        let attempt = Attempt {
            route,
            draw,
            opt,
            sent: self.now,
            server,
        };
        lookup::record(
            row,
            &mut self.servers.as_mut()[first..first + row.servers],
            &mut self.attempts.as_mut()[work..work + self.settings.work],
            attempt,
            wait,
            self.settings.sends_per_server,
        );
        Output::Query {
            handle: row.handle,
            route,
            id: draw.id,
            question: Question {
                name: row.question.name.with_case(&draw.case),
                ..row.question
            },
            opt,
        }
    }

    /// Whether a query in flight went from this port (RFC 5452 section 9.2).
    fn port_taken(&self, port: u16) -> bool {
        let rows = self.lookups.as_ref();
        let mut slot = 0;
        while slot < rows.len() {
            if matches!(rows[slot].state, State::Live) {
                if lookup::from_port(self.attempts_of(slot), port) {
                    return true;
                }
            }
            slot += 1;
        }
        false
    }

    /// Whether a query in flight on the connection `key` has this ID.
    fn id_taken(&self, key: u64, id: u16) -> bool {
        let rows = self.lookups.as_ref();
        let mut slot = 0;
        while slot < rows.len() {
            if matches!(rows[slot].state, State::Live) {
                if lookup::with_id(self.attempts_of(slot), key, id) {
                    return true;
                }
            }
            slot += 1;
        }
        false
    }

    /// The lookup and the place of its query that `reply` answers: a response
    /// to a standard query (RFC 1035 section 4.1.1) that fits the query.
    fn answered(&self, route: &Route, reply: Message<'_>) -> Option<(usize, usize)> {
        if !reply.response() | (reply.opcode() != 0) {
            return None;
        }
        let rows = self.lookups.as_ref();
        let mut slot = 0;
        while slot < rows.len() {
            if matches!(rows[slot].state, State::Live) {
                let attempts = self.attempts_of(slot);
                if let Some(at) = lookup::answered(attempts, route, reply, &rows[slot].question) {
                    return Some((slot, at));
                }
            }
            slot += 1;
        }
        None
    }

    /// What `reply` does to the lookup whose query at place `at` it answers.
    fn reply(&mut self, slot: usize, at: usize, reply: Message<'_>) -> Taken {
        let row = &self.lookups.as_ref()[slot];
        let (edns, required) = (row.edns, matches!(row.mode, EdnsMode::Required));
        let attempt = self.attempts_of(slot)[at];
        if reply.truncated() {
            if attempt.route.is_udp() {
                return self.again_over_tcp(slot, attempt.server);
            }
            return self.end(slot, Failure::Truncated);
        }
        // RFC 6891 sections 6.1.3 and 6.2.2.
        let rcode = reply.full_rcode();
        let refused = !reply.has_opt() & ((rcode == 1) | (rcode == 4) | required);
        if edns & ((rcode == 16) | refused) {
            if required {
                return self.end(slot, Failure::EdnsUnavailable);
            }
            return self.again_without_edns(slot, attempt.server);
        }
        if (rcode != 0) & (rcode != 3) {
            return self.server_fault(slot, at);
        }
        if let Route::Udp { local, remote } = attempt.route {
            self.oldest = round_trips::remember(
                self.round_trips.as_mut(),
                self.oldest,
                local.address,
                remote,
                self.now - attempt.sent,
            );
        }
        match reply.found(&self.lookups.as_ref()[slot].question) {
            Found::Data(name) => {
                let row = &mut self.lookups.as_mut()[slot];
                row.state = State::Free;
                Taken::Answer {
                    handle: row.handle,
                    name,
                }
            }
            Found::NameError => self.end(slot, Failure::NameError),
            Found::NoData => self.end(slot, Failure::NoData),
            Found::Loop => self.end(slot, Failure::AliasLoop),
            Found::LeadsTo(name) => self.follow(slot, name),
            Found::Bizarre => self.server_fault(slot, at),
        }
    }

    /// The lookup ends without data. [`give`](Self::give) says why.
    fn end(&mut self, slot: usize, why: Failure) -> Taken {
        self.lookups.as_mut()[slot].state = State::Ended(why);
        Taken::Ended
    }

    /// Goes on at the name an alias led to.
    fn follow(&mut self, slot: usize, name: Name) -> Taken {
        let first = slot * self.settings.servers;
        let row = &mut self.lookups.as_mut()[slot];
        let servers = &mut self.servers.as_mut()[first..first + row.servers];
        lookup::follow(row, servers, name, self.now);
        Taken::Again
    }

    /// Asks again over TCP, the server that cut its reply short first while it
    /// may be asked there (RFC 2181 section 9, RFC 7766 section 5).
    fn again_over_tcp(&mut self, slot: usize, server: usize) -> Taken {
        let sends = self.settings.sends_per_server;
        let keep = lookup::eligible(&self.servers_of(slot)[server], true, sends);
        let row = &mut self.lookups.as_mut()[slot];
        row.tcp = true;
        row.preferred = if keep { Some(server) } else { None };
        row.attempts = 0;
        row.next = self.now;
        self.spend(slot);
        Taken::Again
    }

    /// Asks again without EDNS, in a new round. The server that replied can be
    /// asked at once: a query is only repeated to one that did not reply (RFC
    /// 1035 section 7.2).
    fn again_without_edns(&mut self, slot: usize, server: usize) -> Taken {
        let first = slot * self.settings.servers;
        let row = &mut self.lookups.as_mut()[slot];
        row.edns = false;
        row.preferred = None;
        row.attempts = 0;
        row.next = self.now;
        let servers = &mut self.servers.as_mut()[first..first + row.servers];
        lookup::new_round(servers);
        servers[server].next = self.now;
        self.spend(slot);
        Taken::Again
    }

    /// The server that answered the query at place `at` failed: the lookup asks
    /// the others, if one is left (RFC 1035 section 7.2). It does so now when
    /// that was its last query, which else keeps its wait.
    fn server_fault(&mut self, slot: usize, at: usize) -> Taken {
        let server = self.attempts_of(slot)[at].server;
        let (first, work) = (slot * self.settings.servers, slot * self.settings.work);
        self.servers.as_mut()[first + server].removed = true;
        if !lookup::one_left(self.servers_of(slot)) {
            return self.end(slot, Failure::NoServers);
        }
        let row = &mut self.lookups.as_mut()[slot];
        row.preferred = None;
        if at + 1 == row.attempts {
            row.next = self.now;
        }
        let attempts = &mut self.attempts.as_mut()[work..work + self.settings.work];
        lookup::leave(row, attempts, at);
        self.spend(slot);
        Taken::Again
    }
}

/// The earlier of a wake and a moment, `None` being never.
const fn earlier(wake: Option<u64>, at: u64) -> Option<u64> {
    match wake {
        Some(first) if first <= at => wake,
        _ => Some(at),
    }
}

#[cfg(feature = "explore")]
use super::StreamMutation;
use super::{Decoded, KeyLog, Observed, Place, Present};
use fictionet::stdlib::layer::Termination;
use fictionet::stdlib::network::Transport;
use std::sync::Arc;

/// Inputs to a protocol matcher. Ports are in conversation order.
/// `first` is a bounded prefix.
#[derive(Clone, Copy, Debug)]
pub struct Selection<'a> {
    /// The transport carrying these bytes: an ordered TCP byte stream, or
    /// UDP datagrams, each read whole.
    pub transport: Transport,
    /// The conversation's two ports. TCP endpoints sort by address, then
    /// port; UDP endpoints are in the order of the conversation's first
    /// datagram, its source first. Direction zero sends from the first
    /// port to the second.
    pub ports: (u16, u16),
    /// First bytes of the direction currently being identified.
    pub first: &'a [u8],
    /// Protocol named by the serving connection, when known.
    pub protocol: Option<&'a str>,
    /// The negotiated TLS ALPN.
    pub alpn: Option<&'a str>,
}

/// A protocol matcher's decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Match {
    /// Select this protocol.
    Yes,
    /// More prefix bytes could identify this protocol. UDP treats this
    /// as `No` because a datagram cannot grow.
    More,
    /// This protocol does not match.
    No,
}

/// A selected conversation. Implement this only for protocols needing
/// shared session state or typed inputs, such as TLS. Byte decoders use
/// [`Registry::register`] and [`Observed`] directly.
pub trait Protocol: Send {
    /// Processes ordered bytes in one direction. `reverse` selects the
    /// second direction.
    fn data(&mut self, reverse: bool, bytes: &[u8], at: Place, packet: &mut Decoded);
    /// Whether this direction holds part of a message.
    fn waiting(&self, reverse: bool) -> bool;
    /// Discards state invalidated by missing bytes in this direction.
    fn lost(&mut self, reverse: bool);
    /// Ends a stream direction: nothing more comes this way. A clean end
    /// ([`Termination::Fin`]) finishes what the direction held, so a
    /// message read to the end of the stream completes and a message cut
    /// short is reported. Any other end means what the direction waited
    /// for will never come. The default discards it, as for missing bytes.
    fn end(&mut self, reverse: bool, how: Termination, _packet: &mut Decoded) {
        if !how.is_clean() {
            self.lost(reverse);
        }
    }
    /// Processes one whole datagram in one direction, empty ones included.
    /// A datagram's end is not the end of the conversation: the
    /// conversation's later datagrams, both ways, come to the same
    /// protocol, which keeps what it needs across them, such as which
    /// answers match which questions. The default reads the datagram as
    /// one run of bytes and ends that direction, which suits a protocol
    /// that reads a single datagram. Decoders registered with
    /// [`Registry::register`] read each datagram with new decoders.
    fn datagram(&mut self, reverse: bool, bytes: &[u8], at: Place, packet: &mut Decoded) {
        self.data(reverse, bytes, at, packet);
        self.end(reverse, Termination::Fin, packet);
    }
}

/// What a session factory gets besides the selection: the registry, to
/// select protocols inside the session, and the capture's TLS secrets.
#[derive(Clone, Copy, Debug)]
pub struct Context<'a> {
    /// The registry that selected this protocol, with every registration.
    pub registry: &'a Registry,
    /// The TLS secrets of the capture the conversation belongs to.
    pub keys: &'a KeyLog,
}

type Matcher = dyn Fn(Selection<'_>) -> Match + Send + Sync;
type Factory = dyn Fn(Selection<'_>, Context<'_>) -> Box<dyn Protocol> + Send + Sync;
struct Entry {
    name: String,
    matches: Box<Matcher>,
    make: Box<Factory>,
}

/// Protocol factories used by a [`Dissector`](super::Dissector).
///
/// `default()` registers the built-ins. `new()` starts empty. Later
/// registrations take precedence. A matcher returning [`Match::More`]
/// postpones lower-priority TCP matchers. [`Conversation`](super::Conversation)
/// rejects the conversation if that matcher still returns `More` at 64
/// prefix bytes in a direction. It does not fall through to other matchers.
/// For UDP it acts as `No`: a datagram cannot grow. Explicit selection
/// bypasses matchers only for the chosen transport.
///
/// A registry is configuration only. It holds no capture's state, so one
/// registry can serve as the template for many captures.
#[derive(Clone)]
pub struct Registry {
    entries: Vec<Arc<Entry>>,
    choice: [Option<String>; 2],
}

impl std::fmt::Debug for Registry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Registry")
            .field(
                "names",
                &self.entries.iter().map(|e| &e.name).collect::<Vec<_>>(),
            )
            .field("choice", &self.choice)
            .finish()
    }
}

impl Default for Registry {
    fn default() -> Self {
        let mut registry = Self::new();
        super::app::register(&mut registry);
        registry
    }
}

impl Registry {
    /// Creates a registry with no protocols.
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            choice: [None, None],
        }
    }

    /// Returns the registered names in registration order, oldest first.
    /// Each name appears once. Replacing a name moves it to the end.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.entries.iter().map(|entry| entry.name.as_str())
    }

    /// Registers a byte decoder pair. Both directions use the same public
    /// adapter. The factory runs once per conversation or UDP datagram.
    pub fn register<D>(
        &mut self,
        name: &str,
        matches: impl Fn(Selection<'_>) -> Match + Send + Sync + 'static,
        make: impl Fn(Selection<'_>) -> [D; 2] + Send + Sync + 'static,
    ) where
        D: Present + Send + 'static,
        D::Error: Clone + Send,
    {
        self.register_with_buffer(name, matches, 0, make);
    }

    /// Registers a decoder pair with bounded input read-ahead. This is
    /// useful for capture framers that can display a complete large item
    /// already in a packet. A zero limit uses each decoder's capacity.
    pub fn register_with_buffer<D>(
        &mut self,
        name: &str,
        matches: impl Fn(Selection<'_>) -> Match + Send + Sync + 'static,
        limit: usize,
        make: impl Fn(Selection<'_>) -> [D; 2] + Send + Sync + 'static,
    ) where
        D: Present + Send + 'static,
        D::Error: Clone + Send,
    {
        let make: Arc<Make<D>> = Arc::new(make);
        self.register_protocol(name, matches, move |selection, _| {
            Box::new(Pair::with_factory(selection, limit, make.clone()))
        });
    }

    /// Registers a session factory through the same selection mechanism
    /// as a byte decoder. A duplicate name replaces its earlier factory.
    /// The factory's [`Context`] has this registry, including all user
    /// registrations, and the capture's key log. Clone both to select
    /// protocols inside a session such as TLS.
    pub fn register_protocol(
        &mut self,
        name: &str,
        matches: impl Fn(Selection<'_>) -> Match + Send + Sync + 'static,
        make: impl Fn(Selection<'_>, Context<'_>) -> Box<dyn Protocol> + Send + Sync + 'static,
    ) {
        self.entries.retain(|entry| entry.name != name);
        self.entries.push(Arc::new(Entry {
            name: name.to_owned(),
            matches: Box::new(matches),
            make: Box::new(make),
        }));
    }

    /// Selects a registered name for subsequent conversations on `transport`.
    /// Returns false for an unknown name and leaves the choice unchanged.
    pub fn choose(&mut self, transport: Transport, name: &str) -> bool {
        if !self.entries.iter().any(|entry| entry.name == name) {
            return false;
        }
        self.choice[transport as usize] = Some(name.to_owned());
        true
    }

    /// Restores selection by matchers for `transport`.
    pub fn automatic(&mut self, transport: Transport) {
        self.choice[transport as usize] = None;
    }

    /// Returns the selected name, or the decision to wait or reject.
    pub fn select(&self, input: Selection<'_>) -> Result<&str, Match> {
        if let Some(name) = &self.choice[input.transport as usize] {
            return Ok(name);
        }
        if let Some(entry) = input
            .protocol
            .and_then(|name| self.entries.iter().rev().find(|entry| entry.name == name))
        {
            return Ok(&entry.name);
        }
        for entry in self.entries.iter().rev() {
            match (entry.matches)(input) {
                Match::Yes => return Ok(&entry.name),
                Match::More if input.transport == Transport::Tcp => return Err(Match::More),
                Match::More | Match::No => {}
            }
        }
        Err(Match::No)
    }

    /// Instantiates the selected conversation of a capture with `keys`.
    /// Returns `More` while a TCP matcher needs prefix bytes, or `No` when
    /// nothing matches.
    pub fn open(&self, input: Selection<'_>, keys: &KeyLog) -> Result<Box<dyn Protocol>, Match> {
        let name = self.select(input)?;
        let context = Context {
            registry: self,
            keys,
        };
        self.entries
            .iter()
            .find(|e| e.name == name)
            .map(|e| (e.make)(input, context))
            .ok_or(Match::No)
    }
}

type Make<D> = dyn Fn(Selection<'_>) -> [D; 2] + Send + Sync;

/// Ends `dir` in `packet`, which is not the packet its last bytes came in,
/// or no packet: the end of a stream comes with its FIN, or with the end
/// of the capture. What the end completes gets a buffer of its own, since
/// the offsets its bytes had in their packet are not offsets in this one.
fn end_elsewhere<D: Present>(dir: &mut Observed<D>, packet: &mut Decoded)
where
    D::Error: Clone,
{
    dir.placement().packet(Place::default());
    dir.end(packet);
}

/// A registered decoder pair: one decoder for each direction of a stream,
/// and the factory and selection that make new ones for each datagram.
pub struct Pair<D: Present> {
    #[cfg(feature = "explore")]
    mutation: StreamMutation,
    dirs: [Option<Observed<D>>; 2],
    make: Arc<Make<D>>,
    limit: usize,
    transport: Transport,
    ports: (u16, u16),
    protocol: Option<String>,
    alpn: Option<String>,
}

/// Retained state of a registered pair, excluding its fixed decoder factory.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PairSnapshot<D: Present>
where
    D::Error: Clone + std::fmt::Debug + Eq + std::hash::Hash,
{
    #[cfg(feature = "explore")]
    mutation: StreamMutation,
    dirs: [Option<super::ObservedSnapshot<D>>; 2],
    limit: usize,
    transport: Transport,
    ports: (u16, u16),
    protocol: Option<String>,
    alpn: Option<String>,
}

impl<D: Present> Pair<D> {
    /// Selects a production boundary mutation for both directions.
    #[cfg(feature = "explore")]
    pub fn with_mutation(mut self, mutation: StreamMutation) -> Self {
        self.mutation = mutation;
        self.dirs = self
            .dirs
            .map(|dir| dir.map(|dir| dir.with_mutation(mutation)));
        self
    }
    /// Creates the same pair used by registry decoder registrations.
    pub fn new(
        selection: Selection<'_>,
        limit: usize,
        make: impl Fn(Selection<'_>) -> [D; 2] + Send + Sync + 'static,
    ) -> Self {
        Self::with_factory(selection, limit, Arc::new(make))
    }

    fn with_factory(selection: Selection<'_>, limit: usize, make: Arc<Make<D>>) -> Self {
        let dirs = make(selection).map(|d| Some(Observed::with_buffer(d, limit)));
        Self {
            #[cfg(feature = "explore")]
            mutation: StreamMutation::Correct,
            dirs,
            make,
            limit,
            transport: selection.transport,
            ports: selection.ports,
            protocol: selection.protocol.map(str::to_owned),
            alpn: selection.alpn.map(str::to_owned),
        }
    }

    /// Copies both readers and all retained selection metadata.
    pub fn exploration_key(&self) -> PairSnapshot<D>
    where
        D: Clone,
        D::Error: Clone + std::fmt::Debug + Eq + std::hash::Hash,
    {
        PairSnapshot {
            #[cfg(feature = "explore")]
            mutation: self.mutation,
            dirs: self
                .dirs
                .each_ref()
                .map(|dir| dir.as_ref().map(Observed::exploration_key)),
            limit: self.limit,
            transport: self.transport,
            ports: self.ports,
            protocol: self.protocol.clone(),
            alpn: self.alpn.clone(),
        }
    }
}

impl<D: Present + Send> Protocol for Pair<D>
where
    D::Error: Clone + Send,
{
    fn data(&mut self, reverse: bool, bytes: &[u8], at: Place, packet: &mut Decoded) {
        if let Some(dir) = self
            .dirs
            .get_mut(usize::from(reverse))
            .and_then(Option::as_mut)
        {
            dir.data(bytes, at, packet);
        }
    }
    fn waiting(&self, reverse: bool) -> bool {
        self.dirs
            .get(usize::from(reverse))
            .and_then(Option::as_ref)
            .is_some_and(Observed::waiting)
    }
    fn lost(&mut self, reverse: bool) {
        if let Some(slot) = self.dirs.get_mut(usize::from(reverse)) {
            *slot = slot.take().map(Observed::reset);
        }
    }
    fn end(&mut self, reverse: bool, how: Termination, packet: &mut Decoded) {
        #[cfg(feature = "explore")]
        let how = match (self.mutation, how.is_clean()) {
            (StreamMutation::DiscardFin, true) => Termination::Reset,
            (StreamMutation::FinishReset, false) => Termination::Fin,
            _ => how,
        };
        if !how.is_clean() {
            return self.lost(reverse);
        }
        if let Some(dir) = self
            .dirs
            .get_mut(usize::from(reverse))
            .and_then(Option::as_mut)
        {
            #[cfg(feature = "explore")]
            if self.mutation == StreamMutation::KeepPlacement {
                dir.end(packet);
                return;
            }
            end_elsewhere(dir, packet);
        }
    }
    /// Reads the datagram with a new decoder, made by the factory as for a
    /// conversation starting with it, and ends that decoder.
    fn datagram(&mut self, reverse: bool, bytes: &[u8], at: Place, packet: &mut Decoded) {
        let [forward, back] = (self.make)(Selection {
            transport: self.transport,
            ports: self.ports,
            first: bytes.get(..bytes.len().min(64)).unwrap_or_default(),
            protocol: self.protocol.as_deref(),
            alpn: self.alpn.as_deref(),
        });
        let mut dir = Observed::with_buffer(if reverse { back } else { forward }, self.limit);
        dir.data(bytes, at, packet);
        dir.end(packet);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::stdlib::dissect::protocols::Modbus;

    fn input(ports: (u16, u16), first: &[u8]) -> Selection<'_> {
        Selection {
            transport: Transport::Tcp,
            ports,
            first,
            protocol: None,
            alpn: None,
        }
    }

    #[test]
    fn service_names_precede_matchers_and_unknown_names_use_ports() {
        let registry = Registry::default();
        assert_eq!(
            registry.select(Selection {
                protocol: Some("http1"),
                ..input((40000, 53), b"GET /")
            }),
            Ok("http1")
        );
        assert_eq!(
            registry.select(Selection {
                protocol: Some("unknown"),
                ..input((40000, 53), b"GET /")
            }),
            Ok("dns")
        );
    }

    #[test]
    fn selects_ports_prefixes_and_an_explicit_name() {
        let mut registry = Registry::new();
        registry.register(
            "port",
            |s| {
                if s.ports.0 == 42 || s.ports.1 == 42 {
                    Match::Yes
                } else {
                    Match::No
                }
            },
            |_| [Modbus::new(true), Modbus::new(false)],
        );
        registry.register(
            "prefix",
            |s| {
                if s.first.starts_with(b"tiny") {
                    Match::Yes
                } else if b"tiny".starts_with(s.first) {
                    Match::More
                } else {
                    Match::No
                }
            },
            |_| [Modbus::new(true), Modbus::new(false)],
        );
        assert_eq!(registry.select(input((9, 42), b"other")), Ok("port"));
        assert_eq!(registry.select(input((9, 10), b"tiny!")), Ok("prefix"));
        assert_eq!(registry.select(input((9, 42), b"ti")), Err(Match::More));
        assert_eq!(registry.select(input((9, 10), b"other")), Err(Match::No));
        assert!(registry.choose(Transport::Tcp, "port"));
        assert_eq!(registry.select(input((9, 10), b"tiny!")), Ok("port"));
        assert!(!registry.choose(Transport::Tcp, "missing"));
        assert_eq!(registry.select(input((9, 10), b"tiny!")), Ok("port"));
        registry.automatic(Transport::Tcp);
        assert_eq!(registry.select(input((9, 10), b"tiny!")), Ok("prefix"));
    }

    #[test]
    fn transport_choices_and_incomplete_tcp_matchers_do_not_hide_datagrams() {
        let mut registry = Registry::default();
        assert!(registry.choose(Transport::Tcp, "http1"));
        registry.register(
            "short-prefix",
            |_| Match::More,
            |_| [Modbus::new(true), Modbus::new(false)],
        );
        for (ports, name) in [((40000, 53), "dns"), ((67, 68), "dhcp")] {
            let selection = Selection {
                transport: Transport::Udp,
                ..input(ports, &[0])
            };
            assert_eq!(registry.select(selection), Ok(name));
        }
        assert_eq!(registry.select(input((40000, 53), &[0])), Ok("http1"));
        assert!(registry.choose(Transport::Udp, "dns"));
        let selection = Selection {
            transport: Transport::Udp,
            ..input((67, 68), &[0])
        };
        assert_eq!(registry.select(selection), Ok("dns"));
        registry.automatic(Transport::Udp);
        assert_eq!(registry.select(selection), Ok("dhcp"));
        registry.automatic(Transport::Tcp);
        assert_eq!(registry.select(input((40000, 53), &[0])), Err(Match::More));
    }

    #[test]
    fn user_registration_can_replace_a_builtin() {
        let mut registry = Registry::default();
        let original = registry.clone();
        let mut expected: Vec<_> = original.names().filter(|name| *name != "modbus").collect();
        expected.push("modbus");
        registry.register(
            "modbus",
            |_| Match::Yes,
            |_| [Modbus::new(true), Modbus::new(false)],
        );
        assert_eq!(registry.select(input((12, 13), b"")), Ok("modbus"));
        assert_eq!(registry.names().collect::<Vec<_>>(), expected);
        assert_eq!(registry.names().count(), original.names().count());
    }

    #[test]
    fn new_registry_has_no_names() {
        assert_eq!(Registry::new().names().next(), None);
    }
}

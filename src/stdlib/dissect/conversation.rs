use fictionet::stdlib::dissect::{Decoded, KeyLog, Match, Place, Protocol, Registry, Selection};
use fictionet::stdlib::layer::Termination;
use fictionet::stdlib::network::Transport;

/// Selects and drives one ordered byte conversation in both directions.
/// Direction zero sends from the first port to the second. TCP callers use
/// endpoints sorted by address and port; nested streams keep that order.
///
/// Holds at most 64 prefix bytes per direction until a protocol is chosen.
/// Selection flushes both prefixes through the selected public [`Protocol`].
/// Eight unmatched bytes reject the conversation permanently. A matcher still
/// returning [`Match::More`] at 64 bytes also rejects it; lower-priority
/// matchers do not run. Undecided and rejected conversations are not waiting.
pub struct Conversation {
    ports: (u16, u16),
    alpn: Option<String>,
    name: Option<String>,
    registry: Registry,
    keys: KeyLog,
    protocol: Option<Box<dyn Protocol>>,
    prefix: [Vec<u8>; 2],
    prefix_start: [u64; 2],
    /// Bytes were lost in this direction before a protocol was chosen.
    lost_early: [bool; 2],
    /// This direction ended cleanly before a protocol was chosen.
    ended_early: [bool; 2],
    rejected: bool,
}

/// Selection state, excluding the supplied registry, key log and selected protocol.
/// A complete exploration key must include those components separately.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SelectionState {
    ports: (u16, u16),
    alpn: Option<String>,
    name: Option<String>,
    selected: bool,
    prefix: [Vec<u8>; 2],
    prefix_start: [u64; 2],
    lost_early: [bool; 2],
    ended_early: [bool; 2],
    rejected: bool,
}

impl Conversation {
    /// Copies selection state without copying the registered protocol implementations.
    pub fn selection_state(&self) -> SelectionState {
        SelectionState {
            ports: self.ports,
            alpn: self.alpn.clone(),
            name: self.name.clone(),
            selected: self.protocol.is_some(),
            prefix: self.prefix.clone(),
            prefix_start: self.prefix_start,
            lost_early: self.lost_early,
            ended_early: self.ended_early,
            rejected: self.rejected,
        }
    }
    /// Starts automatic or explicit selection using the supplied registry,
    /// for a capture with the TLS secrets in `keys`.
    pub fn new(port_a: u16, port_b: u16, registry: Registry, keys: KeyLog) -> Self {
        Self {
            ports: (port_a, port_b),
            name: None,
            alpn: None,
            registry,
            keys,
            protocol: None,
            prefix: [Vec::new(), Vec::new()],
            prefix_start: [0; 2],
            lost_early: [false; 2],
            ended_early: [false; 2],
            rejected: false,
        }
    }

    /// Supplies the service protocol before bytes arrive.
    pub fn with_protocol(mut self, name: Option<&str>) -> Self {
        self.name = name.map(str::to_owned);
        self
    }

    /// Supplies the negotiated ALPN to matchers for a nested stream.
    /// Call this before feeding any bytes. It does not choose a protocol.
    pub fn with_alpn(mut self, alpn: Option<String>) -> Self {
        self.alpn = alpn;
        self
    }

    /// Whether a chosen protocol holds part of a message in this direction.
    pub fn waiting(&self, dir: bool) -> bool {
        self.protocol.as_ref().is_some_and(|p| p.waiting(dir))
    }

    /// Discards this direction's prefix and tells the selected protocol about
    /// missing bytes. Before selection, the protocol chosen later is told
    /// first. A rejected conversation stays rejected.
    pub fn lost(&mut self, dir: bool) {
        if let Some(protocol) = &mut self.protocol {
            protocol.lost(dir);
        } else if let Some(lost) = self.lost_early.get_mut(usize::from(dir)) {
            *lost = true;
        }
        if let Some(prefix) = self.prefix.get_mut(usize::from(dir)) {
            prefix.clear();
        }
    }

    /// Tells the selected protocol how this direction ended, and appends
    /// what that completes to `d`. Before selection, an end that is not
    /// clean discards the prefix, as [`lost`](Self::lost) does; a clean end
    /// keeps it, and the protocol chosen later is told of the end after
    /// the prefix, so what the end completes is shown then.
    pub fn end(&mut self, dir: bool, how: Termination, d: &mut Decoded) {
        match &mut self.protocol {
            Some(protocol) => protocol.end(dir, how, d),
            None if !how.is_clean() => self.lost(dir),
            None => {
                if let Some(ended) = self.ended_early.get_mut(usize::from(dir)) {
                    *ended = true;
                }
            }
        }
    }

    /// Ends captured bytes and marks a message cut short by an unclean end.
    pub fn end_captured(&mut self, dir: bool, how: Termination, d: &mut Decoded) -> bool {
        let cut = self.waiting(dir);
        self.end(dir, how, d);
        if cut && !how.is_clean() {
            d.tag("incomplete");
        }
        cut
    }

    /// Processes ordered bytes and appends completed messages to `d`.
    /// `place` locates this chunk in the current packet. Earlier prefix bytes
    /// receive reassembly buffers. TLS reads its keys from the
    /// conversation's [`KeyLog`].
    pub fn data(&mut self, dir: bool, bytes: &[u8], place: Place, d: &mut Decoded) {
        if self.rejected {
            return;
        }
        if let Some(protocol) = &mut self.protocol {
            protocol.data(dir, bytes, place, d);
            return;
        }
        let i = usize::from(dir);
        let Some(prefix) = self.prefix.get_mut(i) else {
            return;
        };
        let old = prefix.len();
        if old == 0 {
            self.prefix_start[i] = place.stream_start;
        }
        prefix.extend_from_slice(
            bytes
                .get(..bytes.len().min(64usize.saturating_sub(old)))
                .unwrap_or_default(),
        );
        let selection = Selection {
            transport: Transport::Tcp,
            ports: self.ports,
            first: prefix,
            protocol: self.name.as_deref(),
            alpn: self.alpn.as_deref(),
        };
        match self.registry.open(selection, &self.keys) {
            Ok(mut protocol) => {
                prefix.truncate(old);
                // Selection applies to both directions. Flush every earlier
                // prefix now, including a peer that may never send again.
                for j in [1 - i, i] {
                    if self.lost_early[j] {
                        let tell = true;
                        if tell {
                            protocol.lost(j != 0);
                        }
                    }
                    let held = &mut self.prefix[j];
                    if !held.is_empty() {
                        protocol.data(
                            j != 0,
                            held,
                            Place {
                                stream_start: self.prefix_start[j],
                                len: held.len(),
                                ..Place::default()
                            },
                            d,
                        );
                        held.clear();
                    }
                    if self.ended_early[j] {
                        let tell = true;
                        if tell {
                            protocol.end(j != 0, Termination::Fin, d);
                        }
                    }
                }
                protocol.data(dir, bytes, place, d);
                self.protocol = Some(protocol);
            }
            Err(decision) => {
                if prefix.len() >= 64 || (decision == Match::No && prefix.len() >= 8) {
                    self.rejected = true;
                    self.prefix.iter_mut().for_each(Vec::clear);
                }
            }
        }
    }
}


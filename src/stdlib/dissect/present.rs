use super::{Decoded, Layer};
use fictionet::stdlib::codec::{Decode, Fail, Spans, Stream};

/// What a decoder shows for one item. Ranges supplied by [`fields`](Self::fields)
/// are relative to the item's raw bytes, before placement in a packet.
///
/// Implement this trait on a copied protocol decoder or on your own decoder.
/// Register it with [`Registry::register`](super::Registry::register).
/// Driving it through [`Observed`] or a registry requires `Self::Error: Clone`.
/// The stream retains a terminal error while reporting it once to the caller.
///
/// ```
/// use fictionet::stdlib::network::Transport;
/// use fictionet::stdlib::dissect::{Layer, Present, Registry, Selection, Match};
/// use fictionet::stdlib::codec::{Decode, Step};
/// use std::convert::Infallible;
/// struct Bytes;
/// impl Decode for Bytes {
///     type Item = u8;
///     type Error = Infallible;
///     const NAME: &'static str = "Byte protocol";
///     fn capacity(&self) -> usize { 1 }
///     fn decode(&mut self, b: &[u8], _: bool) -> Result<Step<u8>, Infallible> {
///         Ok(b.first().map_or(Step::Need, |v| Step::Item(*v, 1)))
///     }
/// }
/// impl Present for Bytes {
///     fn summary(item: &u8) -> String { format!("Byte {item}") }
///     fn fields(item: &u8, _: &[u8], layer: &mut Layer) {
///         layer.field("Value", item.to_string(), (0, 1));
///     }
/// }
/// let mut registry = Registry::default();
/// registry.register("bytes", |s: Selection<'_>| {
///     if s.transport == Transport::Tcp && s.ports.1 == 9000 {
///         Match::Yes
///     } else { Match::No }
/// }, |_| [Bytes, Bytes]);
/// ```
pub trait Present: Decode {
    /// The item's one-line description.
    fn summary(item: &Self::Item) -> String;

    /// Adds fields with ranges relative to `bytes`. Notes have no range.
    fn fields(item: &Self::Item, bytes: &[u8], layer: &mut Layer);

    /// Adds an item to a packet. Override to add several layers, tags, or
    /// a packet summary that differs from the layer summary.
    fn present(
        item: &Self::Item,
        bytes: &[u8],
        start: u64,
        place: &Placement,
        packet: &mut Decoded,
    ) {
        let mut layer = Layer::new(Self::NAME, 0, (0, bytes.len()));
        layer.summary = Self::summary(item);
        Self::fields(item, bytes, &mut layer);
        packet.application(2, Self::NAME, &layer.summary);
        place.push(packet, start, bytes, Self::NAME, layer);
    }

    /// Reports a terminal framing error. The driver calls this once.
    fn error(error: &Fail<Self::Error>, packet: &mut Decoded) {
        packet.tag("malformed");
        packet.info = format!("{}: {}", Self::NAME, fictionet::ErrorChain(error));
    }

    /// Supplies the packet's remaining display budget before decoding the
    /// next item. Changes affect presentation limits only, not wire validity.
    fn prepare(&mut self, _packet: &Decoded) {}

    /// Whether a header-only item still has payload bytes to skip.
    /// This preserves the packet's partial-message annotation while skipping.
    fn pending(&self) -> bool {
        false
    }

    /// Clears protocol state after missing bytes. The input buffer is
    /// discarded separately. The default suits a stateless decoder.
    fn reset(&mut self) {}
}

/// A run of stream bytes in one buffer of the current packet.
/// An absent offset means the bytes came from an earlier packet.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Place {
    /// Offset of the first byte in the stream.
    pub stream_start: u64,
    /// Buffer index in [`Decoded`]. Zero is the captured packet.
    pub buf: usize,
    /// Start in that buffer, or `None` for bytes held from another packet.
    pub offset: Option<usize>,
    /// Number of bytes in this run.
    pub len: usize,
}

/// Packet provenance used by capture delivery.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PacketPlacement {
    shown: Option<u64>,
}
impl PacketPlacement {
    /// Records the shown packet and the last captured packet.
    pub fn new(shown: Option<u64>, _last: u64) -> Self {
        Self {
            shown,
        }
    }
    /// Retains offsets only for bytes in the packet currently shown.
    pub fn offset(self, source: Option<(u64, usize)>) -> Option<usize> {
        let shown = self.shown;
        source
            .filter(|(packet, _)| Some(*packet) == shown)
            .map(|(_, offset)| offset)
    }
}


impl Place {
    /// Locates an item, or gives it a reassembly buffer when it crosses
    /// this run's boundary. All returned ranges use checked arithmetic.
    pub fn locate(
        &self,
        packet: &mut Decoded,
        start: u64,
        bytes: &[u8],
        name: &str,
    ) -> (usize, usize) {
        let direct = (|| {
            let delta = usize::try_from(start.checked_sub(self.stream_start)?).ok()?;
            if delta.checked_add(bytes.len())? > self.len {
                return None;
            }
            let base = self.offset?.checked_add(delta)?;
            base.checked_add(bytes.len())?;
            Some((self.buf, base))
        })();
        direct.unwrap_or_else(|| (packet.buffer(name, bytes.to_vec()), 0))
    }
}

/// Maps item offsets through zero or more [`Spans`] to the current packet.
/// Hops run from the innermost stream outward. Only exact byte mappings
/// can point into a packet. Transformed bytes, gaps, and expired spans use
/// a named reassembly buffer instead.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Placement {
    at: Place,
    hops: Vec<Spans>,
}

impl Placement {
    /// Creates a direct stream-to-packet placement.
    pub fn new(at: Place) -> Self {
        Self {
            at,
            hops: Vec::new(),
        }
    }

    /// Adds an outward hop. Returns false past 16 hops or a retention limit
    /// above 256 spans per hop. Use [`Spans::push_exact`] for unchanged
    /// payload bytes.
    pub fn through(&mut self, spans: Spans) -> bool {
        if self.hops.len() >= 16 || spans.keep() > 256 {
            return false;
        }
        self.hops.push(spans);
        true
    }

    /// Accesses an outward hop, numbered from the innermost stream at zero.
    /// Record each new payload before feeding its bytes to [`Observed::data`].
    /// Replacements must keep the same stream offset coordinates.
    pub fn hop_mut(&mut self, index: usize) -> Option<&mut Spans> {
        self.hops.get_mut(index)
    }

    /// Changes the terminal packet run without changing the span chain.
    pub fn packet(&mut self, at: Place) {
        self.at = at;
    }

    /// Locates exact bytes in the current packet, or creates a named
    /// buffer containing those bytes. A coarse span never implies identity.
    pub fn locate(
        &self,
        packet: &mut Decoded,
        start: u64,
        bytes: &[u8],
        name: &str,
    ) -> (usize, usize) {
        let direct = (|| {
            let mut range = start..start.checked_add(u64::try_from(bytes.len()).ok()?)?;
            for spans in &self.hops {
                range = spans.locate_exact(range)?;
            }
            Some(range.start)
        })();
        match direct {
            Some(start) => self.at.locate(packet, start, bytes, name),
            None => (packet.buffer(name, bytes.to_vec()), 0),
        }
    }

    /// Places a layer whose ranges are relative to `bytes` and adds it.
    /// Invalid field ranges lose their byte reference. Invalid layer
    /// ranges become empty. Notes remain unchanged.
    pub fn push(
        &self,
        packet: &mut Decoded,
        start: u64,
        bytes: &[u8],
        name: &str,
        mut layer: Layer,
    ) {
        let (buf, base) = self.locate(packet, start, bytes, name);
        let shift = |(a, b): (usize, usize)| {
            if a > b || b > bytes.len() {
                return None;
            }
            Some((base.checked_add(a)?, base.checked_add(b)?))
        };
        layer.buf = buf;
        layer.range = shift(layer.range).unwrap_or((base, base));
        for field in &mut layer.fields {
            field.range = field.range.and_then(shift);
        }
        packet.push(layer);
    }
}

/// One observed direction: a bounded [`Stream`] and its byte placement.
///
/// Call [`data`](Self::data) for ordered bytes and [`end`](Self::end) at
/// EOF. The same adapter drives registered built-in and user decoders.
/// Messages spanning packets receive a reassembly buffer on completion.
pub struct Observed<D: Present> {
    stream: Stream<D>,
    place: Placement,
    origin: Option<u64>,
    pending: bool,
    limit: usize,
    refused: Option<Fail<D::Error>>,
}

/// Complete retained state of an observed decoder.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObservedSnapshot<D: Present> {
    stream: fictionet::stdlib::codec::StreamKey<D, D::Error>,
    place: Placement,
    origin: Option<u64>,
    pending: bool,
    limit: usize,
    refused: Option<Fail<D::Error>>,
}

impl<D: Present> std::fmt::Debug for Observed<D> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Observed")
            .field("protocol", &D::NAME)
            .field("buffered", &self.stream.buffered())
            .field("held", &self.stream.held())
            .field("place", &self.place)
            .field("origin", &self.origin)
            .field("done", &self.is_done())
            .finish()
    }
}

impl<D: Present> Observed<D> {
    /// Copies all framing and placement state, including the decoder.
    pub fn exploration_key(&self) -> ObservedSnapshot<D>
    where
        D: Clone,
        D::Error: Clone,
    {
        ObservedSnapshot {
            stream: self.stream.exploration_key(),
            place: self.place.clone(),
            origin: self.origin,
            pending: self.pending,
            limit: self.limit,
            refused: self.refused.clone(),
        }
    }
    /// Starts a direction with the decoder's input capacity.
    pub fn new(decoder: D) -> Self {
        Self::with_buffer(decoder, 0)
    }

    /// Allows bounded read-ahead beyond the decoder's minimum capacity.
    /// Capture framers can show a complete large frame when it is already
    /// in the current packet, while skipping one still arriving in pieces.
    pub fn with_buffer(decoder: D, limit: usize) -> Self {
        Self {
            stream: Stream::with_buffer(decoder, limit),
            place: Placement::default(),
            origin: None,
            pending: false,
            limit,
            refused: None,
        }
    }

    /// Whether input or a skipped payload is waiting for more bytes.
    pub fn waiting(&self) -> bool {
        !self.is_done() && (self.stream.buffered() != 0 || self.pending)
    }

    /// Accesses the placement chain, for nested byte streams. On first use,
    /// the innermost hop must end at the end of the supplied byte chunk.
    pub fn placement(&mut self) -> &mut Placement {
        &mut self.place
    }

    /// Accesses decoder modes between items, as with [`Stream::decoder`].
    pub fn decoder(&mut self) -> &mut D {
        self.stream.decoder()
    }

    /// Unread bytes waiting for another input chunk.
    pub fn buffered(&self) -> usize {
        self.stream.buffered()
    }

    /// Whether decoding has stopped, including after an error or refused input.
    pub fn is_done(&self) -> bool {
        self.refused.is_some() || self.stream.is_done()
    }

    /// The terminal error, if any.
    pub fn failed(&self) -> Option<&Fail<D::Error>> {
        self.refused.as_ref().or_else(|| self.stream.failed())
    }

    /// Drops unread input and resets protocol state after a gap. Keeps the
    /// placement hops and starts at the innermost hop's next byte offset.
    /// Call this before recording the next payload's spans.
    pub fn reset(self) -> Self {
        let (_, mut decoder) = self.stream.into_parts();
        let reset = true;
        if reset {
            decoder.reset();
        }
        Self {
            origin: self.place.hops.first().map(Spans::inner_offset),
            place: self.place,
            ..Self::with_buffer(decoder, self.limit)
        }
    }
}

impl<D: Present> Observed<D>
where
    D::Error: Clone,
{
    /// Feeds ordered bytes and adds all completed items to `packet`.
    /// `at` describes this chunk in the current packet, even if the chunk
    /// completes an item that started in a previous packet. Refused buffer
    /// input marks the direction lost until [`reset`](Self::reset).
    pub fn data(&mut self, bytes: &[u8], at: Place, packet: &mut Decoded) {
        self.data_with(bytes, at, packet, |item, raw, start, place, packet| {
            D::present(&item, raw, start, place, packet);
        });
    }

    /// Feeds bytes while a session supplies item presentation. The callback
    /// runs before raw bytes are consumed and receives their stream offset
    /// and placement. This supports session state shared across directions.
    pub fn data_with(
        &mut self,
        mut bytes: &[u8],
        at: Place,
        packet: &mut Decoded,
        mut present: impl FnMut(D::Item, &[u8], u64, &Placement, &mut Decoded),
    ) {
        if self.refused.is_some() {
            return;
        }
        self.place.packet(at);
        let origin = *self.origin.get_or_insert_with(|| {
            self.place.hops.first().map_or(at.stream_start, |spans| {
                spans.inner_offset().saturating_sub(bytes.len() as u64)
            })
        });
        loop {
            let n = self.stream.push(bytes);
            bytes = bytes.get(n..).unwrap_or_default();
            loop {
                self.stream.decoder().prepare(packet);
                let Some(result) = self.stream.with_next(|item, raw, range| {
                    present(
                        item,
                        raw,
                        range.start.saturating_add(origin),
                        &self.place,
                        packet,
                    );
                }) else {
                    break;
                };
                if let Err(error) = result {
                    D::error(&error, packet);
                }
            }
            self.pending = self.stream.decoder().pending();
            if bytes.is_empty() || self.stream.is_done() {
                break;
            }
            if n == 0 {
                // Refused input (including allocation failure) breaks framing.
                // Stop until reset rather than joining across missing bytes.
                self.refuse(packet);
                break;
            }
        }
    }

    fn refuse(&mut self, packet: &mut Decoded) {
        let error = Fail::Refused {
            unread: self.stream.buffered(),
            limit: self.stream.limit(),
        };
        D::error(&error, packet);
        self.refused = Some(error);
    }

    /// Marks EOF and presents any final item. Partial input uses
    /// [`Present::error`]. Pass the packet used by the last `data` call,
    /// or clear its placement first if EOF arrives in a later packet.
    pub fn end(&mut self, packet: &mut Decoded) {
        if self.refused.is_some() {
            return;
        }
        self.stream.end();
        loop {
            self.stream.decoder().prepare(packet);
            let Some(result) = self.stream.with_next(|item, raw, range| {
                D::present(
                    &item,
                    raw,
                    range.start.saturating_add(self.origin.unwrap_or(0)),
                    &self.place,
                    packet,
                );
            }) else {
                break;
            };
            if let Err(error) = result {
                D::error(&error, packet);
            }
        }
    }
}



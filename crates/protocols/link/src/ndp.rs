//! Messages: router solicitation, router advertisement, neighbor solicitation,
//! neighbor advertisement, redirect, and their options, after RFC 4861.
//! Ethernet link-layer options follow RFC 2464 section 8. Checksums follow
//! RFC 4443 section 2.3. Duplicate address detection follows RFC 4862.
//!
//! `Message` reads a header and then each option. Unknown option data and
//! redirected packets are spans of the message, including their padding.
//! The last event comes from `end`, which checks the checksum. Earlier
//! events are provisional until that succeeds. Reserved fields are ignored
//! on receipt and emitted as zero. IPv6 framing and neighbor state belong
//! to the caller.

use fictionet_codec::parse::Feed;
use fictionet_codec::parse::{Bytewise, Seq};
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::parse::Span;
use fictionet_codec::{
    emit::Emit,
    parse::{Fed, Parse},
};
use fictionet_core::Piece;
use fictionet_pz::byteorder::{U16, U32};

mod fixed;
mod option_fixed;

/// The hop limit required by RFC 4861.
pub const HOP_LIMIT: u8 = 255;
/// All nodes on the link.
pub const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
/// All routers on the link.
pub const ALL_ROUTERS: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0002;
/// The upper-layer length field in the ICMPv6 checksum pseudo-header.
pub const MAX_MESSAGE: usize = u32::MAX as usize;

/// ICMPv6 neighbor discovery types, from RFC 4861 section 4.
pub mod kind {
    pub const ROUTER_SOLICITATION: u8 = 133;
    pub const ROUTER_ADVERTISEMENT: u8 = 134;
    pub const NEIGHBOR_SOLICITATION: u8 = 135;
    pub const NEIGHBOR_ADVERTISEMENT: u8 = 136;
    pub const REDIRECT: u8 = 137;
}

/// Neighbor discovery option types, from RFC 4861 section 4.6.
pub mod option {
    pub const SOURCE_LINK_LAYER: u8 = 1;
    pub const TARGET_LINK_LAYER: u8 = 2;
    pub const PREFIX_INFORMATION: u8 = 3;
    pub const REDIRECTED_HEADER: u8 = 4;
    pub const MTU: u8 = 5;
    /// The Nonce option (RFC 3971 section 5.3.2), carried by duplicate
    /// address detection probes (RFC 7527 section 4.1).
    pub const NONCE: u8 = 14;
}

/// IPv6 fields needed to check a neighbor discovery message.
#[derive(Clone, Copy, Debug)]
pub struct Envelope {
    pub source: u128,
    pub destination: u128,
    pub hop_limit: u8,
    pub extension_length: usize,
    pub security_overhead: usize,
    pub checksum_destination: Option<u128>,
}

/// The interface facts needed to receive one ND message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Host,
    Router,
}

/// The receiving interface's address, route and MTU view.
pub trait ReceiverView {
    fn role(&self) -> Role;
    fn valid(&self, target: u128) -> bool;
    fn proxied(&self, target: u128) -> bool;
    fn tentative(&self, target: u128) -> bool;
    fn first_hop(&self, destination: u128) -> Option<u128>;
    fn configured_mtu(&self) -> Option<u32>;
}

#[cfg(test)]
struct RawReceiver;

#[cfg(test)]
impl ReceiverView for RawReceiver {
    fn role(&self) -> Role {
        Role::Host
    }
    fn valid(&self, _: u128) -> bool {
        false
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, _: u128) -> bool {
        false
    }
    fn first_hop(&self, _: u128) -> Option<u128> {
        None
    }
    fn configured_mtu(&self) -> Option<u32> {
        None
    }
}

/// Fixed fields of the five messages, without code, checksum or reserved bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Header {
    RouterSolicitation,
    RouterAdvertisement {
        cur_hop_limit: u8,
        managed: bool,
        other: bool,
        router_lifetime: u16,
        reachable_time: u32,
        retrans_timer: u32,
    },
    NeighborSolicitation {
        target: u128,
    },
    NeighborAdvertisement {
        router: bool,
        solicited: bool,
        overrides: bool,
        target: u128,
    },
    Redirect {
        target: u128,
        destination: u128,
    },
}

/// Prefix information. Reception validates the prefix length and clears
/// reserved address bits (RFC 4861 section 4.6.2). The engine handles the
/// advertised lifetimes according to RFC 4862 section 5.5.3.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixInformation {
    pub prefix_len: u8,
    pub on_link: bool,
    pub autonomous: bool,
    pub valid_lifetime: u32,
    pub preferred_lifetime: u32,
    pub prefix: u128,
}

/// An option. Data spans are counted from the first byte of the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NdOption {
    SourceLinkLayer([u8; 6]),
    TargetLinkLayer([u8; 6]),
    PrefixInformation(PrefixInformation),
    RedirectedHeader(Span),
    Mtu(u32),
    Unknown { kind: u8, data: Span },
}

/// Outputs of one message. `End` confirms its checksum and completeness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Header(Header),
    Option(NdOption),
    End,
}

/// Why a message cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Length,
    Type,
    Code,
    Checksum,
    OptionLength,
    HopLimit,
    Source,
    Destination,
    Target,
    SourceLinkLayer,
    SolicitedToMulticast,
    Reserved,
    Span,
    Receiver,
    /// A sent Prefix Length above 128 (RFC 4861 section 4.6.2).
    PrefixLength,
    /// A sent prefix with a bit set after its Prefix Length (RFC 4861
    /// section 4.6.2: "MUST be initialized to zero by the sender").
    PrefixBits,
    /// A sent Preferred Lifetime above the Valid Lifetime (RFC 4861
    /// section 6.2.1 AdvPreferredLifetime; RFC 4862 section 5.5.3 c).
    PreferredLifetime,
    /// A sent Reachable Time above 3,600,000 ms (RFC 4861 section 6.2.1).
    ReachableTime,
    /// A sent Router Lifetime of 1 to 3 s, which no MaxRtrAdvInterval
    /// allows (RFC 4861 section 6.2.1, RFC 8319 section 4).
    RouterLifetime,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "neighbor discovery: {self:?}")
    }
}

impl core::error::Error for Error {}

#[inline]
fn checksum(envelope: Envelope) -> fictionet_codec::checksum::Internet {
    let destination = if envelope.extension_length == 0 {
        envelope.destination
    } else {
        match envelope.checksum_destination {
            Some(destination) => destination,
            None => envelope.destination,
        }
    };
    let mut sum = fictionet_codec::checksum::Internet::new();
    sum.run(&envelope.source.to_be_bytes());
    sum.run(&destination.to_be_bytes());
    sum.run(&[0, 58]);
    sum
}

#[inline]
fn checksum_value(
    mut sum: fictionet_codec::checksum::Internet,
    length: usize,
) -> Result<u16, Error> {
    let word = length as u32;
    if length % 2 != 0 {
        sum.run(&[0]);
    }
    sum.run(&word.to_be_bytes());
    Ok(sum.value())
}

/// The option types used by each message, from RFC 4861 sections 4 and 9
/// and RFC 7527 section 4.1 (Nonce on Neighbor Solicitation).
#[inline]
fn uses_option(header: Header, kind: u8) -> bool {
    match header {
        Header::RouterSolicitation => kind == 1,
        Header::NeighborSolicitation { .. } => matches!(kind, 1 | 14),
        Header::RouterAdvertisement { .. } => matches!(kind, 1 | 3 | 5),
        Header::NeighborAdvertisement { .. } => kind == 2,
        Header::Redirect { .. } => matches!(kind, 2 | 4),
    }
}

fn option_type(option: NdOption) -> u8 {
    match option {
        NdOption::SourceLinkLayer(_) => option::SOURCE_LINK_LAYER,
        NdOption::TargetLinkLayer(_) => option::TARGET_LINK_LAYER,
        NdOption::PrefixInformation(_) => option::PREFIX_INFORMATION,
        NdOption::RedirectedHeader(_) => option::REDIRECTED_HEADER,
        NdOption::Mtu(_) => option::MTU,
        NdOption::Unknown { kind, .. } => kind,
    }
}

/// Whether the option's fixed format has the advertised number of units.
#[inline]
fn option_shape(kind: u8, units: u8) -> bool {
    match kind {
        option::SOURCE_LINK_LAYER | option::TARGET_LINK_LAYER | option::MTU => units == 1,
        option::PREFIX_INFORMATION => units == 4,
        _ => true,
    }
}

/// A zero length always discards the message. A malformed option used by
/// this kind also discards it; an unused one retains only its raw span.
#[inline]
fn receive_option(header: Header, kind: u8, units: u8) -> Result<bool, Error> {
    if units == 0 {
        return Err(Error::OptionLength);
    }
    if option_shape(kind, units) {
        return Ok(true);
    }
    if uses_option(header, kind) {
        return Err(Error::OptionLength);
    }
    Ok(false)
}

#[inline]
fn deliver_option(
    header: Header,
    option: NdOption,
    role: Role,
    configured_mtu: Option<u32>,
) -> bool {
    if !uses_option(header, option_type(option)) {
        return false;
    }
    if let NdOption::PrefixInformation(prefix) = option {
        // A host ignores a link-local prefix with the on-link flag (RFC
        // 4861 section 6.3.4) or the Autonomous flag (RFC 4862 section
        // 5.5.3 b)).
        if (role == Role::Host)
            & (prefix.on_link | prefix.autonomous)
            & (prefix.prefix_len >= 10)
            & (prefix.prefix >> 118 == 0x3fa)
        {
            return false;
        }
    }
    if let NdOption::Mtu(mtu) = option {
        if ((role == Role::Host) & (mtu < 1280)) | (mtu > configured_mtu.unwrap_or(1500)) {
            return false;
        }
    }
    true
}

/// RFC 4861 section 4.6.2 limits Prefix Length to 128 and ignores the
/// reserved trailing prefix bits. Malformed used options discard the message.
#[inline]
fn received_option(header: Header, option: NdOption) -> Result<NdOption, Error> {
    match option {
        NdOption::PrefixInformation(mut prefix) => {
            if prefix.prefix_len > 128 {
                if uses_option(header, option::PREFIX_INFORMATION) {
                    return Err(Error::OptionLength);
                }
            } else if prefix.prefix_len == 0 {
                prefix.prefix = 0;
            } else if prefix.prefix_len < 128 {
                prefix.prefix &= u128::MAX << (128 - u32::from(prefix.prefix_len));
            }
            Ok(NdOption::PrefixInformation(prefix))
        }
        other => Ok(other),
    }
}

/// A whole option as the receiver takes it: the checks of
/// `received_option`, then whether this message delivers it.
#[inline]
fn delivered<R: ReceiverView>(
    receiver: &Option<R>,
    header: Header,
    option: NdOption,
) -> Result<(NdOption, bool), Error> {
    match receiver {
        Some(receiver) => {
            let option = received_option(header, option)?;
            let deliver =
                deliver_option(header, option, receiver.role(), receiver.configured_mtu());
            Ok((option, deliver))
        }
        None => Ok((option, true)),
    }
}

/// The option a type starts, before its length and body, in a message
/// from `source` with fixed header `header`.
#[inline]
fn option_started(source: u128, header: Header, byte: u8) -> Result<NdOption, Error> {
    Ok(match byte {
        option::SOURCE_LINK_LAYER => {
            if (source == 0)
                & matches!(
                    header,
                    Header::RouterSolicitation | Header::NeighborSolicitation { .. }
                )
            {
                return Err(Error::SourceLinkLayer);
            }
            NdOption::SourceLinkLayer([0; 6])
        }
        option::TARGET_LINK_LAYER => NdOption::TargetLinkLayer([0; 6]),
        option::PREFIX_INFORMATION => NdOption::PrefixInformation(PrefixInformation {
            prefix_len: 0,
            on_link: false,
            autonomous: false,
            valid_lifetime: 0,
            preferred_lifetime: 0,
            prefix: 0,
        }),
        option::REDIRECTED_HEADER => NdOption::RedirectedHeader(Span::EMPTY),
        option::MTU => NdOption::Mtu(0),
        kind => NdOption::Unknown {
            kind,
            data: Span::EMPTY,
        },
    })
}

/// The option its type and length give, from its first byte at `start`,
/// and its size in octets: the length checks and the data spans.
#[inline]
fn option_sized(
    sending: bool,
    header: Header,
    option: NdOption,
    start: usize,
    kind: u8,
    units: u8,
) -> Result<(NdOption, usize), Error> {
    if sending {
        if !option_shape(kind, units) {
            return Err(Error::OptionLength);
        }
    }
    let mut option = option;
    if !receive_option(header, kind, units)? {
        option = NdOption::Unknown {
            kind,
            data: Span::EMPTY,
        };
    }
    let size = usize::from(units).checked_mul(8).ok_or(Error::Length)?;
    let end = start.checked_add(size).ok_or(Error::Length)?;
    match &mut option {
        NdOption::RedirectedHeader(span) => {
            *span = Span {
                start: start.checked_add(8).ok_or(Error::Length)?,
                end,
            }
        }
        NdOption::Unknown { data, .. } => {
            *data = Span {
                start: start.checked_add(2).ok_or(Error::Length)?,
                end,
            }
        }
        _ => {}
    }
    Ok((option, size))
}

pub struct Message<R: ReceiverView> {
    envelope: Envelope,
    receiver: Option<R>,
    sum: fictionet_codec::checksum::Internet,
    total: usize,
    header: Header,
    fixed: fixed::Fixed,
    header_done: bool,
    option: NdOption,
    option_have: usize,
    option_size: usize,
    option_start: usize,
    option_fields: option_fixed::Fields,
    out: Option<Result<Fed<Event>, Error>>,
    done: bool,
    ended: bool,
    sending: bool,
}

impl<R: ReceiverView> Message<R> {
    /// Receives with the interface's role, address membership, first hop and
    /// configured MTU. Events remain provisional until `End`.
    pub fn receiving(envelope: Envelope, receiver: R) -> Result<Self, Error> {
        Self::with_receiver(envelope, Some(receiver))
    }

    fn with_receiver(envelope: Envelope, receiver: Option<R>) -> Result<Self, Error> {
        if envelope.hop_limit != HOP_LIMIT {
            return Err(Error::HopLimit);
        }
        Ok(Self {
            envelope,
            receiver,
            sum: checksum(envelope),
            total: 0,
            header: Header::RouterSolicitation,
            fixed: fixed::Fixed::Start,
            header_done: false,
            option: NdOption::Mtu(0),
            option_have: 0,
            option_size: 0,
            option_start: 0,
            option_fields: option_fixed::Fields::Ignore,
            out: None,
            done: false,
            ended: false,
            sending: false,
        })
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        if let Some(header) = self.fixed.byte(byte)? {
            self.accept_header(header)?;
        }
        Ok(())
    }
    /// A whole fixed header: the checks of RFC 4861 sections 6.1 and 7.1
    /// and the receiver's, then the header event. The finished header
    /// parser is dropped.
    fn accept_header(&mut self, header: Header) -> Result<(), Error> {
        self.check_header(header)?;
        self.header = header;
        self.header_done = true;
        self.fixed = fixed::Fixed::Start;
        self.out = Some(Ok(Fed::More(Event::Header(header))));
        Ok(())
    }
    #[inline]
    fn check_header(&self, header: Header) -> Result<(), Error> {
        validate_header(header, self.envelope)?;
        if let Some(receiver) = &self.receiver {
            match header {
                Header::RouterSolicitation if receiver.role() == Role::Host => {
                    return Err(Error::Receiver);
                }
                Header::NeighborSolicitation { target } => {
                    if !(receiver.valid(target)
                        | receiver.proxied(target)
                        | receiver.tentative(target))
                    {
                        return Err(Error::Receiver);
                    }
                }
                Header::Redirect { destination, .. } => {
                    if receiver.role() == Role::Router {
                        return Err(Error::Receiver);
                    }
                    match receiver.first_hop(destination) {
                        Some(first_hop) if first_hop == self.envelope.source => {}
                        _ => return Err(Error::Receiver),
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn option_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.option_have {
            0 => self.option_kind(byte)?,
            1 => self.option_length(byte)?,
            _ => self.option_body(byte)?,
        }
        self.option_have = self.option_have.checked_add(1).ok_or(Error::Length)?;
        if (self.option_have >= 2) & (self.option_have == self.option_size) {
            self.finish_option(self.option)?;
        }
        Ok(())
    }
    /// A whole option: the receiver's checks, then its event if this
    /// message delivers it. The finished body parser is dropped.
    fn finish_option(&mut self, option: NdOption) -> Result<(), Error> {
        let (option, deliver) = self.delivered(option)?;
        self.option = option;
        self.option_have = 0;
        self.option_fields = option_fixed::Fields::Ignore;
        if deliver {
            self.out = Some(Ok(Fed::More(Event::Option(option))));
        }
        Ok(())
    }
    #[inline]
    fn delivered(&self, option: NdOption) -> Result<(NdOption, bool), Error> {
        delivered(&self.receiver, self.header, option)
    }
    #[inline]
    fn option_started(&self, byte: u8) -> Result<NdOption, Error> {
        option_started(self.envelope.source, self.header, byte)
    }
    #[inline]
    fn option_sized(
        &self,
        option: NdOption,
        start: usize,
        kind: u8,
        units: u8,
    ) -> Result<(NdOption, usize), Error> {
        option_sized(self.sending, self.header, option, start, kind, units)
    }
    /// The option's first byte: its type.
    fn option_kind(&mut self, byte: u8) -> Result<(), Error> {
        self.option_fields = option_fixed::Fields::start(byte);
        self.option_start = self.total.checked_sub(1).ok_or(Error::Length)?;
        self.option = self.option_started(byte)?;
        Ok(())
    }
    /// The option's second byte: its length in units of 8 octets.
    fn option_length(&mut self, byte: u8) -> Result<(), Error> {
        let (kind, units) = self.option_fields.header(byte)?;
        let (option, size) = self.option_sized(self.option, self.option_start, kind, units)?;
        self.option = option;
        self.option_fields = option_fixed::Fields::body(option);
        self.option_size = size;
        Ok(())
    }
    /// The whole fixed header at the start of `bytes`, read from the slice,
    /// and the count of bytes it takes. `None`, with nothing changed, when
    /// `bytes` stop inside it or the bytes would be refused: the byte path
    /// then takes them and says why.
    #[inline]
    fn run_header(&mut self, bytes: &[u8]) -> Option<usize> {
        let Some((Ok(Some(header)), size)) = fixed::whole(bytes) else {
            return None;
        };
        let Ok(()) = self.check_header(header) else {
            return None;
        };
        let Some(total) = self.total.checked_add(size) else {
            return None;
        };
        if total > MAX_MESSAGE {
            return None;
        }
        let Some(whole) = bytes.get(..size) else {
            return None;
        };
        self.sum.run(whole);
        self.total = total;
        self.header = header;
        self.header_done = true;
        self.fixed = fixed::Fixed::Start;
        self.out = Some(Ok(Fed::More(Event::Header(header))));
        Some(size)
    }
    /// One whole option at the start of `bytes`, read from the slice, and
    /// the count of bytes it takes, on the same terms as `run_header`.
    #[inline]
    fn run_option(&mut self, bytes: &[u8]) -> Option<usize> {
        if bytes.len() < 2 {
            return None;
        }
        let kind = bytes[0];
        let units = bytes[1];
        let start = self.total;
        let Ok(started) = self.option_started(kind) else {
            return None;
        };
        let Ok((sized, size)) = self.option_sized(started, start, kind, units) else {
            return None;
        };
        // A length of at least one unit: an option ends after its body,
        // never at its length octet.
        if size < 8 {
            return None;
        }
        let Some(total) = start.checked_add(size) else {
            return None;
        };
        if total > MAX_MESSAGE {
            return None;
        }
        let Some(whole) = bytes.get(..size) else {
            return None;
        };
        let Some(body) = whole.get(2..) else {
            return None;
        };
        let Some(fields) = body.get(..option_fixed::fixed_len(sized)) else {
            return None;
        };
        let Some(Ok(found)) = option_fixed::whole(sized, fields, self.sending) else {
            return None;
        };
        let Ok((option, deliver)) = self.delivered(found) else {
            return None;
        };
        self.sum.run(whole);
        self.total = total;
        self.option_start = start;
        self.option_size = size;
        self.option = option;
        self.option_have = 0;
        self.option_fields = option_fixed::Fields::Ignore;
        if deliver {
            self.out = Some(Ok(Fed::More(Event::Option(option))));
        }
        Some(size)
    }
    /// The option's later bytes.
    fn option_body(&mut self, byte: u8) -> Result<(), Error> {
        if let Some(option) = self.option_fields.byte(self.option, byte, self.sending)? {
            self.option = option;
        }
        Ok(())
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.total >= MAX_MESSAGE {
            return Err(Error::Length);
        }
        self.total = self.total.checked_add(1).ok_or(Error::Length)?;
        self.sum.feed(&mut Piece::new([byte]));
        if self.header_done {
            self.option_byte(byte)
        } else {
            self.header_byte(byte)
        }
    }
}

#[cfg(test)]
impl Message<RawReceiver> {
    fn raw(envelope: Envelope) -> Result<Self, Error> {
        Self::with_receiver(envelope, None)
    }
}
impl<R: ReceiverView> Bytewise for Message<R> {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }

    /// Takes the fixed header, then whole options, each read from the
    /// slice with one checksum run over its bytes, until an event waits.
    /// A header or option that `bytes` cut, one met partway through, and
    /// one the byte path would refuse are left to the byte path.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0;
        while !self.full() {
            let Some(rest) = bytes.get(taken..) else {
                return taken;
            };
            let step = if !self.header_done {
                if self.fixed.is_start() {
                    self.run_header(rest)
                } else {
                    None
                }
            } else if self.option_have == 0 {
                self.run_option(rest)
            } else {
                None
            };
            match step {
                Some(size) => taken += size,
                None => return taken,
            }
        }
        taken
    }
}
impl<R: ReceiverView> Parse for Message<R> {
    type Out = Event;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        if let Some(output) = self.out.take() {
            return Some(output);
        }
        if self.ended {
            self.ended = false;
            Some(Ok(Fed::Last(Event::End)))
        } else {
            None
        }
    }
    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        if !self.header_done || self.option_have != 0 {
            return Err(Error::Cut);
        }
        if !self.sending {
            if checksum_value(self.sum, self.total)? != 0 {
                return Err(Error::Checksum);
            }
        }
        self.done = true;
        self.ended = true;
        Ok(())
    }
    fn reset(&mut self) {
        self.sum = checksum(self.envelope);
        self.total = 0;
        self.header = Header::RouterSolicitation;
        self.fixed = fixed::Fixed::Start;
        self.header_done = false;
        self.option = NdOption::Mtu(0);
        self.option_have = 0;
        self.option_size = 0;
        self.option_start = 0;
        self.option_fields = option_fixed::Fields::Ignore;
        self.out = None;
        self.done = false;
        self.ended = false;
    }
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        match found {
            Event::Header(header) => match header {
                Header::RouterSolicitation => {
                    view.field(
                        Name::Is("router_solicitation"),
                        place.at,
                        ViewValue::Word("router_solicitation"),
                    );
                }
                Header::RouterAdvertisement {
                    cur_hop_limit,
                    managed,
                    other,
                    router_lifetime,
                    reachable_time,
                    retrans_timer,
                } => {
                    view.open(Name::Is("router_advertisement"), place.at);
                    view.field(
                        Name::Is("cur_hop_limit"),
                        place.at,
                        ViewValue::Number(u128::from(*cur_hop_limit)),
                    );
                    view.field(
                        Name::Is("router_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(*router_lifetime)),
                    );
                    view.field(
                        Name::Is("reachable_time"),
                        place.at,
                        ViewValue::Number(u128::from(*reachable_time)),
                    );
                    view.field(
                        Name::Is("retrans_timer"),
                        place.at,
                        ViewValue::Number(u128::from(*retrans_timer)),
                    );
                    view.field(Name::Is("managed"), place.at, ViewValue::Flag(*managed));
                    view.field(Name::Is("other"), place.at, ViewValue::Flag(*other));
                    view.close();
                }
                Header::NeighborSolicitation { target } => {
                    view.open(Name::Is("neighbor_solicitation"), place.at);
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.to_be_bytes()),
                    );
                    view.close();
                }
                Header::NeighborAdvertisement {
                    router,
                    solicited,
                    overrides,
                    target,
                } => {
                    view.open(Name::Is("neighbor_advertisement"), place.at);
                    view.field(Name::Is("router"), place.at, ViewValue::Flag(*router));
                    view.field(Name::Is("solicited"), place.at, ViewValue::Flag(*solicited));
                    view.field(Name::Is("overrides"), place.at, ViewValue::Flag(*overrides));
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.to_be_bytes()),
                    );
                    view.close();
                }
                Header::Redirect {
                    target,
                    destination,
                } => {
                    view.open(Name::Is("redirect"), place.at);
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.to_be_bytes()),
                    );
                    view.field(
                        Name::Is("destination"),
                        place.at,
                        ViewValue::Bytes(&destination.to_be_bytes()),
                    );
                    view.close();
                }
            },
            Event::Option(option) => match option {
                NdOption::SourceLinkLayer(address) => {
                    view.field(
                        Name::Is("source_link_layer"),
                        place.at,
                        ViewValue::Bytes(address),
                    );
                }
                NdOption::TargetLinkLayer(address) => {
                    view.field(
                        Name::Is("target_link_layer"),
                        place.at,
                        ViewValue::Bytes(address),
                    );
                }
                NdOption::PrefixInformation(prefix) => {
                    view.open(Name::Is("prefix_information"), place.at);
                    view.field(
                        Name::Is("prefix_len"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.prefix_len)),
                    );
                    view.field(
                        Name::Is("valid_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.valid_lifetime)),
                    );
                    view.field(
                        Name::Is("preferred_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.preferred_lifetime)),
                    );
                    view.field(
                        Name::Is("on_link"),
                        place.at,
                        ViewValue::Flag(prefix.on_link),
                    );
                    view.field(
                        Name::Is("autonomous"),
                        place.at,
                        ViewValue::Flag(prefix.autonomous),
                    );
                    view.field(
                        Name::Is("prefix"),
                        place.at,
                        ViewValue::Bytes(&prefix.prefix.to_be_bytes()),
                    );
                    view.close();
                }
                NdOption::RedirectedHeader(span) => {
                    let span = place.span(*span);
                    view.field(Name::Is("redirected_header"), span, place.bytes(span));
                }
                NdOption::Mtu(mtu) => {
                    view.field(
                        Name::Is("mtu"),
                        place.at,
                        ViewValue::Number(u128::from(*mtu)),
                    );
                }
                NdOption::Unknown { kind, data } => {
                    view.open(Name::Is("unknown"), place.at);
                    view.field(
                        Name::Is("kind"),
                        Span {
                            start: place.at.start,
                            end: place.at.start.saturating_add(1),
                        },
                        ViewValue::Number(u128::from(*kind)),
                    );
                    let span = place.span(*data);
                    view.field(Name::Is("data"), span, place.bytes(span));
                    view.close();
                }
            },
            Event::End => {
                view.field(Name::Is("end"), place.at, ViewValue::Word("end"));
            }
        }
    }
}
#[inline]
fn validate_header(header: Header, envelope: Envelope) -> Result<(), Error> {
    match header {
        Header::RouterSolicitation => {}
        Header::RouterAdvertisement { .. } => {
            if envelope.source >> 118 != 0x3fa {
                return Err(Error::Source);
            }
        }
        Header::NeighborSolicitation { target } => {
            if target >> 120 == 0xff {
                return Err(Error::Target);
            }
            if envelope.source == 0 {
                if envelope.destination >> 24 != 0xff_0200_0000_0000_0000_0000_01ff {
                    return Err(Error::Destination);
                }
            }
        }
        Header::NeighborAdvertisement {
            target, solicited, ..
        } => {
            if target >> 120 == 0xff {
                return Err(Error::Target);
            }
            if solicited && envelope.destination >> 120 == 0xff {
                return Err(Error::SolicitedToMulticast);
            }
        }
        Header::Redirect {
            target,
            destination,
        } => {
            if envelope.source >> 118 != 0x3fa {
                return Err(Error::Source);
            }
            if destination >> 120 == 0xff {
                return Err(Error::Destination);
            }
            if (target >> 118 != 0x3fa) & (target != destination) {
                return Err(Error::Target);
            }
        }
    }
    Ok(())
}

/// The bounds RFC 4861 section 6.2.1 puts on what a router sends in a
/// Router Advertisement, as far as the message alone shows them:
/// AdvReachableTime "MUST be no greater than 3,600,000 milliseconds", and
/// AdvDefaultLifetime "MUST be either zero or between MaxRtrAdvInterval and"
/// 65535 seconds (RFC 8319 section 4), where MaxRtrAdvInterval is at least
/// 4 seconds. Comparing the lifetime with the router's own
/// MaxRtrAdvInterval is the advertising router's duty. A receiver takes
/// any value (section 6.1.2 sets no bound).
fn sent_header(header: Header, envelope: Envelope) -> Result<(), Error> {
    if (envelope.destination == 0) | (envelope.destination == 1) {
        return Err(Error::Destination);
    }
    if envelope.source == 1 {
        return Err(Error::Source);
    }
    match header {
        Header::RouterAdvertisement {
            router_lifetime,
            reachable_time,
            ..
        } => {
            if reachable_time > 3_600_000 {
                return Err(Error::ReachableTime);
            }
            if (router_lifetime >= 1) & (router_lifetime <= 3) {
                return Err(Error::RouterLifetime);
            }
        }
        Header::NeighborSolicitation { target: 0 | 1 } => {
            return Err(Error::Target);
        }
        _ => {}
    }
    Ok(())
}

/// An option's type and length octets.
type OptionHead = PutArray<2>;

/// An encoder for one option. Payload is borrowed from the span's backing bytes.
pub enum PutOption<'a> {
    Link(Seq<OptionHead, PutArray<6>>),
    Mtu(Seq<OptionHead, PutArray<6>>),
    Prefix(Seq<OptionHead, PutArray<30>>),
    Redirected {
        head: Seq<OptionHead, PutArray<6>>,
        data: PutBytes<'a>,
    },
    Unknown {
        head: OptionHead,
        data: PutBytes<'a>,
    },
}

impl<'a> PutOption<'a> {
    /// The encoder of `option`, or why no sender may send it: a Prefix
    /// Information option with a Prefix Length above 128, a bit set after
    /// the Prefix Length, or a Preferred Lifetime above the Valid Lifetime
    /// (RFC 4861 section 4.6.2), a span outside `bytes`, or data that fills
    /// no whole number of 8-octet units (section 4.6).
    pub fn new(option: NdOption, bytes: &'a [u8]) -> Result<Self, Error> {
        Ok(match option {
            NdOption::SourceLinkLayer(mac) | NdOption::TargetLinkLayer(mac) => {
                let kind = if matches!(option, NdOption::SourceLinkLayer(_)) {
                    option::SOURCE_LINK_LAYER
                } else {
                    option::TARGET_LINK_LAYER
                };
                Self::Link(Seq::new(
                    option_fixed::header(kind, 1),
                    PutArray::new(option_fixed::LinkBody { address: mac }.pz_write()),
                ))
            }
            NdOption::Mtu(mtu) => Self::Mtu(Seq::new(
                option_fixed::header(option::MTU, 1),
                PutArray::new(
                    option_fixed::MtuBody {
                        reserved: U16::new(0),
                        mtu: U32::new(mtu),
                    }
                    .pz_write(),
                ),
            )),
            NdOption::PrefixInformation(prefix) => {
                let body = option_fixed::PrefixBody {
                    prefix_len: prefix.prefix_len,
                    flags: (u8::from(prefix.on_link) << 7) | (u8::from(prefix.autonomous) << 6),
                    valid_lifetime: U32::new(prefix.valid_lifetime),
                    preferred_lifetime: U32::new(prefix.preferred_lifetime),
                    reserved: U32::new(0),
                    prefix: prefix.prefix.to_be_bytes(),
                };
                option_fixed::sent_prefix(&body)?;
                Self::Prefix(Seq::new(
                    option_fixed::header(option::PREFIX_INFORMATION, 4),
                    PutArray::new(body.pz_write()),
                ))
            }
            NdOption::RedirectedHeader(span) => {
                let data = span.of(bytes).ok_or(Error::Span)?;
                let size = data.len().checked_add(8).ok_or(Error::Length)?;
                if !size.is_multiple_of(8) {
                    return Err(Error::OptionLength);
                }
                if size / 8 > 255 {
                    return Err(Error::OptionLength);
                }
                let units = (size / 8) as u8;
                Self::Redirected {
                    head: Seq::new(
                        option_fixed::header(option::REDIRECTED_HEADER, units),
                        PutArray::new(
                            option_fixed::RedirectBody {
                                reserved: U16::new(0),
                                reserved_more: U32::new(0),
                            }
                            .pz_write(),
                        ),
                    ),
                    data: PutBytes::new(data),
                }
            }
            NdOption::Unknown { kind, data } => {
                if (kind >= option::SOURCE_LINK_LAYER) & (kind <= option::MTU) {
                    return Err(Error::Type);
                }
                let data = data.of(bytes).ok_or(Error::Span)?;
                let size = data.len().checked_add(2).ok_or(Error::Length)?;
                if !size.is_multiple_of(8) {
                    return Err(Error::OptionLength);
                }
                if size / 8 > 255 {
                    return Err(Error::OptionLength);
                }
                let units = (size / 8) as u8;
                Self::Unknown {
                    head: option_fixed::header(kind, units),
                    data: PutBytes::new(data),
                }
            }
        })
    }
}

impl Emit for PutOption<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (used, done, data) = match self {
            Self::Link(head) => return head.emit(out),
            Self::Mtu(head) => return head.emit(out),
            Self::Prefix(head) => return head.emit(out),
            Self::Redirected { head, data } => {
                let (used, done) = head.emit(out);
                (used, done, data)
            }
            Self::Unknown { head, data } => {
                let (used, done) = head.emit(out);
                (used, done, data)
            }
        };
        if !done {
            return (used, false);
        }
        let (more, done) = data.emit(room(out, used));
        (used.saturating_add(more), done)
    }
}

/// Check the options in wire order. Even a short Redirected Header can
/// have a complete reserved field, which is checked before the payload.
fn check_options(
    envelope: Envelope,
    header: Header,
    total: usize,
    mut options: &[u8],
) -> Result<(), Error> {
    if envelope.hop_limit != HOP_LIMIT {
        return Err(Error::HopLimit);
    }
    while !options.is_empty() {
        let kind = options[0];
        let started = option_started(envelope.source, header, kind)?;
        let units = *options.get(1).ok_or(Error::Cut)?;
        let start = total - options.len();
        let (option, size) = option_sized(true, header, started, start, kind, units)?;
        option_fixed::whole(option, &options[2..], true).ok_or(Error::Cut)??;
        options = options.get(size..).ok_or(Error::Cut)?;
    }
    Ok(())
}

/// A whole message encoder, borrowing its encoded options. Options may be
/// assembled with `PutOption`. The constructor checks every option and
/// the envelope, and calculates the checksum before writing any bytes.
pub struct PutMessage<'a> {
    header: [u8; 40],
    length: usize,
    at: usize,
    options: PutBytes<'a>,
}

impl<'a> PutMessage<'a> {
    pub fn new(envelope: Envelope, header: Header, options: &'a [u8]) -> Result<Self, Error> {
        validate_header(header, envelope)?;
        sent_header(header, envelope)?;
        if envelope.source == 0 {
            if let Header::NeighborSolicitation { target } = header {
                let wanted = 0xff02_0000_0000_0000_0000_0001_ff00_0000 | (target & 0xff_ffff);
                if envelope.destination != wanted {
                    return Err(Error::Destination);
                }
            }
        }
        let mut b = [0; 40];
        let length = fixed::emit(header, 0, &mut b)?;
        if options.len() > MAX_MESSAGE - length {
            return Err(Error::Length);
        }
        let total = length.checked_add(options.len()).ok_or(Error::Length)?;
        let mut sum = checksum(envelope);
        sum.run(b.get(..length).ok_or(Error::Length)?);
        check_options(envelope, header, total, options)?;
        sum.run(options);
        let check = checksum_value(sum, total)?;
        fixed::emit(header, check, &mut b)?;
        Ok(Self {
            header: b,
            length,
            at: 0,
            options: PutBytes::new(options),
        })
    }
}

impl Emit for PutMessage<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.length.saturating_sub(self.at).min(out.len());
        let end = self.at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.header.get(self.at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        if self.at < self.length {
            return (count, false);
        }
        let (more, done) = self.options.emit(room(out, count));
        (count.saturating_add(more), done)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, run, same_however_cut};
    use std::vec::Vec;

    /// A message as a peer that breaks RFC 4861's sender rules may write it,
    /// for the receive tests: `header` as `PutMessage` writes it, then
    /// `options` octet for octet, under a correct checksum (RFC 4443
    /// section 2.3, with no extension headers).
    fn peer_message(envelope: Envelope, header: Header, options: &[u8]) -> Result<Vec<u8>, Error> {
        let mut bytes = emit_in(PutMessage::new(envelope, header, &[])?, 1);
        bytes.extend_from_slice(options);
        bytes[2] = 0;
        bytes[3] = 0;
        let mut sum = fictionet_codec::checksum::Internet::new();
        sum.run(&envelope.source.to_be_bytes());
        sum.run(&envelope.destination.to_be_bytes());
        sum.run(
            &u32::try_from(bytes.len())
                .map_err(|_| Error::Length)?
                .to_be_bytes(),
        );
        sum.run(&[0, 0, 0, 58]);
        sum.run(&bytes);
        bytes[2..4].copy_from_slice(&sum.value().to_be_bytes());
        Ok(bytes)
    }

    /// A Prefix Information option's octets as a peer may write them,
    /// whatever its fields (RFC 4861 section 4.6.2): `PutOption` refuses
    /// the ones no sender may send.
    fn peer_prefix(prefix: PrefixInformation) -> Vec<u8> {
        let mut bytes = vec![
            option::PREFIX_INFORMATION,
            4,
            prefix.prefix_len,
            (u8::from(prefix.on_link) << 7) | (u8::from(prefix.autonomous) << 6),
        ];
        bytes.extend_from_slice(&prefix.valid_lifetime.to_be_bytes());
        bytes.extend_from_slice(&prefix.preferred_lifetime.to_be_bytes());
        bytes.extend_from_slice(&[0; 4]);
        bytes.extend_from_slice(&prefix.prefix.to_be_bytes());
        bytes
    }

    fn envelope() -> Envelope {
        Envelope {
            source: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
            destination: 0xfe80_0000_0000_0000_0000_0000_0000_0002,
            hop_limit: HOP_LIMIT,
            extension_length: 0,
            security_overhead: 0,
            checksum_destination: None,
        }
    }

    struct TestReceiver {
        role: Role,
        target: u128,
        valid: bool,
        proxied: bool,
        tentative: bool,
        redirect_destination: u128,
        first_hop: Option<u128>,
        configured_mtu: Option<u32>,
    }

    impl ReceiverView for TestReceiver {
        fn role(&self) -> Role {
            self.role
        }
        fn valid(&self, target: u128) -> bool {
            target == self.target && self.valid
        }
        fn proxied(&self, target: u128) -> bool {
            target == self.target && self.proxied
        }
        fn tentative(&self, target: u128) -> bool {
            target == self.target && self.tentative
        }
        fn first_hop(&self, destination: u128) -> Option<u128> {
            if destination == self.redirect_destination {
                self.first_hop
            } else {
                None
            }
        }
        fn configured_mtu(&self) -> Option<u32> {
            self.configured_mtu
        }
    }

    fn receiver(role: Role) -> TestReceiver {
        TestReceiver {
            role,
            target: envelope().destination,
            valid: true,
            proxied: false,
            tentative: false,
            redirect_destination: envelope().destination,
            first_hop: Some(envelope().source),
            configured_mtu: Some(1400),
        }
    }

    fn headers() -> Vec<Header> {
        let mut headers = vec![Header::RouterSolicitation];
        for high in [false, true] {
            headers.push(Header::RouterAdvertisement {
                cur_hop_limit: if high { 255 } else { 0 },
                managed: high,
                other: !high,
                router_lifetime: if high { u16::MAX } else { 0 },
                reachable_time: if high { 3_600_000 } else { 0 },
                retrans_timer: 1000,
            });
            let target = if high {
                envelope().source
            } else {
                envelope().destination
            };
            headers.push(Header::NeighborSolicitation { target });
            headers.push(Header::NeighborAdvertisement {
                router: high,
                solicited: high,
                overrides: !high,
                target,
            });
            headers.push(Header::Redirect {
                target,
                destination: target,
            });
        }
        headers
    }

    fn options() -> Vec<NdOption> {
        vec![
            NdOption::SourceLinkLayer([2, 1, 2, 3, 4, 5]),
            NdOption::SourceLinkLayer([0xfe; 6]),
            NdOption::TargetLinkLayer([2, 6, 7, 8, 9, 10]),
            NdOption::TargetLinkLayer([0; 6]),
            NdOption::PrefixInformation(PrefixInformation {
                prefix_len: 64,
                on_link: true,
                autonomous: true,
                valid_lifetime: u32::MAX,
                preferred_lifetime: 600,
                prefix: 0x2001_0db8_0001_0000_0000_0000_0000_0000,
            }),
            NdOption::PrefixInformation(PrefixInformation {
                prefix_len: 128,
                on_link: false,
                autonomous: false,
                valid_lifetime: 0,
                preferred_lifetime: 0,
                prefix: u128::MAX,
            }),
            NdOption::Mtu(1280),
            NdOption::Mtu(u32::MAX),
            NdOption::RedirectedHeader(Span { start: 0, end: 0 }),
            NdOption::RedirectedHeader(Span { start: 0, end: 40 }),
            NdOption::Unknown {
                kind: 0,
                data: Span { start: 1, end: 7 },
            },
            NdOption::Unknown {
                kind: 255,
                data: Span { start: 0, end: 14 },
            },
        ]
    }

    fn advertisement(router_lifetime: u16, reachable_time: u32) -> Header {
        Header::RouterAdvertisement {
            cur_hop_limit: 64,
            managed: false,
            other: false,
            router_lifetime,
            reachable_time,
            retrans_timer: 1000,
        }
    }

    /// RFC 4861 sections 4.6.2 and 6.2.1 bind the sender: the values the
    /// options above held before they moved into range are refused, each
    /// with its own error, and the bounds themselves are sent.
    #[test]
    fn values_a_sender_must_not_send_are_refused() -> Result<(), Error> {
        let prefix = |prefix_len, valid_lifetime, preferred_lifetime, prefix| PrefixInformation {
            prefix_len,
            on_link: true,
            autonomous: true,
            valid_lifetime,
            preferred_lifetime,
            prefix,
        };
        let refused = [
            (prefix(255, 0, 0, 0), Error::PrefixLength),
            (prefix(129, 0, 0, 0), Error::PrefixLength),
            (prefix(128, 0, u32::MAX, 0), Error::PreferredLifetime),
            (prefix(64, u32::MAX, 600, 1), Error::PrefixBits),
            (prefix(0, 0, 0, 1 << 127), Error::PrefixBits),
        ];
        for (info, error) in refused {
            assert_eq!(
                PutOption::new(NdOption::PrefixInformation(info), &[]).err(),
                Some(error)
            );
            assert_eq!(
                PutMessage::new(envelope(), advertisement(0, 0), &peer_prefix(info)).err(),
                Some(error)
            );
        }
        let kept = [
            prefix(128, u32::MAX, u32::MAX, u128::MAX),
            prefix(64, 600, 600, 0x2001_0db8_0001_0000_0000_0000_0000_0000),
            prefix(0, 0, 0, 0),
        ];
        for info in kept {
            let bytes = emit_in(PutOption::new(NdOption::PrefixInformation(info), &[])?, 1);
            assert_eq!(bytes, peer_prefix(info));
            assert!(PutMessage::new(envelope(), advertisement(0, 0), &bytes).is_ok());
        }
        for (lifetime, reachable, error) in [
            (0, u32::MAX, Some(Error::ReachableTime)),
            (0, 3_600_001, Some(Error::ReachableTime)),
            (0, 3_600_000, None),
            (1, 0, Some(Error::RouterLifetime)),
            (3, 0, Some(Error::RouterLifetime)),
            (4, 0, None),
            (u16::MAX, 0, None),
        ] {
            assert_eq!(
                PutMessage::new(envelope(), advertisement(lifetime, reachable), &[]).err(),
                error
            );
        }
        Ok(())
    }

    #[test]
    fn headers_options_and_checksums_survive_every_cut() -> Result<(), Error> {
        let mut encoded_options = Vec::new();
        for option in options() {
            encoded_options.extend(emit_in(PutOption::new(option, &[0; 64])?, 1));
        }
        for header in headers() {
            let bytes = emit_in(PutMessage::new(envelope(), header, &encoded_options)?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(&mut Message::raw(envelope())?, &bytes, 0, &mut tree)?
                    == bytes.len()
            );
            tree.closed();
            let found = same_however_cut(
                || Message::raw(envelope()).expect("valid hop limit"),
                &bytes,
            )?;
            assert!(
                found
                    .iter()
                    .any(|fed| matches!(fed, Fed::More(Event::Header(value)) if *value == header))
            );
            assert!(
                found
                    .last()
                    .is_some_and(|fed| matches!(fed, Fed::Last(Event::End)))
            );
            assert!(
                found
                    .iter()
                    .filter(|fed| matches!(fed, Fed::More(Event::Option(_))))
                    .count()
                    == options().len()
            );
            let mut offset = bytes
                .len()
                .checked_sub(encoded_options.len())
                .ok_or(Error::Length)?;
            let mut actual = found.iter().filter_map(|fed| match fed {
                Fed::More(Event::Option(option)) => Some(*option),
                _ => None,
            });
            for mut expected in options() {
                let length = emit_in(PutOption::new(expected, &[0; 64])?, 7).len();
                let end = offset.checked_add(length).ok_or(Error::Length)?;
                match &mut expected {
                    NdOption::RedirectedHeader(span) => {
                        *span = Span {
                            start: offset.checked_add(8).ok_or(Error::Length)?,
                            end,
                        };
                    }
                    NdOption::Unknown { data, .. } => {
                        *data = Span {
                            start: offset.checked_add(2).ok_or(Error::Length)?,
                            end,
                        };
                    }
                    _ => {}
                }
                assert!(actual.next() == Some(expected));
                offset = end;
            }
            assert!(actual.next().is_none() && offset == bytes.len());
            let packet = pnet_packet::icmpv6::Icmpv6Packet::new(&bytes).ok_or(Error::Length)?;
            assert!(
                pnet_packet::icmpv6::checksum(
                    &packet,
                    &core::net::Ipv6Addr::from(envelope().source),
                    &core::net::Ipv6Addr::from(envelope().destination)
                ) == packet.get_checksum()
            );
            let mut changed = bytes.clone();
            let last = changed.last_mut().ok_or(Error::Length)?;
            *last ^= 1;
            assert!(run(Message::raw(envelope())?, &[&changed]).is_err());
            for cut in 1..bytes.len() {
                let prefix = bytes.get(..cut).ok_or(Error::Length)?;
                assert!(run(Message::raw(envelope())?, &[prefix]).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn pending_header_is_preserved_when_end_makes_the_final_event() -> Result<(), Error> {
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        let mut parser = Message::raw(envelope())?;
        let mut piece = Piece::new(bytes.as_slice());
        parser.feed(&mut piece);
        let mut unread = Piece::new([1; 8]);
        assert!(!parser.feed(&mut unread) && unread.start() == 0);
        parser.end()?;
        assert!(matches!(
            parser.next(),
            Some(Ok(Fed::More(Event::Header(Header::RouterSolicitation))))
        ));
        assert!(matches!(parser.next(), Some(Ok(Fed::Last(Event::End)))));
        assert!(parser.next().is_none());
        parser.reset();
        assert!(run(parser, &[&bytes]).is_ok());
        Ok(())
    }

    #[test]
    fn receiver_context_checks_role_target_route_and_options() -> Result<(), Error> {
        let rs = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        assert_eq!(
            run(
                Message::receiving(envelope(), receiver(Role::Host))?,
                &[&rs]
            ),
            Err(Error::Receiver)
        );
        assert!(
            run(
                Message::receiving(envelope(), receiver(Role::Router))?,
                &[&rs]
            )
            .is_ok()
        );

        let ns = emit_in(
            PutMessage::new(
                envelope(),
                Header::NeighborSolicitation {
                    target: envelope().destination,
                },
                &[],
            )?,
            1,
        );
        let mut no_target = receiver(Role::Host);
        no_target.valid = false;
        assert_eq!(
            run(Message::receiving(envelope(), no_target)?, &[&ns]),
            Err(Error::Receiver)
        );
        assert!(
            run(
                Message::receiving(envelope(), receiver(Role::Host))?,
                &[&ns]
            )
            .is_ok()
        );

        let redirect = emit_in(
            PutMessage::new(
                envelope(),
                Header::Redirect {
                    target: envelope().destination,
                    destination: envelope().destination,
                },
                &[],
            )?,
            1,
        );
        let mut wrong_hop = receiver(Role::Host);
        wrong_hop.first_hop = Some(envelope().destination);
        assert_eq!(
            run(Message::receiving(envelope(), wrong_hop)?, &[&redirect]),
            Err(Error::Receiver)
        );
        assert!(
            run(
                Message::receiving(envelope(), receiver(Role::Host))?,
                &[&redirect]
            )
            .is_ok()
        );

        let prefix = NdOption::PrefixInformation(PrefixInformation {
            prefix_len: 64,
            on_link: true,
            autonomous: false,
            valid_lifetime: 600,
            preferred_lifetime: 300,
            prefix: 0xfe80_0000_0000_0000_0000_0000_0000_0000,
        });
        let mut options = emit_in(PutOption::new(prefix, &[])?, 1);
        options.extend(emit_in(PutOption::new(NdOption::Mtu(1450), &[])?, 1));
        options.extend(emit_in(PutOption::new(NdOption::Mtu(1300), &[])?, 1));
        let ra = emit_in(
            PutMessage::new(
                envelope(),
                Header::RouterAdvertisement {
                    cur_hop_limit: 0,
                    managed: false,
                    other: false,
                    router_lifetime: 0,
                    reachable_time: 0,
                    retrans_timer: 0,
                },
                &options,
            )?,
            1,
        );
        let found = run(
            Message::receiving(envelope(), receiver(Role::Host))?,
            &[&ra],
        )?;
        assert_eq!(
            found
                .iter()
                .filter(|event| matches!(event, Fed::More(Event::Option(_))))
                .count(),
            1
        );
        assert!(
            found
                .iter()
                .any(|event| matches!(event, Fed::More(Event::Option(NdOption::Mtu(1300)))))
        );
        Ok(())
    }

    #[test]
    fn receiving_prefix_information_ignores_reserved_address_bits() -> Result<(), Error> {
        let header = Header::RouterAdvertisement {
            cur_hop_limit: 0,
            managed: false,
            other: false,
            router_lifetime: 0,
            reachable_time: 0,
            retrans_timer: 0,
        };
        for (prefix_len, expected) in [
            (0, 0),
            (1, 0x8000_0000_0000_0000_0000_0000_0000_0000),
            (7, 0xfe00_0000_0000_0000_0000_0000_0000_0000),
            (8, 0xff00_0000_0000_0000_0000_0000_0000_0000),
            (63, 0xffff_ffff_ffff_fffe_0000_0000_0000_0000),
            (64, 0xffff_ffff_ffff_ffff_0000_0000_0000_0000),
            (65, 0xffff_ffff_ffff_ffff_8000_0000_0000_0000),
            (127, 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_fffe),
            (128, u128::MAX),
        ] {
            let prefix = PrefixInformation {
                prefix_len,
                on_link: false,
                autonomous: false,
                valid_lifetime: 600,
                preferred_lifetime: 300,
                prefix: u128::MAX,
            };
            let options = peer_prefix(prefix);
            let bytes = peer_message(envelope(), header, &options)?;
            let found = run(
                Message::receiving(envelope(), receiver(Role::Host))?,
                &[&bytes],
            )?;
            assert_eq!(
                found,
                vec![
                    Fed::More(Event::Header(header)),
                    Fed::More(Event::Option(NdOption::PrefixInformation(
                        PrefixInformation {
                            prefix: expected,
                            ..prefix
                        }
                    ))),
                    Fed::Last(Event::End),
                ]
            );
        }
        Ok(())
    }

    #[test]
    fn receiving_rejects_a_used_prefix_with_an_impossible_length() -> Result<(), Error> {
        let advertisement = Header::RouterAdvertisement {
            cur_hop_limit: 0,
            managed: false,
            other: false,
            router_lifetime: 0,
            reachable_time: 0,
            retrans_timer: 0,
        };
        for prefix_len in [129, 255] {
            let options = peer_prefix(PrefixInformation {
                prefix_len,
                on_link: false,
                autonomous: false,
                valid_lifetime: 600,
                preferred_lifetime: 300,
                prefix: 0,
            });
            let bytes = peer_message(envelope(), advertisement, &options)?;
            assert_eq!(
                run(
                    Message::receiving(envelope(), receiver(Role::Host))?,
                    &[&bytes]
                ),
                Err(Error::OptionLength)
            );
            let bytes = peer_message(envelope(), Header::RouterSolicitation, &options)?;
            let found = run(
                Message::receiving(envelope(), receiver(Role::Router))?,
                &[&bytes],
            )?;
            assert_eq!(
                found,
                vec![
                    Fed::More(Event::Header(Header::RouterSolicitation)),
                    Fed::Last(Event::End),
                ]
            );
        }
        Ok(())
    }

    #[test]
    fn rejected_receiver_stream_never_emits_end() -> Result<(), Error> {
        let rs = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        let mut parser = Message::receiving(envelope(), receiver(Role::Host))?;
        let mut piece = Piece::new(rs.as_slice());
        parser.feed(&mut piece);
        assert_eq!(parser.next(), Some(Err(Error::Receiver)));
        parser.end()?;
        assert!(parser.next().is_none());
        Ok(())
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn checksum_length_wraps_at_four_octets() -> Result<(), Error> {
        let long = (u32::MAX as usize) + 3;
        assert_eq!(
            checksum_value(checksum(envelope()), long)?,
            checksum_value(checksum(envelope()), 2)?
        );
        Ok(())
    }

    #[test]
    fn checksum_uses_final_destination_with_extensions() -> Result<(), Error> {
        let mut env = envelope();
        env.extension_length = 8;
        env.security_overhead = 24;
        env.checksum_destination = Some(ALL_NODES);
        let bytes = emit_in(PutMessage::new(env, Header::RouterSolicitation, &[])?, 1);
        let packet = pnet_packet::icmpv6::Icmpv6Packet::new(&bytes).ok_or(Error::Length)?;
        assert_eq!(
            pnet_packet::icmpv6::checksum(
                &packet,
                &core::net::Ipv6Addr::from(env.source),
                &core::net::Ipv6Addr::from(ALL_NODES)
            ),
            packet.get_checksum()
        );
        assert!(run(Message::raw(env)?, &[&bytes]).is_ok());
        env.checksum_destination = None;
        assert_eq!(run(Message::raw(env)?, &[&bytes]), Err(Error::Checksum));
        Ok(())
    }

    #[test]
    fn option_units_type_and_code_are_checked() -> Result<(), Error> {
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        for option_kind in [1, 2, 3, 4, 5, 255] {
            let mut changed = bytes.clone();
            changed.extend([option_kind, 0]);
            assert!(run(Message::raw(envelope())?, &[&changed]).is_err());
        }
        for at in [0, 1] {
            let mut changed = bytes.clone();
            *changed.get_mut(at).ok_or(Error::Length)? = 255;
            assert!(run(Message::raw(envelope())?, &[&changed]).is_err());
        }
        let mut invalid = envelope();
        invalid.hop_limit = 254;
        assert!(Message::raw(invalid).is_err());
        Ok(())
    }

    #[test]
    fn unused_options_do_not_reject_an_otherwise_valid_message() -> Result<(), Error> {
        for header in headers() {
            for kind in [1, 2, 3, 4, 5, 255] {
                for units in [1, 2, 4, 255] {
                    let mut bytes = emit_in(PutMessage::new(envelope(), header, &[])?, 1);
                    bytes.extend([kind, units]);
                    bytes.resize(bytes.len() + usize::from(units) * 8 - 2, 0);
                    bytes[2..4].fill(0);
                    let mut sum = checksum(envelope());
                    sum.feed(&mut Piece::new(bytes.as_slice()));
                    let check = checksum_value(sum, bytes.len())?;
                    bytes[2..4].copy_from_slice(&check.to_be_bytes());
                    let result = run(Message::raw(envelope())?, &[&bytes]);
                    let malformed = match kind {
                        1 | 2 | 5 => units != 1,
                        3 => units != 4,
                        _ => false,
                    };
                    let used = match header {
                        Header::RouterSolicitation => kind == 1,
                        Header::NeighborSolicitation { .. } => matches!(kind, 1 | 14),
                        Header::RouterAdvertisement { .. } => matches!(kind, 1 | 3 | 5),
                        Header::NeighborAdvertisement { .. } => kind == 2,
                        Header::Redirect { .. } => matches!(kind, 2 | 4),
                    };
                    if used && malformed {
                        assert_eq!(result, Err(Error::OptionLength));
                    } else {
                        let events = result?;
                        assert!(matches!(events.last(), Some(Fed::Last(Event::End))));
                        if malformed {
                            assert!(matches!(events.get(1),
                                Some(Fed::More(Event::Option(NdOption::Unknown { kind: found, .. })))
                                    if *found == kind));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn reserved_fields_are_ignored_on_input_and_rejected_in_encoded_options() -> Result<(), Error> {
        let mut opts = emit_in(PutOption::new(NdOption::Mtu(1280), &[])?, 1);
        let original = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &opts)?,
            1,
        );
        *opts.get_mut(2).ok_or(Error::Length)? = 255;
        assert!(PutMessage::new(envelope(), Header::RouterSolicitation, &opts).is_err());
        let mut changed = original.clone();
        *changed.get_mut(4).ok_or(Error::Length)? = 255;
        *changed.get_mut(10).ok_or(Error::Length)? = 255;
        changed.get_mut(2..4).ok_or(Error::Length)?.fill(0);
        let mut sum = checksum(envelope());
        sum.feed(&mut Piece::new(changed.as_slice()));
        let checksum = checksum_value(sum, changed.len())?;
        changed
            .get_mut(2..4)
            .ok_or(Error::Length)?
            .copy_from_slice(&checksum.to_be_bytes());
        assert!(
            run(Message::raw(envelope())?, &[&changed])?
                == run(Message::raw(envelope())?, &[&original])?
        );
        Ok(())
    }

    #[test]
    fn neighbor_discovery_address_constraints_are_enforced() -> Result<(), Error> {
        let mut env = envelope();
        env.source = 1;
        assert!(
            PutMessage::new(
                env,
                Header::RouterAdvertisement {
                    cur_hop_limit: 0,
                    managed: false,
                    other: false,
                    router_lifetime: 0,
                    reachable_time: 0,
                    retrans_timer: 0,
                },
                &[]
            )
            .is_err()
        );
        assert!(
            PutMessage::new(
                env,
                Header::Redirect {
                    target: env.destination,
                    destination: env.destination
                },
                &[]
            )
            .is_err()
        );
        assert!(
            PutMessage::new(
                envelope(),
                Header::NeighborSolicitation { target: ALL_NODES },
                &[]
            )
            .is_err()
        );
        env = envelope();
        env.destination = ALL_NODES;
        assert!(
            PutMessage::new(
                env,
                Header::NeighborAdvertisement {
                    router: false,
                    solicited: true,
                    overrides: false,
                    target: env.source,
                },
                &[]
            )
            .is_err()
        );
        env = envelope();
        env.source = 0;
        let target = env.destination;
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &[]).is_err());
        let octets = target.to_be_bytes();
        let low = octets.get(13..).ok_or(Error::Length)?;
        let mut destination = [0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, 0, 0, 0];
        destination
            .get_mut(13..)
            .ok_or(Error::Length)?
            .copy_from_slice(low);
        env.destination = u128::from_be_bytes(destination);
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &[]).is_ok());
        let slla = emit_in(PutOption::new(NdOption::SourceLinkLayer([0; 6]), &[])?, 1);
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &slla).is_err());
        assert!(PutMessage::new(env, Header::RouterSolicitation, &slla).is_err());
        Ok(())
    }

    #[test]
    fn unspecified_source_reception_checks_the_group_prefix() -> Result<(), Error> {
        let env = Envelope {
            source: 0,
            destination: 0xff02_0000_0000_0000_0000_0001_ff00_0003,
            hop_limit: HOP_LIMIT,
            extension_length: 0,
            security_overhead: 0,
            checksum_destination: None,
        };
        let header = Header::NeighborSolicitation {
            target: envelope().destination,
        };
        assert!(matches!(
            PutMessage::new(env, header, &[]),
            Err(Error::Destination)
        ));
        let mut bytes = vec![0; 24];
        assert_eq!(fixed::emit(header, 0, &mut bytes)?, 24);
        let mut sum = checksum(env);
        sum.feed(&mut Piece::new(bytes.as_slice()));
        let check = checksum_value(sum, bytes.len())?;
        fixed::emit(header, check, &mut bytes)?;
        let found = same_however_cut(|| Message::raw(env).expect("valid hop limit"), &bytes)?;
        assert_eq!(
            found,
            vec![Fed::More(Event::Header(header)), Fed::Last(Event::End)]
        );
        Ok(())
    }

    #[test]
    fn a_short_option_preserves_the_first_error() {
        let mut env = envelope();
        env.source = 0;
        let refused = |bytes: &[u8]| PutMessage::new(env, Header::RouterSolicitation, bytes).err();
        assert_eq!(
            refused(&[option::SOURCE_LINK_LAYER]),
            Some(Error::SourceLinkLayer)
        );

        let mut bytes = [option::REDIRECTED_HEADER, 2, 1, 0, 0, 0, 0, 0];
        assert_eq!(refused(&bytes[..7]), Some(Error::Cut));
        assert_eq!(refused(&bytes), Some(Error::Reserved));
        bytes[2] = 0;
        assert_eq!(refused(&bytes), Some(Error::Cut));
    }

    #[test]
    fn checksum_length_uses_all_four_pseudo_header_octets() -> Result<(), Error> {
        let mut options = Vec::new();
        for _ in 0..33 {
            options.extend([255, 255]);
            options.resize(options.len() + 2038, 0);
        }
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &options)?,
            1024,
        );
        assert!(bytes.len() > 65535);
        let packet = pnet_packet::icmpv6::Icmpv6Packet::new(&bytes).ok_or(Error::Length)?;
        assert_eq!(
            pnet_packet::icmpv6::checksum(
                &packet,
                &core::net::Ipv6Addr::from(envelope().source),
                &core::net::Ipv6Addr::from(envelope().destination)
            ),
            packet.get_checksum()
        );
        let found = run(Message::raw(envelope())?, &[&bytes])?;
        assert!(matches!(found.last(), Some(Fed::Last(Event::End))));
        Ok(())
    }
}

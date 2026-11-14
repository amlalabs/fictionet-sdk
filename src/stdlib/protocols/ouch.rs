//! Nasdaq OUCH 5.0: every inbound and outbound order entry message as a
//! [`Wire`](fictionet::stdlib::codec::Wire) value, with typed optional appendages, and a sans-IO
//! exchange-side state machine that tracks open orders, so a world can be
//! a fake exchange.
//! Message tables use [`codec::layout!`](fictionet::stdlib::codec::layout!).
//!
//! `Exchange` is caller-driven order state. It leaves acceptance and execution
//! decisions to world code. This module has no stream decoder, SoupBinTCP login
//! session, server layer, or live transport.
//!
//! OUCH is Nasdaq's native order entry protocol. A client enters,
//! replaces, cancels and modifies orders ([`Inbound`]); the exchange
//! answers with accepted, replaced, canceled, executed and rejected
//! messages ([`Outbound`]). This module follows the
//! [OUCH 5.0 Order Entry Specification](https://www.nasdaqtrader.com/content/technicalsupport/specifications/TradingProducts/Ouch5.0.pdf),
//! revision 1.05 of October 7, 2025. Section numbers below are that
//! document's.
//!
//! Each message has a type byte and fixed fields; most end with a two-byte
//! appendage length and a list of TagValue options ([`Options`], 1.2,
//! Appendix A). Where the specification makes the appendage optional, the
//! message holds `Option<Options>` and `None` means the length field is
//! absent. Integers are unsigned and big-endian; alpha fields are ASCII
//! padded on the right with spaces ([`Alpha`]); prices are eight bytes with
//! four implied decimal places ([`Price`]); timestamps are eight bytes of
//! nanoseconds since midnight. One-byte code fields are kept as the byte
//! (`u8`); [`codes`] names the listed values.
//!
//! OUCH rides SoupBinTCP: inbound messages in unsequenced data packets,
//! outbound messages in sequenced data packets (1.1). Parse each packet's
//! payload as [`Inbound`] or [`Outbound`] with
//! [`Wire::parse`](fictionet::stdlib::codec::Wire::parse). [`Exchange`] is
//! the exchange side of one OUCH port: UserRefNum sequencing, open orders
//! by [`Token`], and the replies the specification defines; the world
//! decides what to accept, execute and cancel.
//!
//! ```
//! use fictionet::stdlib::protocols::session::Action;
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::codec::field::Alpha;
//! use fictionet::stdlib::protocols::ouch::{
//!     EnterOrder, Event, Exchange, ExchangeConfig, Inbound, Options, Outbound, Side, Token,
//! };
//! use fictionet::stdlib::protocols::soupbintcp::Packet;
//!
//! // The client's Enter Order, in a SoupBinTCP unsequenced data packet.
//! let enter = EnterOrder {
//!     user_ref: 1,
//!     side: Side::Buy,
//!     quantity: 100,
//!     symbol: Alpha::right_padded("ZVZZT")?,
//!     price: "10.25".parse()?,
//!     time_in_force: b'0',
//!     display: b'Y',
//!     capacity: b'A',
//!     intermarket_sweep: b'N',
//!     cross_type: b'N',
//!     cl_ord_id: Alpha::right_padded("ORDER1")?,
//!     options: Options::default(),
//! };
//! let packet = Packet::UnsequencedData(enter.to_bytes()?).to_bytes()?;
//!
//! // The exchange reads it and the world accepts the order.
//! let Packet::UnsequencedData(payload) = Packet::parse(&packet)? else { unreachable!() };
//! let mut exchange = Exchange::new(ExchangeConfig::default())?;
//! let actions = exchange.receive(&Inbound::parse(&payload)?, 1_000)?;
//! let token = Token { user_ref_idx: 0, user_ref: 1 };
//! assert_eq!(actions, [Action::Event(Event::EnterRequested(token))]);
//! let Outbound::OrderAccepted(accepted) = exchange.accept(token, 2_000)? else { unreachable!() };
//! assert_eq!((accepted.quantity, accepted.order_state), (100, b'L'));
//!
//! // A fill of 40 shares: the order stays open with 60.
//! let fill = exchange.execute(token, 40, "10.25".parse()?, b'A', 3_000)?;
//! let reply = Packet::SequencedData(fill.to_bytes()?);
//! assert_eq!(exchange.order(token).unwrap().quantity, 60);
//! # let _ = reply;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use fictionet::stdlib::codec::field::{self, Alpha};
use fictionet::stdlib::protocols::session::Action;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::fmt;
use std::str::FromStr;

/// Bytes in a TagValue element's length and tag (1.2).
pub const TAG_HEADER: usize = 2;
/// The longest option value: a TagValue length counts the tag, in one byte.
pub const MAX_OPTION_VALUE: usize = u8::MAX as usize - 1;
/// The longest appendage the two-byte length can describe.
pub const MAX_APPENDAGE: usize = u16::MAX as usize;
/// Shares on an order or replace must be below this (2.1, 2.2).
pub const MAX_ORDER_QUANTITY: u32 = 1_000_000;
/// The special price that marks a market order for a cross (1.2).
pub const MARKET_PRICE: Price = Price(0x7fff_ffff);

/// The default most open and pending orders an [`Exchange`] tracks.
pub const DEFAULT_MAX_ORDERS: usize = 100_000;
/// The most orders an [`Exchange`] may be configured to track.
pub const MAX_ORDERS: usize = 1 << 24;
/// The default most executions an [`Exchange`] remembers for breaks.
pub const DEFAULT_MAX_EXECUTIONS: usize = 100_000;
/// The most executions an [`Exchange`] may be configured to remember.
pub const MAX_EXECUTIONS: usize = 1 << 24;
/// The most firms an [`Exchange`] can hold disabled at once.
pub const MAX_DISABLED_FIRMS: usize = 1_024;

/// Why bytes or a value were refused, or why an [`Exchange`] refused an
/// operation. A refused operation leaves the exchange unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes are shorter or longer than the message's fields and
    /// appendage, or empty.
    Length,
    /// An unknown message type byte, or bytes of another type than the
    /// one asked for.
    Type(u8),
    /// An alpha field has a byte outside printable ASCII.
    Field,
    /// A side other than "B", "S", "T" or "E".
    Side(u8),
    /// A TagValue element with length 0, a known option with the wrong
    /// size, or, when writing, a value too long or an [`Opt::Other`] with
    /// a known tag.
    Option(u8),
    /// An appendage longer than [`MAX_APPENDAGE`].
    TooLong,
    /// A decimal price with more than four places, or too large.
    Price,
    /// An [`Exchange`] configuration value outside its named limits.
    Config,
    /// No open order, or no pending enter or replace, has this token.
    UnknownToken(Token),
    /// An execute or cancel of zero shares, or more than are open.
    Shares,
    /// No remembered execution has this match number.
    UnknownMatch(u64),
    /// Order reference or match numbers ran out.
    Exhausted,
    /// A time earlier than one already used.
    Time,
}
fictionet::error_display!(Error, f, {
    Error::Length => f.write_str("OUCH message length is wrong"),
    Error::Type(t) => write!(f, "unexpected OUCH message type {t:#04x}"),
    Error::Field => f.write_str("OUCH alpha field is invalid"),
    Error::Side(s) => write!(f, "invalid OUCH side {s:#04x}"),
    Error::Option(t) => write!(f, "invalid OUCH option, tag {t}"),
    Error::TooLong => f.write_str("OUCH appendage is too long"),
    Error::Price => f.write_str("OUCH price is invalid"),
    Error::Config => f.write_str("OUCH exchange configuration is out of range"),
    Error::UnknownToken(t) => write!(f, "no OUCH order {t:?}"),
    Error::Shares => f.write_str("OUCH share count is invalid"),
    Error::UnknownMatch(m) => write!(f, "no OUCH execution {m}"),
    Error::Exhausted => f.write_str("OUCH numbering is exhausted"),
    Error::Time => f.write_str("OUCH exchange time went backwards"),
});

fictionet::fixed_fields!(Field, take, array; Error, Error::Length;
    from_be_bytes, to_be_bytes; u8, u16, u32, u64, i32);

/// A price: eight bytes with four implied decimal places. The raw value
/// 102500 is $10.2500 (1.2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Price(pub u64);
impl fmt::Display for Price {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{:04}", self.0 / 10_000, self.0 % 10_000)
    }
}
impl FromStr for Price {
    type Err = Error;
    /// Reads "10.25" or "10" as dollars; refuses more than four places.
    fn from_str(s: &str) -> Result<Self, Error> {
        field::parse_decimal(s, 4)
            .map(Self)
            .map_err(|_| Error::Price)
    }
}
impl Field for Price {
    const LEN: usize = 8;
    fn get(b: &[u8]) -> Result<Self, Error> {
        u64::get(b).map(Self)
    }
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
    }
}

// Alpha fields are printable ASCII (1.2): a byte outside 0x20..=0x7e
// refuses the message.
impl<const N: usize> Field for Alpha<N> {
    const LEN: usize = N;
    fn get(b: &[u8]) -> Result<Self, Error> {
        Alpha::new(array(b)?).map_err(|_| Error::Field)
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.as_bytes());
    }
}

/// An eight-byte stock symbol.
pub type Symbol = Alpha<8>;
/// A fourteen-byte customer order identifier.
pub type ClOrdId = Alpha<14>;
/// A four-byte firm identifier.
pub type Firm = Alpha<4>;

/// An order's side (2.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    /// "B": buy.
    Buy,
    /// "S": sell.
    Sell,
    /// "T": sell short.
    SellShort,
    /// "E": sell short exempt.
    SellShortExempt,
}
impl Side {
    /// The byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            Side::Buy => b'B',
            Side::Sell => b'S',
            Side::SellShort => b'T',
            Side::SellShortExempt => b'E',
        }
    }
    /// The side a byte names.
    pub fn from_code(code: u8) -> Result<Self, Error> {
        match code {
            b'B' => Ok(Side::Buy),
            b'S' => Ok(Side::Sell),
            b'T' => Ok(Side::SellShort),
            b'E' => Ok(Side::SellShortExempt),
            other => Err(Error::Side(other)),
        }
    }
}
impl Field for Side {
    const LEN: usize = 1;
    fn get(b: &[u8]) -> Result<Self, Error> {
        Side::from_code(u8::get(b)?)
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.push(self.code());
    }
}

macro_rules! options {
    ($(#[$doc:meta])* $name:ident { $($(#[$vd:meta])* $variant:ident($ty:ty) = $tag:literal,)* }) => {
        $(#[$doc])*
        pub enum $name {
            $($(#[$vd])* $variant($ty),)*
            /// A tag Appendix A does not define, kept as bytes. Writing refuses a
            /// defined tag here.
            Other {
                /// The OptionTag.
                tag: u8,
                /// The value, up to [`MAX_OPTION_VALUE`] bytes.
                value: Vec<u8>,
            },
        }
        impl $name {
            /// The OptionTag.
            pub fn tag(&self) -> u8 {
                match self { $(Self::$variant(_) => $tag,)* Self::Other { tag, .. } => *tag }
            }
            /// Whether Appendix A defines `tag`.
            pub fn is_defined(tag: u8) -> bool { matches!(tag, $($tag)|*) }
            /// Bytes of the value.
            pub fn value_len(&self) -> usize {
                match self { $(Self::$variant(_) => <$ty as Field>::LEN,)* Self::Other { value, .. } => value.len() }
            }
            fn read(tag: u8, v: &[u8]) -> Result<Self, Error> {
                let f = |e| match e { Error::Length => Error::Option(tag), other => other };
                Ok(match tag {
                    $($tag => Self::$variant(<$ty as Field>::get(v).map_err(f)?),)*
                    _ => Self::Other { tag, value: v.to_vec() },
                })
            }
            fn put_value(&self, out: &mut Vec<u8>) {
                match self { $(Self::$variant(v) => v.put(out),)* Self::Other { value, .. } => out.extend_from_slice(value) }
            }
        }
    };
}

options! {
    /// One optional field of an appendage, by its OptionTag (Appendix A).
    /// Sizes are the value's, without the TagValue length and tag.
    #[derive(Clone, Debug, PartialEq, Eq)]
    Opt {
        /// Tag 1, 8 bytes: the reference number on the market data feeds.
        SecondaryOrdRefNum(u64) = 1,
        /// Tag 2, 4 bytes: the entering firm.
        Firm(Firm) = 2,
        /// Tag 3, 4 bytes: minimum quantity.
        MinQty(u32) = 3,
        /// Tag 4, 1 byte: "R" retail designated, "N" not.
        CustomerType(u8) = 4,
        /// Tag 5, 4 bytes: the displayed portion.
        MaxFloor(u32) = 5,
        /// Tag 6, 1 byte: "L" limit, "P" market peg, "M" midpoint peg, "R"
        /// primary peg, "Q" market maker peg, "m" midpoint.
        PriceType(u8) = 6,
        /// Tag 7, 4 bytes: signed peg offset, four decimal places.
        PegOffset(i32) = 7,
        /// Tag 9, 8 bytes: discretion price.
        DiscretionPrice(Price) = 9,
        /// Tag 10, 1 byte: discretion price type, as [`Opt::PriceType`].
        DiscretionPriceType(u8) = 10,
        /// Tag 11, 4 bytes: signed discretion peg offset.
        DiscretionPegOffset(i32) = 11,
        /// Tag 12, 1 byte: "P" post only, "N" no.
        PostOnly(u8) = 12,
        /// Tag 13, 4 bytes: shares for random reserves.
        RandomReserves(u32) = 13,
        /// Tag 14, 4 bytes: route.
        Route(Alpha<4>) = 14,
        /// Tag 15, 4 bytes: seconds to live, under 86400.
        ExpireTime(u32) = 15,
        /// Tag 16, 1 byte: "Y" or "N".
        TradeNow(u8) = 16,
        /// Tag 17, 1 byte: handling instructions.
        HandleInst(u8) = 17,
        /// Tag 18, 1 byte: BBO weight indicator.
        BboWeightIndicator(u8) = 18,
        /// Tag 22, 4 bytes: a restated displayed quantity.
        DisplayQuantity(u32) = 22,
        /// Tag 23, 8 bytes: a restated displayed price.
        DisplayPrice(Price) = 23,
        /// Tag 24, 2 bytes: customer group ID.
        GroupId(u16) = 24,
        /// Tag 25, 1 byte: "Y" shares located for a short sale, "N" not.
        SharesLocated(u8) = 25,
        /// Tag 26, 4 bytes: the broker the locate came from.
        LocateBroker(Alpha<4>) = 26,
        /// Tag 27, 1 byte: side.
        Side(Side) = 27,
        /// Tag 28, 1 byte: the order flow channel within the port.
        UserRefIdx(u8) = 28,
        /// Tag 29, 1 byte: self match prevention strategy.
        AiqStrategy(u8) = 29,
        /// Tag 30, 2 bytes: self match prevention group.
        AiqGroupId(Alpha<2>) = 30,
    }
}

/// An optional appendage: TagValue elements in order (1.2). Each element
/// is a length byte (counting the tag and value), the tag and the value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Options(pub Vec<Opt>);
impl Options {
    /// The appendage holding only `opt`.
    pub fn of(opt: Opt) -> Self {
        Self(vec![opt])
    }
    /// The first option with `tag`.
    pub fn get(&self, tag: u8) -> Option<&Opt> {
        self.0.iter().find(|o| o.tag() == tag)
    }
    /// The UserRefIdx channel, or 0 when absent.
    pub fn user_ref_idx(&self) -> u8 {
        self.0
            .iter()
            .find_map(|o| match o {
                Opt::UserRefIdx(i) => Some(*i),
                _ => None,
            })
            .unwrap_or(0)
    }
    /// The Firm option, when present.
    pub fn firm(&self) -> Option<Firm> {
        self.0.iter().find_map(|o| match o {
            Opt::Firm(f) => Some(*f),
            _ => None,
        })
    }
    /// The Side option, when present.
    pub fn side(&self) -> Option<Side> {
        self.0.iter().find_map(|o| match o {
            Opt::Side(s) => Some(*s),
            _ => None,
        })
    }
    /// The Group ID option, when present.
    pub fn group_id(&self) -> Option<u16> {
        self.0.iter().find_map(|o| match o {
            Opt::GroupId(g) => Some(*g),
            _ => None,
        })
    }
    /// Bytes of the TagValue elements, without the appendage length.
    pub fn wire_len(&self) -> usize {
        self.0.iter().fold(0usize, |n, o| {
            n.saturating_add(TAG_HEADER).saturating_add(o.value_len())
        })
    }
    /// Reads TagValue elements filling all of `b`.
    fn read(mut b: &[u8]) -> Result<Self, Error> {
        let mut opts = Vec::new();
        while let Some((&len, rest)) = b.split_first() {
            let (&tag, rest) = rest.split_first().ok_or(Error::Length)?;
            if len == 0 {
                return Err(Error::Option(tag));
            }
            let (value, rest) = rest
                .split_at_checked(usize::from(len) - 1)
                .ok_or(Error::Length)?;
            opts.push(Opt::read(tag, value)?);
            b = rest;
        }
        Ok(Self(opts))
    }
    fn check(&self) -> Result<(), Error> {
        for o in &self.0 {
            if let Opt::Other { tag, value } = o
                && (Opt::is_defined(*tag) || value.len() > MAX_OPTION_VALUE)
            {
                return Err(Error::Option(*tag));
            }
        }
        if self.wire_len() > MAX_APPENDAGE {
            return Err(Error::TooLong);
        }
        Ok(())
    }
    fn put(&self, out: &mut Vec<u8>) {
        // `check` keeps the length within two bytes and each element's
        // within one.
        out.extend_from_slice(&(self.wire_len() as u16).to_be_bytes());
        for o in &self.0 {
            out.push((o.value_len() + 1) as u8);
            out.push(o.tag());
            o.put_value(out);
        }
    }
}

/// What follows a message's fixed fields: nothing, an appendage, or an
/// appendage whose length field may be absent.
trait Tail: Sized {
    fn get(b: &[u8]) -> Result<Self, Error>;
    fn check(&self) -> Result<(), Error>;
    fn len(&self) -> usize;
    fn put(&self, out: &mut Vec<u8>);
}
impl Tail for () {
    fn get(b: &[u8]) -> Result<Self, Error> {
        if b.is_empty() {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }
    fn check(&self) -> Result<(), Error> {
        Ok(())
    }
    fn len(&self) -> usize {
        0
    }
    fn put(&self, _out: &mut Vec<u8>) {}
}
impl Tail for Options {
    fn get(b: &[u8]) -> Result<Self, Error> {
        let (len, rest) = b.split_at_checked(2).ok_or(Error::Length)?;
        let len = usize::from(u16::get(len)?);
        if rest.len() != len {
            return Err(Error::Length);
        }
        Options::read(rest)
    }
    fn check(&self) -> Result<(), Error> {
        Options::check(self)
    }
    fn len(&self) -> usize {
        2 + self.wire_len()
    }
    fn put(&self, out: &mut Vec<u8>) {
        Options::put(self, out)
    }
}
impl Tail for Option<Options> {
    fn get(b: &[u8]) -> Result<Self, Error> {
        if b.is_empty() {
            Ok(None)
        } else {
            <Options as Tail>::get(b).map(Some)
        }
    }
    fn check(&self) -> Result<(), Error> {
        self.as_ref().map_or(Ok(()), Options::check)
    }
    fn len(&self) -> usize {
        self.as_ref().map_or(0, Tail::len)
    }
    fn put(&self, out: &mut Vec<u8>) {
        if let Some(o) = self {
            Tail::put(o, out);
        }
    }
}

fn envelope(b: &[u8]) -> Result<(u8, &[u8]), Error> {
    let (&kind, body) = b.split_first().ok_or(Error::Length)?;
    Ok((kind, body))
}

fn write_head(kind: u8, len: usize, out: &mut Vec<u8>) -> Result<(), Error> {
    out.reserve(len);
    out.push(kind);
    Ok(())
}

fictionet::stdlib::codec::layout! {
    error = Error; type_error = Error::Type;
    field = Field; take = take; put = Field::put; prefix = 1;
    read = envelope; check = |_, _| Ok(()); write = write_head;
    unknown = |kind, _| Err(Error::Type(kind));
    message = { [#[derive(Clone, Debug, PartialEq, Eq)]]
        /// Bytes before the appendage length (or all of them, for a
        /// message without one), type byte included.
        const FIXED; pub fn wire_len;
    };
    header = {}; tail = {}; tail_ops = (Tail::get, Tail::check, Tail::len, Tail::put);
    items = []; access = {};
    length = {}; variants = {};
    /// A message from the client to the exchange (2), carried in
    /// SoupBinTCP unsequenced data.
    #[derive(Clone, Debug, PartialEq, Eq)]
    Inbound;

    /// "O", Enter Order (2.1).
    EnterOrder = b'O', 45 {
        /// Day-unique and strictly increasing per channel.
        user_ref: u32,
        /// The side.
        side: Side,
        /// Shares, 1 to 999,999.
        quantity: u32,
        /// The symbol.
        symbol: Symbol,
        /// The limit price, or [`MARKET_PRICE`].
        price: Price,
        /// See [`codes::time_in_force`].
        time_in_force: u8,
        /// See [`codes::display`].
        display: u8,
        /// "A" agency, "P" principal, "R" riskless, "O" other.
        capacity: u8,
        /// "Y" eligible, "N" not.
        intermarket_sweep: u8,
        /// See [`codes::cross_type`].
        cross_type: u8,
        /// The client's identifier, not checked for uniqueness.
        cl_ord_id: ClOrdId,
    } =>
    /// Firm, MinQty, CustomerType, MaxFloor, PriceType, PegOffset,
    /// discretion, PostOnly, RandomReserves, ExpireTime, TradeNow,
    /// HandleInst, GroupID, SharesLocated, LocateBroker, UserRefIdx, AIQ.
    options: Options;

    /// "U", Replace Order Request (2.2).
    ReplaceOrder = b'U', 38 {
        /// The order replaced.
        orig_user_ref: u32,
        /// The replacement's UserRefNum, new and increasing.
        user_ref: u32,
        /// Shares liable over the whole chain, executions included.
        quantity: u32,
        /// The replacement's price.
        price: Price,
        /// See [`codes::time_in_force`].
        time_in_force: u8,
        /// See [`codes::display`].
        display: u8,
        /// "Y" eligible, "N" not.
        intermarket_sweep: u8,
        /// The replacement's client identifier.
        cl_ord_id: ClOrdId,
    } =>
    /// The Enter Order options except Firm and GroupID, plus Side.
    options: Options;

    /// "X", Cancel Order Request (2.3).
    CancelOrder = b'X', 9 {
        /// The order.
        user_ref: u32,
        /// The new intended order size; 0 cancels the rest.
        quantity: u32,
    } =>
    /// UserRefIdx. The appendage is optional on this message.
    options: Option<Options>;

    /// "M", Modify Order Request (2.4).
    ModifyOrder = b'M', 10 {
        /// The order.
        user_ref: u32,
        /// The new side: S to E, S to T or E to T.
        side: Side,
        /// The new intended order size; it may not grow.
        quantity: u32,
    } =>
    /// UserRefIdx, SharesLocated, LocateBroker. Optional on this message.
    options: Option<Options>;

    /// "C", Mass Cancel Request (2.5).
    MassCancel = b'C', 17 {
        /// Day-unique and strictly increasing per channel.
        user_ref: u32,
        /// The firm whose orders to cancel.
        firm: Firm,
        /// The symbol, or blank for all.
        symbol: Symbol,
    } =>
    /// Side, Group ID, UserRefIdx.
    options: Options;

    /// "D", Disable Order Entry Request (2.6).
    DisableOrderEntry = b'D', 9 {
        /// Day-unique and strictly increasing per channel.
        user_ref: u32,
        /// The firm to block.
        firm: Firm,
    } =>
    /// UserRefIdx.
    options: Options;

    /// "E", Enable Order Entry Request (2.7).
    EnableOrderEntry = b'E', 9 {
        /// Day-unique and strictly increasing per channel.
        user_ref: u32,
        /// The firm to unblock.
        firm: Firm,
    } =>
    /// UserRefIdx.
    options: Options;

    /// "Q", Account Query Request (2.8).
    AccountQuery = b'Q', 1 {
    } =>
    /// UserRefIdx. Optional on this message.
    options: Option<Options>;
}

fictionet::stdlib::codec::layout! {
    error = Error; type_error = Error::Type;
    field = Field; take = take; put = Field::put; prefix = 1;
    read = envelope; check = |_, _| Ok(()); write = write_head;
    unknown = |kind, _| Err(Error::Type(kind));
    message = { [#[derive(Clone, Debug, PartialEq, Eq)]]
        /// Bytes before the appendage length (or all of them, for a
        /// message without one), type byte included.
        const FIXED; pub fn wire_len;
    };
    header = {}; tail = {}; tail_ops = (Tail::get, Tail::check, Tail::len, Tail::put);
    items = []; access = {};
    length = {}; variants = {};
    /// A message from the exchange to the client (3), carried in
    /// SoupBinTCP sequenced data.
    #[derive(Clone, Debug, PartialEq, Eq)]
    Outbound;

    /// "S", System Event (3.1).
    SystemEvent = b'S', 10 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// "S" start of day, "E" end of day.
        event: u8,
    } =>
    /// No appendage.
    end: ();

    /// "A", Order Accepted (3.2).
    OrderAccepted = b'A', 62 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order's UserRefNum as entered.
        user_ref: u32,
        /// The side as entered.
        side: Side,
        /// Shares accepted.
        quantity: u32,
        /// The symbol as entered.
        symbol: Symbol,
        /// The accepted price, at least as good as entered.
        price: Price,
        /// The accepted time in force.
        time_in_force: u8,
        /// The accepted display.
        display: u8,
        /// The exchange's day-unique order reference number.
        order_ref: u64,
        /// The capacity.
        capacity: u8,
        /// "Y" eligible, "N" not.
        intermarket_sweep: u8,
        /// The cross type as entered.
        cross_type: u8,
        /// "L" live, "D" dead (accepted and canceled at once).
        order_state: u8,
        /// The client's identifier.
        cl_ord_id: ClOrdId,
    } =>
    /// The accepted options.
    options: Options;

    /// "U", Order Replaced (3.3).
    OrderReplaced = b'U', 66 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order replaced.
        orig_user_ref: u32,
        /// The replacement's UserRefNum.
        user_ref: u32,
        /// The side.
        side: Side,
        /// Shares left on the book after the replace.
        quantity: u32,
        /// The symbol.
        symbol: Symbol,
        /// The accepted price.
        price: Price,
        /// The accepted time in force.
        time_in_force: u8,
        /// The accepted display.
        display: u8,
        /// The replacement's order reference number.
        order_ref: u64,
        /// The capacity.
        capacity: u8,
        /// "Y" eligible, "N" not.
        intermarket_sweep: u8,
        /// The cross type.
        cross_type: u8,
        /// "L" live, "D" dead.
        order_state: u8,
        /// The replacement's client identifier.
        cl_ord_id: ClOrdId,
    } =>
    /// The accepted options.
    options: Options;

    /// "C", Order Canceled (3.4).
    OrderCanceled = b'C', 18 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// Shares taken off, incremental.
        quantity: u32,
        /// See [`codes::cancel_reason`].
        reason: u8,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "D", AIQ Canceled (3.5): reduced by self match prevention.
    AiqCanceled = b'D', 32 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// Shares taken off, incremental.
        decrement_shares: u32,
        /// Always "Q".
        reason: u8,
        /// Shares that would have executed.
        quantity_prevented: u32,
        /// The price it would have executed at.
        execution_price: Price,
        /// The liquidity flag it would have had.
        liquidity_flag: u8,
        /// The strategy used.
        aiq_strategy: u8,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "E", Order Executed (3.6).
    OrderExecuted = b'E', 34 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// Shares executed, incremental.
        quantity: u32,
        /// The execution price.
        price: Price,
        /// See Appendix D.
        liquidity_flag: u8,
        /// Shared by both sides of the trade.
        match_number: u64,
    } =>
    /// UserRefIdx.
    options: Options;

    /// "B", Broken Trade (3.7).
    BrokenTrade = b'B', 36 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// The execution broken.
        match_number: u64,
        /// See [`codes::broken_trade_reason`].
        reason: u8,
        /// The client's identifier.
        cl_ord_id: ClOrdId,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "J", Rejected (3.8): an Enter or Replace was refused.
    OrderRejected = b'J', 29 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order or replacement.
        user_ref: u32,
        /// See [`codes::reject_reason`].
        reason: u16,
        /// The client's identifier.
        cl_ord_id: ClOrdId,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "P", Cancel Pending (3.9): a cross order will be canceled after the
    /// cross.
    CancelPending = b'P', 13 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "I", Cancel Reject (3.10): a partial cancel of a cross order was
    /// refused.
    CancelReject = b'I', 13 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "T", Order Priority Update (3.11).
    PriorityUpdate = b'T', 30 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// The limit price.
        price: Price,
        /// The new display.
        display: u8,
        /// The new order reference number.
        order_ref: u64,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;

    /// "M", Order Modified (3.12).
    OrderModified = b'M', 18 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// The side as modified.
        side: Side,
        /// Shares outstanding.
        quantity: u32,
    } =>
    /// UserRefIdx, SharesLocated, LocateBroker; present only for a
    /// nonzero channel.
    options: Option<Options>;

    /// "R", Order Restated (3.13).
    OrderRestated = b'R', 14 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The order.
        user_ref: u32,
        /// "R" refresh of display, "P" update of displayed price.
        reason: u8,
    } =>
    /// Display Quantity, Display Price, SecondaryOrdRefNum, UserRefIdx.
    options: Options;

    /// "X", Mass Cancel Response (3.14).
    MassCancelResponse = b'X', 25 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The request's UserRefNum.
        user_ref: u32,
        /// The firm.
        firm: Firm,
        /// The symbol, or blank.
        symbol: Symbol,
    } =>
    /// Side, Group ID, UserRefIdx, as requested.
    options: Options;

    /// "G", Disable Order Entry Response (3.15).
    DisableOrderEntryResponse = b'G', 17 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The request's UserRefNum.
        user_ref: u32,
        /// The firm.
        firm: Firm,
    } =>
    /// UserRefIdx.
    options: Options;

    /// "K", Enable Order Entry Response (3.16).
    EnableOrderEntryResponse = b'K', 17 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The request's UserRefNum.
        user_ref: u32,
        /// The firm.
        firm: Firm,
    } =>
    /// UserRefIdx.
    options: Options;

    /// "Q", Account Query Response (3.17).
    AccountQueryResponse = b'Q', 13 {
        /// Nanoseconds since midnight.
        timestamp: u64,
        /// The next UserRefNum the channel may use.
        next_user_ref: u32,
    } =>
    /// UserRefIdx, present only for a nonzero channel.
    options: Option<Options>;
}

/// The values the specification lists for one-byte and reason fields.
pub mod codes {
    /// Time in force (2.1).
    pub mod time_in_force {
        /// "0": day, market hours.
        pub const DAY: u8 = b'0';
        /// "3": immediate or cancel.
        pub const IOC: u8 = b'3';
        /// "5": extended hours.
        pub const GTX: u8 = b'5';
        /// "6": good till time (needs ExpireTime).
        pub const GTT: u8 = b'6';
        /// "E": after hours.
        pub const AFTER_HOURS: u8 = b'E';
    }
    /// Display (2.1, 3.2).
    pub mod display {
        /// "Y": visible.
        pub const VISIBLE: u8 = b'Y';
        /// "N": hidden.
        pub const HIDDEN: u8 = b'N';
        /// "A": attributable.
        pub const ATTRIBUTABLE: u8 = b'A';
        /// "Z": conformant (outbound only).
        pub const CONFORMANT: u8 = b'Z';
    }
    /// Cross types (2.1).
    pub mod cross_type {
        /// "N": continuous market.
        pub const CONTINUOUS: u8 = b'N';
        /// "O": opening cross.
        pub const OPENING: u8 = b'O';
        /// "C": closing cross.
        pub const CLOSING: u8 = b'C';
        /// "H": halt or IPO cross.
        pub const HALT_IPO: u8 = b'H';
        /// "S": supplemental.
        pub const SUPPLEMENTAL: u8 = b'S';
        /// "R": retail (BX only).
        pub const RETAIL: u8 = b'R';
        /// "E": extended life.
        pub const EXTENDED_LIFE: u8 = b'E';
        /// "A": after hours close.
        pub const AFTER_HOURS_CLOSE: u8 = b'A';
    }
    /// Order states (3.2).
    pub mod order_state {
        /// "L": live.
        pub const LIVE: u8 = b'L';
        /// "D": dead, accepted and canceled at once.
        pub const DEAD: u8 = b'D';
    }
    /// System event codes (3.1).
    pub mod event {
        /// "S": start of day.
        pub const START_OF_DAY: u8 = b'S';
        /// "E": end of day.
        pub const END_OF_DAY: u8 = b'E';
    }
    /// Order cancel reasons (Appendix B).
    pub mod cancel_reason {
        /// "D": regulatory restriction.
        pub const REGULATORY: u8 = b'D';
        /// "E": closed.
        pub const CLOSED: u8 = b'E';
        /// "F": post only, would be price slid for NMS.
        pub const POST_ONLY_NMS: u8 = b'F';
        /// "G": post only, would be price slid by a displayed order.
        pub const POST_ONLY: u8 = b'G';
        /// "H": halted.
        pub const HALTED: u8 = b'H';
        /// "I": immediate or cancel.
        pub const IMMEDIATE_OR_CANCEL: u8 = b'I';
        /// "K": market collars.
        pub const MARKET_COLLARS: u8 = b'K';
        /// "Q": self match prevention.
        pub const SELF_MATCH_PREVENTION: u8 = b'Q';
        /// "S": supervisory.
        pub const SUPERVISORY: u8 = b'S';
        /// "T": time in force expired.
        pub const TIMEOUT: u8 = b'T';
        /// "U": user requested.
        pub const USER_REQUESTED: u8 = b'U';
        /// "X": open protection.
        pub const OPEN_PROTECTION: u8 = b'X';
        /// "Z": system cancel.
        pub const SYSTEM: u8 = b'Z';
        /// "e": direct listing capital raise order exceeds shares offered.
        pub const DLCR_EXCEEDS_OFFERED: u8 = b'e';
    }
    /// Broken trade reasons (3.7).
    pub mod broken_trade_reason {
        /// "E": clearly erroneous.
        pub const ERRONEOUS: u8 = b'E';
        /// "C": both parties consented.
        pub const CONSENT: u8 = b'C';
        /// "S": supervisory.
        pub const SUPERVISORY: u8 = b'S';
        /// "X": external third party.
        pub const EXTERNAL: u8 = b'X';
    }
    /// Order reject reasons (Appendix C), a selection.
    pub mod reject_reason {
        /// Halted.
        pub const HALTED: u16 = 0x0007;
        /// Invalid side.
        pub const INVALID_SIDE: u16 = 0x0009;
        /// Processing error.
        pub const PROCESSING_ERROR: u16 = 0x000a;
        /// Firm not authorized.
        pub const FIRM_NOT_AUTHORIZED: u16 = 0x000c;
        /// Other.
        pub const OTHER: u16 = 0x000f;
        /// Invalid quantity.
        pub const INVALID_QUANTITY: u16 = 0x0013;
        /// Replace not allowed.
        pub const REPLACE_NOT_ALLOWED: u16 = 0x0015;
        /// Invalid symbol.
        pub const INVALID_SYMBOL: u16 = 0x0017;
        /// Invalid price.
        pub const INVALID_PRICE: u16 = 0x001d;
    }
}

/// An order's identity on one port: the UserRefIdx channel (0 when the
/// option is absent) and the UserRefNum (1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Token {
    /// The order flow channel.
    pub user_ref_idx: u8,
    /// The UserRefNum within the channel.
    pub user_ref: u32,
}

/// The limits and numbering of an [`Exchange`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExchangeConfig {
    /// The firm of orders that name none.
    pub default_firm: Firm,
    /// The most open and pending orders, 1 to [`MAX_ORDERS`]. An Enter
    /// past it is rejected with Processing Error.
    pub max_orders: usize,
    /// The most executions remembered for [`Exchange::break_trade`], 1 to
    /// [`MAX_EXECUTIONS`]. The oldest are forgotten.
    pub max_executions: usize,
    /// The first order reference number assigned.
    pub first_order_ref: u64,
    /// The first match number assigned.
    pub first_match: u64,
}
impl Default for ExchangeConfig {
    fn default() -> Self {
        Self {
            default_firm: Alpha::from(*b"FCTN"),
            max_orders: DEFAULT_MAX_ORDERS,
            max_executions: DEFAULT_MAX_EXECUTIONS,
            first_order_ref: 1,
            first_match: 1,
        }
    }
}

/// An order an [`Exchange`] tracks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Order {
    /// The order's identity.
    pub token: Token,
    /// False until [`Exchange::accept`].
    pub live: bool,
    /// The side.
    pub side: Side,
    /// Open shares.
    pub quantity: u32,
    /// Shares executed over the order's replace chain.
    pub executed: u32,
    /// The symbol.
    pub symbol: Symbol,
    /// The price.
    pub price: Price,
    /// The time in force.
    pub time_in_force: u8,
    /// The display.
    pub display: u8,
    /// The capacity.
    pub capacity: u8,
    /// Intermarket sweep eligibility.
    pub intermarket_sweep: u8,
    /// The cross type.
    pub cross_type: u8,
    /// The client's identifier.
    pub cl_ord_id: ClOrdId,
    /// The exchange's order reference number; 0 until accepted.
    pub order_ref: u64,
    /// The firm: the Firm option, or [`ExchangeConfig::default_firm`].
    pub firm: Firm,
    /// The options as entered.
    pub options: Options,
}

/// Why a request was ignored, as the specification says to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ignored {
    /// A UserRefNum not above the channel's last: a retransmission (1.2).
    Retransmission(Token),
    /// No open order has this token (2.2, 2.3).
    UnknownOrder(Token),
    /// A cancel or modify that does not reduce the order (2.3, 2.4).
    NoReduction(Token),
    /// A modify to a side change other than S to E, S to T or E to T.
    SideChange(Token),
    /// A disable request when [`MAX_DISABLED_FIRMS`] are disabled. No
    /// Disable Order Entry Response is sent and the UserRefNum is not
    /// consumed, so the client may send it again later.
    TooManyFirms(Firm),
}

/// What an [`Exchange`] reports to the world.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// A valid Enter Order. Answer with [`Exchange::accept`] or
    /// [`Exchange::reject`].
    EnterRequested(Token),
    /// A valid Replace Order for an open order. Answer with
    /// [`Exchange::accept`] or [`Exchange::reject`] on the replacement.
    ReplaceRequested {
        /// The open order.
        original: Token,
        /// The replacement.
        replacement: Token,
    },
    /// The request was dropped without a reply.
    Ignored(Ignored),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PendingReplace {
    original: Token,
    request: ReplaceOrder,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Execution {
    token: Token,
    cl_ord_id: ClOrdId,
}

/// The exchange side of one OUCH port, without I/O.
///
/// Pass each inbound message to [`receive`](Self::receive), send every
/// [`Action::Send`] in order, and answer each [`Event::EnterRequested`]
/// and [`Event::ReplaceRequested`] with [`accept`](Self::accept) or
/// [`reject`](Self::reject). The world drives executions and its own
/// cancels with [`execute`](Self::execute), [`cancel`](Self::cancel) and
/// [`break_trade`](Self::break_trade). Timestamps are nanoseconds since
/// midnight, read by the caller.
///
/// The exchange applies the rules the specification states: UserRefNums
/// must be nonzero and increase per UserRefIdx channel. Zero, lower and
/// repeated references are ignored as retransmissions (1.2), including
/// enable and disable requests; quantities must be 1 to 999,999
/// (2.1); a replace of an order that is not open, or with a used
/// UserRefNum, is ignored, and one with an invalid quantity cancels the
/// original (2.2); a cancel sets the order's open shares and is ignored if
/// it would not reduce them (2.3); a modify may only reduce shares and
/// change S to E, S to T or E to T (2.4). Replies carry the UserRefIdx
/// option when the request's channel is not 0.
///
/// Open orders, pending enters and pending replaces together are bounded
/// by [`ExchangeConfig::max_orders`], remembered executions by
/// [`ExchangeConfig::max_executions`] and disabled firms by
/// [`MAX_DISABLED_FIRMS`]. Each message costs time in proportion to what
/// it changes, not to the orders open, except a mass cancel, which scans
/// them. Times must not go backwards. An `Err` leaves the exchange
/// unchanged.
#[derive(Clone, Debug)]
pub struct Exchange {
    config: ExchangeConfig,
    orders: BTreeMap<Token, Order>,
    /// Pending replaces by replacement token.
    replaces: HashMap<Token, PendingReplace>,
    /// The replacement token of each original with a pending replace.
    replacing: HashMap<Token, Token>,
    last: HashMap<u8, u32>,
    disabled: Vec<Firm>,
    /// The last `max_executions` executions, oldest first: entry `i` has
    /// match number `next_match - len + i`. Broken ones are `None`.
    executions: VecDeque<Option<Execution>>,
    next_order_ref: u64,
    next_match: u64,
    now: u64,
}
impl Exchange {
    /// An exchange with no orders. Refuses limits outside their ranges.
    pub fn new(config: ExchangeConfig) -> Result<Self, Error> {
        if !(1..=MAX_ORDERS).contains(&config.max_orders)
            || !(1..=MAX_EXECUTIONS).contains(&config.max_executions)
        {
            return Err(Error::Config);
        }
        Ok(Self {
            config,
            orders: BTreeMap::new(),
            replaces: HashMap::new(),
            replacing: HashMap::new(),
            last: HashMap::new(),
            disabled: Vec::new(),
            executions: VecDeque::new(),
            next_order_ref: config.first_order_ref,
            next_match: config.first_match,
            now: 0,
        })
    }
    /// An order, open or awaiting [`accept`](Self::accept).
    pub fn order(&self, token: Token) -> Option<&Order> {
        self.orders.get(&token)
    }
    /// Every tracked order, in ascending UserRefIdx order, then ascending
    /// UserRefNum order within each channel.
    pub fn orders(&self) -> impl Iterator<Item = &Order> {
        self.orders.values()
    }
    /// The next UserRefNum the channel may use, or `None` once it has
    /// used `u32::MAX`.
    pub fn next_user_ref(&self, user_ref_idx: u8) -> Option<u32> {
        self.last
            .get(&user_ref_idx)
            .map_or(Some(1), |n| n.checked_add(1))
    }
    /// Whether order entry is disabled for `firm`.
    pub fn is_disabled(&self, firm: Firm) -> bool {
        self.disabled.contains(&firm)
    }

    /// Handles one inbound message. Refuses a time before the last one
    /// used.
    pub fn receive(
        &mut self,
        message: &Inbound,
        now: u64,
    ) -> Result<Vec<Action<Outbound, Event>>, Error> {
        self.check_time(now)?;
        self.now = now;
        Ok(match message {
            Inbound::EnterOrder(m) => self.enter(m, now),
            Inbound::ReplaceOrder(m) => self.replace(m, now),
            Inbound::CancelOrder(m) => {
                let idx = m.options.as_ref().map_or(0, Options::user_ref_idx);
                self.cancel_request(
                    Token {
                        user_ref_idx: idx,
                        user_ref: m.user_ref,
                    },
                    m.quantity,
                    now,
                )
            }
            Inbound::ModifyOrder(m) => self.modify(m, now),
            Inbound::MassCancel(m) => self.mass_cancel(m, now),
            Inbound::DisableOrderEntry(m) => self.entry(m.user_ref, m.firm, &m.options, false, now),
            Inbound::EnableOrderEntry(m) => self.entry(m.user_ref, m.firm, &m.options, true, now),
            Inbound::AccountQuery(m) => {
                let idx = m.options.as_ref().map_or(0, Options::user_ref_idx);
                // A channel that used u32::MAX has no next UserRefNum;
                // the response then carries 0, which is never valid.
                vec![Action::Send(
                    AccountQueryResponse {
                        timestamp: now,
                        next_user_ref: self.next_user_ref(idx).unwrap_or(0),
                        options: reply(idx),
                    }
                    .into(),
                )]
            }
        })
    }

    /// Accepts a pending enter or replace and returns the Accepted or
    /// Replaced message. A replace leaves `quantity` less the chain's
    /// executions open; with none left the reply says Order Dead.
    pub fn accept(&mut self, token: Token, now: u64) -> Result<Outbound, Error> {
        self.check_time(now)?;
        let order_ref = self.next_order_ref;
        let next = order_ref.checked_add(1).ok_or(Error::Exhausted)?;
        if let Some(pending) = self.replaces.get(&token) {
            let original = self
                .orders
                .get(&pending.original)
                .ok_or(Error::UnknownToken(pending.original))?;
            let r = &pending.request;
            let open = r.quantity.saturating_sub(original.executed);
            let order = Order {
                token,
                live: true,
                quantity: open,
                price: r.price,
                time_in_force: r.time_in_force,
                display: r.display,
                intermarket_sweep: r.intermarket_sweep,
                cl_ord_id: r.cl_ord_id,
                order_ref,
                side: r.options.side().unwrap_or(original.side),
                options: inherit(&original.options, &r.options),
                ..original.clone()
            };
            let reply = OrderReplaced {
                timestamp: now,
                orig_user_ref: pending.original.user_ref,
                user_ref: token.user_ref,
                side: order.side,
                quantity: open,
                symbol: order.symbol,
                price: order.price,
                time_in_force: order.time_in_force,
                display: order.display,
                order_ref,
                capacity: order.capacity,
                intermarket_sweep: order.intermarket_sweep,
                cross_type: order.cross_type,
                order_state: if open == 0 {
                    codes::order_state::DEAD
                } else {
                    codes::order_state::LIVE
                },
                cl_ord_id: order.cl_ord_id,
                options: r.options.clone(),
            };
            let original = pending.original;
            self.replaces.remove(&token);
            self.replacing.remove(&original);
            self.orders.remove(&original);
            if open > 0 {
                self.orders.insert(token, order);
            }
            self.next_order_ref = next;
            self.now = now;
            return Ok(reply.into());
        }
        let order = self
            .orders
            .get_mut(&token)
            .filter(|o| !o.live)
            .ok_or(Error::UnknownToken(token))?;
        order.live = true;
        order.order_ref = order_ref;
        self.next_order_ref = next;
        self.now = now;
        Ok(OrderAccepted {
            timestamp: now,
            user_ref: token.user_ref,
            side: order.side,
            quantity: order.quantity,
            symbol: order.symbol,
            price: order.price,
            time_in_force: order.time_in_force,
            display: order.display,
            order_ref,
            capacity: order.capacity,
            intermarket_sweep: order.intermarket_sweep,
            cross_type: order.cross_type,
            order_state: codes::order_state::LIVE,
            cl_ord_id: order.cl_ord_id,
            options: order.options.clone(),
        }
        .into())
    }

    /// Rejects a pending enter or replace with an Appendix C `reason`. A
    /// rejected replace leaves the original order as it was (2.2).
    pub fn reject(&mut self, token: Token, reason: u16, now: u64) -> Result<Outbound, Error> {
        self.check_time(now)?;
        let cl_ord_id = if let Some(p) = self.replaces.remove(&token) {
            self.replacing.remove(&p.original);
            p.request.cl_ord_id
        } else {
            let o = self
                .orders
                .get(&token)
                .filter(|o| !o.live)
                .ok_or(Error::UnknownToken(token))?;
            let id = o.cl_ord_id;
            self.orders.remove(&token);
            id
        };
        self.now = now;
        Ok(rejected(token, reason, cl_ord_id, now))
    }

    /// Executes `quantity` shares of an open order at `price` with an
    /// Appendix D liquidity flag, and returns the Executed message with a
    /// new match number. The order closes when no shares are left.
    pub fn execute(
        &mut self,
        token: Token,
        quantity: u32,
        price: Price,
        liquidity_flag: u8,
        now: u64,
    ) -> Result<Outbound, Error> {
        self.check_time(now)?;
        let order = self.open(token)?;
        if quantity == 0 || quantity > order.quantity {
            return Err(Error::Shares);
        }
        let match_number = self.next_match;
        let next = match_number.checked_add(1).ok_or(Error::Exhausted)?;
        let cl_ord_id = order.cl_ord_id;
        self.next_match = next;
        self.now = now;
        self.take(token, quantity, true);
        if self.executions.len() >= self.config.max_executions {
            self.executions.pop_front();
        }
        self.executions
            .push_back(Some(Execution { token, cl_ord_id }));
        Ok(OrderExecuted {
            timestamp: now,
            user_ref: token.user_ref,
            quantity,
            price,
            liquidity_flag,
            match_number,
            options: reply(token.user_ref_idx).unwrap_or_default(),
        }
        .into())
    }

    /// Cancels `quantity` open shares of an order for the exchange's own
    /// `reason` (Appendix B), and returns the Canceled message.
    pub fn cancel(
        &mut self,
        token: Token,
        quantity: u32,
        reason: u8,
        now: u64,
    ) -> Result<Outbound, Error> {
        self.check_time(now)?;
        let order = self.open(token)?;
        if quantity == 0 || quantity > order.quantity {
            return Err(Error::Shares);
        }
        self.now = now;
        self.take(token, quantity, false);
        Ok(canceled(token, quantity, reason, now))
    }

    /// Breaks a remembered execution and returns the Broken Trade message
    /// with an [`codes::broken_trade_reason`].
    pub fn break_trade(
        &mut self,
        match_number: u64,
        reason: u8,
        now: u64,
    ) -> Result<Outbound, Error> {
        self.check_time(now)?;
        let unknown = Error::UnknownMatch(match_number);
        // Match numbers are consecutive, so the slot is found by index.
        let back = self.next_match.checked_sub(match_number).ok_or(unknown)?;
        let len = self.executions.len();
        let i = usize::try_from(back)
            .ok()
            .and_then(|back| len.checked_sub(back))
            .ok_or(unknown)?;
        let e = self
            .executions
            .get_mut(i)
            .and_then(Option::take)
            .ok_or(unknown)?;
        self.now = now;
        Ok(BrokenTrade {
            timestamp: now,
            user_ref: e.token.user_ref,
            match_number,
            reason,
            cl_ord_id: e.cl_ord_id,
            options: reply(e.token.user_ref_idx),
        }
        .into())
    }

    /// A System Event message.
    pub fn system_event(&mut self, event: u8, now: u64) -> Result<Outbound, Error> {
        self.check_time(now)?;
        self.now = now;
        Ok(SystemEvent {
            timestamp: now,
            event,
            end: (),
        }
        .into())
    }

    fn check_time(&self, now: u64) -> Result<(), Error> {
        if now < self.now {
            Err(Error::Time)
        } else {
            Ok(())
        }
    }

    fn open(&self, token: Token) -> Result<&Order, Error> {
        self.orders
            .get(&token)
            .filter(|o| o.live)
            .ok_or(Error::UnknownToken(token))
    }
    /// Takes shares off an open order, checked by the caller, and closes
    /// it at zero, dropping any replace waiting on it.
    fn take(&mut self, token: Token, quantity: u32, executed: bool) {
        let Some(order) = self.orders.get_mut(&token) else {
            return;
        };
        order.quantity -= quantity;
        if executed {
            order.executed = order.executed.saturating_add(quantity);
        }
        if order.quantity == 0 {
            self.orders.remove(&token);
            if let Some(replacement) = self.replacing.remove(&token) {
                self.replaces.remove(&replacement);
            }
        }
    }
    /// Consumes a UserRefNum if it is above the channel's last.
    fn consume(&mut self, token: Token) -> bool {
        if !self.fresh(token) {
            return false;
        }
        self.last.insert(token.user_ref_idx, token.user_ref);
        true
    }
    fn fresh(&self, token: Token) -> bool {
        token.user_ref > self.last.get(&token.user_ref_idx).copied().unwrap_or(0)
    }
    fn firm_of(&self, options: &Options) -> Firm {
        options
            .firm()
            .filter(|f| !f.is_blank())
            .unwrap_or(self.config.default_firm)
    }

    fn enter(&mut self, m: &EnterOrder, now: u64) -> Vec<Action<Outbound, Event>> {
        let token = Token {
            user_ref_idx: m.options.user_ref_idx(),
            user_ref: m.user_ref,
        };
        if !self.consume(token) {
            return vec![Action::Event(Event::Ignored(Ignored::Retransmission(
                token,
            )))];
        }
        let firm = self.firm_of(&m.options);
        let reason = if m.quantity == 0 || m.quantity >= MAX_ORDER_QUANTITY {
            Some(codes::reject_reason::INVALID_QUANTITY)
        } else if self.is_disabled(firm) {
            Some(codes::reject_reason::FIRM_NOT_AUTHORIZED)
        } else if self.orders.len() + self.replaces.len() >= self.config.max_orders {
            Some(codes::reject_reason::PROCESSING_ERROR)
        } else {
            None
        };
        if let Some(reason) = reason {
            return vec![Action::Send(rejected(token, reason, m.cl_ord_id, now))];
        }
        self.orders.insert(
            token,
            Order {
                token,
                live: false,
                side: m.side,
                quantity: m.quantity,
                executed: 0,
                symbol: m.symbol,
                price: m.price,
                time_in_force: m.time_in_force,
                display: m.display,
                capacity: m.capacity,
                intermarket_sweep: m.intermarket_sweep,
                cross_type: m.cross_type,
                cl_ord_id: m.cl_ord_id,
                order_ref: 0,
                firm,
                options: m.options.clone(),
            },
        );
        vec![Action::Event(Event::EnterRequested(token))]
    }

    fn replace(&mut self, m: &ReplaceOrder, now: u64) -> Vec<Action<Outbound, Event>> {
        let idx = m.options.user_ref_idx();
        let original = Token {
            user_ref_idx: idx,
            user_ref: m.orig_user_ref,
        };
        let replacement = Token {
            user_ref_idx: idx,
            user_ref: m.user_ref,
        };
        let busy = self.replacing.contains_key(&original);
        let Some(order) = self.orders.get(&original).filter(|o| o.live && !busy) else {
            return vec![Action::Event(Event::Ignored(Ignored::UnknownOrder(
                original,
            )))];
        };
        if !self.fresh(replacement) {
            return vec![Action::Event(Event::Ignored(Ignored::Retransmission(
                replacement,
            )))];
        }
        if m.quantity == 0 || m.quantity >= MAX_ORDER_QUANTITY {
            // 2.2, case 2: the original leaves the book and the
            // replacement UserRefNum is not consumed. The specification
            // names no cancel reason; this uses System.
            let open = order.quantity;
            self.take(original, open, false);
            return vec![Action::Send(canceled(
                original,
                open,
                codes::cancel_reason::SYSTEM,
                now,
            ))];
        }
        self.consume(replacement);
        if self.orders.len() + self.replaces.len() >= self.config.max_orders {
            // A pending replace counts against the limit like a pending
            // enter; a rejected replace leaves the original as it was.
            return vec![Action::Send(rejected(
                replacement,
                codes::reject_reason::PROCESSING_ERROR,
                m.cl_ord_id,
                now,
            ))];
        }
        self.replacing.insert(original, replacement);
        self.replaces.insert(
            replacement,
            PendingReplace {
                original,
                request: m.clone(),
            },
        );
        vec![Action::Event(Event::ReplaceRequested {
            original,
            replacement,
        })]
    }

    fn cancel_request(
        &mut self,
        token: Token,
        quantity: u32,
        now: u64,
    ) -> Vec<Action<Outbound, Event>> {
        let Ok(order) = self.open(token) else {
            return vec![Action::Event(Event::Ignored(Ignored::UnknownOrder(token)))];
        };
        if quantity >= order.quantity {
            return vec![Action::Event(Event::Ignored(Ignored::NoReduction(token)))];
        }
        let decrement = order.quantity - quantity;
        self.take(token, decrement, false);
        vec![Action::Send(canceled(
            token,
            decrement,
            codes::cancel_reason::USER_REQUESTED,
            now,
        ))]
    }

    fn modify(&mut self, m: &ModifyOrder, now: u64) -> Vec<Action<Outbound, Event>> {
        let idx = m.options.as_ref().map_or(0, Options::user_ref_idx);
        let token = Token {
            user_ref_idx: idx,
            user_ref: m.user_ref,
        };
        let Ok(order) = self.open(token) else {
            return vec![Action::Event(Event::Ignored(Ignored::UnknownOrder(token)))];
        };
        let allowed = order.side == m.side
            || matches!(
                (order.side, m.side),
                (Side::Sell, Side::SellShortExempt | Side::SellShort)
                    | (Side::SellShortExempt, Side::SellShort)
            );
        if !allowed {
            return vec![Action::Event(Event::Ignored(Ignored::SideChange(token)))];
        }
        if m.quantity > order.quantity {
            return vec![Action::Event(Event::Ignored(Ignored::NoReduction(token)))];
        }
        let decrement = order.quantity - m.quantity;
        if let Some(o) = self.orders.get_mut(&token) {
            o.side = m.side;
        }
        if decrement > 0 {
            self.take(token, decrement, false);
        }
        vec![Action::Send(
            OrderModified {
                timestamp: now,
                user_ref: m.user_ref,
                side: m.side,
                quantity: m.quantity,
                options: reply(idx),
            }
            .into(),
        )]
    }

    fn mass_cancel(&mut self, m: &MassCancel, now: u64) -> Vec<Action<Outbound, Event>> {
        let token = Token {
            user_ref_idx: m.options.user_ref_idx(),
            user_ref: m.user_ref,
        };
        if !self.consume(token) {
            return vec![Action::Event(Event::Ignored(Ignored::Retransmission(
                token,
            )))];
        }
        let firm = if m.firm.is_blank() {
            self.config.default_firm
        } else {
            m.firm
        };
        let side = m.options.side();
        let group = m.options.group_id();
        let mut hits: Vec<(Token, u32)> = self
            .orders
            .values()
            .filter(|o| {
                o.live
                    && o.firm == firm
                    && (m.symbol.is_blank() || o.symbol == m.symbol)
                    && side.is_none_or(|s| s == o.side)
                    && group.is_none_or(|g| g == o.options.group_id().unwrap_or(0))
            })
            .map(|o| (o.token, o.quantity))
            .collect();
        hits.sort();
        let mut actions = vec![Action::Send(
            MassCancelResponse {
                timestamp: now,
                user_ref: m.user_ref,
                firm: m.firm,
                symbol: m.symbol,
                options: m.options.clone(),
            }
            .into(),
        )];
        for (t, open) in hits {
            self.take(t, open, false);
            actions.push(Action::Send(canceled(
                t,
                open,
                codes::cancel_reason::USER_REQUESTED,
                now,
            )));
        }
        actions
    }

    fn entry(
        &mut self,
        user_ref: u32,
        firm: Firm,
        options: &Options,
        enable: bool,
        now: u64,
    ) -> Vec<Action<Outbound, Event>> {
        let token = Token {
            user_ref_idx: options.user_ref_idx(),
            user_ref,
        };
        if !self.fresh(token) {
            return vec![Action::Event(Event::Ignored(Ignored::Retransmission(
                token,
            )))];
        }
        let target = if firm.is_blank() {
            self.config.default_firm
        } else {
            firm
        };
        let listed = self.disabled.contains(&target);
        if !enable && !listed && self.disabled.len() >= MAX_DISABLED_FIRMS {
            return vec![Action::Event(Event::Ignored(Ignored::TooManyFirms(target)))];
        }
        if !self.consume(token) {
            return vec![Action::Event(Event::Ignored(Ignored::Retransmission(
                token,
            )))];
        }
        if enable {
            self.disabled.retain(|f| *f != target);
        } else if !listed {
            self.disabled.push(target);
        }
        let options = options.clone();
        vec![Action::Send(if enable {
            EnableOrderEntryResponse {
                timestamp: now,
                user_ref,
                firm,
                options,
            }
            .into()
        } else {
            DisableOrderEntryResponse {
                timestamp: now,
                user_ref,
                firm,
                options,
            }
            .into()
        })]
    }
}

/// A replacement's options: those of the replace, and for a tag it leaves
/// out, the original order's. SharesLocated and LocateBroker are not
/// inherited; a replace must give them again (Appendix A, note 2). Firm
/// and GroupID, which a replace cannot carry, stay the original's (2.2).
fn inherit(original: &Options, replace: &Options) -> Options {
    let mut options = replace.clone();
    for o in &original.0 {
        let tag = o.tag();
        if !matches!(tag, 25 | 26) && replace.get(tag).is_none() {
            options.0.push(o.clone());
        }
    }
    options
}

/// The appendage of a reply: UserRefIdx for a nonzero channel, else none.
fn reply(user_ref_idx: u8) -> Option<Options> {
    (user_ref_idx != 0).then(|| Options::of(Opt::UserRefIdx(user_ref_idx)))
}
fn rejected(token: Token, reason: u16, cl_ord_id: ClOrdId, now: u64) -> Outbound {
    OrderRejected {
        timestamp: now,
        user_ref: token.user_ref,
        reason,
        cl_ord_id,
        options: reply(token.user_ref_idx),
    }
    .into()
}
fn canceled(token: Token, quantity: u32, reason: u8, now: u64) -> Outbound {
    OrderCanceled {
        timestamp: now,
        user_ref: token.user_ref,
        quantity,
        reason,
        options: reply(token.user_ref_idx),
    }
    .into()
}


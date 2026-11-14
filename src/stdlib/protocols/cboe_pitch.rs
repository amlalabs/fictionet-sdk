//! Cboe US Equities Multicast PITCH: the Sequenced Unit Header framing,
//! every PITCH 2.X message and every Gap Request Proxy and Spin Server
//! message as a [`Wire`] value, a framer for the TCP side, a gap detector
//! per unit, and a bounded order book, with no I/O.
//! Message tables use [`codec::layout!`](fictionet::stdlib::codec::layout!).
//!
//! `Unit` supplies complete-value reading and writing and TCP stream framing.
//! `GapDetector` and `Book` track feed state. This module has no GRP or Spin
//! Server session, server layer, or live transport. Callers request gaps and
//! coordinate recovery.
//!
//! PITCH is Cboe's depth-of-book market data feed for its BYX, BZX, EDGA
//! and EDGX equities exchanges (and, with a few extra types and trailing
//! bytes, its options exchanges). This module follows the
//! [Cboe Titanium U.S. Equities/Options Multicast PITCH Specification](https://cdn.cboe.com/resources/techspec/technical-specifications-cboe-titanium-u-s-equitiesoptions-multicast-pitch-specification.pdf),
//! version 2.41.82 of October 2, 2026. Section names below are that
//! document's.
//!
//! Every datagram, and every block on a Gap Request Proxy (GRP) or Spin
//! Server TCP connection, is one [`Unit`]: an eight-byte Sequenced Unit
//! Header (length, count, unit, sequence) and `count` messages. Each
//! message starts with its own one-byte length and a type byte. Binary
//! fields are unsigned and little-endian; alphanumeric fields are ASCII
//! padded on the right with spaces ([`Alpha`]); long prices have four
//! implied decimal places ([`Price`]) and short prices two
//! ([`ShortPrice`]) ("Data Types"). One-byte code fields are kept as the
//! byte (`u8`); [`codes`] names the listed values.
//!
//! Cboe "reserves the right to add message types and grow the length of
//! any message" ("Message Format"). So [`Message::parse`] reads a type it
//! does not know as [`Message::Unknown`], and every message keeps the
//! bytes past the fields it knows in `extra`, so it writes back as read.
//! The options variants of Order Executed, Order Executed at Price/Size
//! and Trade carry a Trade Condition byte in `extra`; the options layout
//! of Trading Status shares its offsets with the equities one
//! ([`TradingStatus`]).
//!
//! [`GapDetector`] follows each unit's sequence numbers across the
//! rollover from 4,294,967,295 to 1 ("Symbol Ranges, Units, and Sequence
//! Numbers") and names the [`Gap`] to request from the GRP. [`Book`]
//! applies the order messages to per-symbol bid and ask levels.
//! Stream items keep [`Error`] for refused units. A Hdr Length below the
//! header size or over the configured limit ends the stream with [`FrameError`].
//!
//! ```
//! use fictionet::stdlib::protocols::cboe_pitch::{
//!     AddOrderShort, Book, BookConfig, GapDetector, Message, ReduceSizeShort, ShortPrice, Side,
//!     Unit,
//! };
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::codec::field::Alpha;
//!
//! // "Sequenced Unit Header with 2 Messages": an Add Order and a Reduce
//! // Size on unit 1, sequence 1.
//! let add = AddOrderShort {
//!     time_offset: 447_000,
//!     order_id: 0x0b1d_568f_775b_4005,
//!     side: Side::Buy,
//!     quantity: 737,
//!     symbol: Alpha::right_padded("ZVZZT")?,
//!     price: ShortPrice(1),
//!     flags: 1,
//!     extra: Vec::new(),
//! };
//! let reduce = ReduceSizeShort {
//!     time_offset: 449_000,
//!     order_id: add.order_id,
//!     canceled_quantity: 737,
//!     extra: Vec::new(),
//! };
//! let unit = Unit::of(1, 1, &[add.into(), reduce.into()])?;
//! let datagram = unit.to_bytes()?;
//! assert_eq!(datagram.len(), 50);
//!
//! // A feed handler checks the sequence, then applies each message.
//! let mut gaps = GapDetector::new();
//! let mut book = Book::new(BookConfig::default())?;
//! let unit = Unit::parse(&datagram)?;
//! let seen = gaps.receive(&unit);
//! assert_eq!((seen.skip, seen.count, seen.gap), (0, 2, None));
//! let mut messages = unit.messages.iter().map(|m| Message::parse(m));
//! book.apply(unit.unit, &messages.next().unwrap()?)?;
//! let symbol = Alpha::right_padded("ZVZZT")?;
//! assert_eq!(book.best_bid(symbol).unwrap().quantity, 737);
//! book.apply(unit.unit, &messages.next().unwrap()?)?;
//! assert_eq!(book.best_bid(symbol), None);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::codec::field::{self, Alpha};
use fictionet::stdlib::protocols::book_levels::{Aggregate, Levels};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::str::FromStr;

/// Bytes in the Sequenced Unit Header.
pub const HEADER_LENGTH: usize = 8;
/// The largest unit the two-byte Hdr Length can describe.
pub const MAX_UNIT_LENGTH: usize = u16::MAX as usize;
/// The most messages one header can count.
pub const MAX_MESSAGES: usize = u8::MAX as usize;
/// The longest message its one-byte Length can describe.
pub const MAX_MESSAGE_LENGTH: usize = u8::MAX as usize;
/// The highest sequence number; the next is 1, never 0 ("Symbol Ranges,
/// Units, and Sequence Numbers").
pub const MAX_SEQUENCE: u32 = u32::MAX;
/// The most messages one Gap Request asks for: its Count is two bytes.
pub const MAX_GAP_COUNT: u32 = u16::MAX as u32;

/// The default most live orders a [`Book`] holds.
pub const DEFAULT_MAX_ORDERS: usize = 1 << 20;
/// The most live orders a [`Book`] may be configured to hold.
pub const MAX_ORDERS: usize = 1 << 26;
/// The default most price levels, over every symbol and side, of a [`Book`].
pub const DEFAULT_MAX_LEVELS: usize = 1 << 18;
/// The most price levels a [`Book`] may be configured to hold.
pub const MAX_LEVELS: usize = 1 << 24;
/// The default most symbols with orders a [`Book`] tracks.
pub const DEFAULT_MAX_SYMBOLS: usize = 16_384;
/// The most symbols a [`Book`] may be configured to track.
pub const MAX_SYMBOLS: usize = 1 << 20;

/// Why bytes or a value were refused, or why a [`Book`] refused a
/// message. A refused message leaves the book unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A message's Length byte disagrees with its bytes, or is shorter
    /// than the type's fields; or a unit's Hdr Length disagrees with its
    /// bytes or messages.
    Length,
    /// Bytes of another message type than the one asked for, or an
    /// [`Unknown`] message written with a type this module defines.
    Type(u8),
    /// A side indicator other than "B" or "S".
    Side(u8),
    /// A unit's Hdr Count disagrees with the messages that follow, or a
    /// unit to write has more than [`MAX_MESSAGES`].
    Count,
    /// A decimal price with more places than the field, or too large.
    Price,
    /// A unit longer than [`MAX_UNIT_LENGTH`].
    TooLong,
    /// A configuration value outside its named limits.
    Config,
    /// An execute, reduce, modify or delete names an order not on the book.
    UnknownOrder(u64),
    /// An add reuses an Order Id on the book.
    DuplicateOrder(u64),
    /// An add with zero shares, or an execute or reduce of more shares
    /// than the order has.
    Shares(u64),
    /// The message's unit differs from the order's.
    Unit(u64),
    /// The book holds [`BookConfig::max_orders`] orders.
    TooManyOrders,
    /// The book holds [`BookConfig::max_levels`] price levels.
    TooManyLevels,
    /// The book holds orders for [`BookConfig::max_symbols`] symbols.
    TooManySymbols,
}
fictionet::error_display!(Error, f, {
    Error::Length => f.write_str("PITCH length is wrong"),
    Error::Type(t) => write!(f, "unexpected PITCH message type {t:#04x}"),
    Error::Side(s) => write!(f, "invalid PITCH side indicator {s:#04x}"),
    Error::Count => f.write_str("PITCH message count is wrong"),
    Error::Price => f.write_str("PITCH price is invalid"),
    Error::TooLong => f.write_str("PITCH unit is too long"),
    Error::Config => f.write_str("PITCH book configuration is out of range"),
    Error::UnknownOrder(id) => write!(f, "PITCH order {id} is not on the book"),
    Error::DuplicateOrder(id) => write!(f, "PITCH order {id} is already on the book"),
    Error::Shares(id) => write!(f, "PITCH order {id} share count is invalid"),
    Error::Unit(id) => write!(f, "PITCH order {id} belongs to another unit"),
    Error::TooManyOrders => f.write_str("PITCH book order limit reached"),
    Error::TooManyLevels => f.write_str("PITCH book price level limit reached"),
    Error::TooManySymbols => f.write_str("PITCH book symbol limit reached"),
});

/// A fault that ends a PITCH unit stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// Hdr Length is less than [`HEADER_LENGTH`].
    Length,
    /// Hdr Length is over the configured limit.
    TooLong,
}
fictionet::error_display!(FrameError, f, {
    FrameError::Length => f.write_str("PITCH length is wrong"),
    FrameError::TooLong => f.write_str("PITCH unit is too long"),
});

fictionet::fixed_fields!(Field, take, array; Error, Error::Length;
    from_le_bytes, to_le_bytes; u8, u16, u32, u64);

/// A Binary Long Price: eight bytes with four implied decimal places. The
/// raw value 9050 is $0.9050 ("Data Types").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Price(pub u64);
impl fmt::Display for Price {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        field::write_decimal(f, self.0, 4)
    }
}
impl FromStr for Price {
    type Err = Error;
    /// Reads "102.5" or "102" as dollars; refuses more than four places.
    fn from_str(s: &str) -> Result<Self, Error> {
        field::parse_decimal(s, 4)
            .map_err(|_| Error::Price)
            .map(Self)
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

/// A Binary Short Price: two bytes with two implied decimal places. The
/// raw value 10250 is $102.50 ("Data Types").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShortPrice(pub u16);
impl ShortPrice {
    /// The same price with four places, as a long price.
    pub fn to_price(self) -> Price {
        Price(u64::from(self.0) * 100)
    }
}
impl fmt::Display for ShortPrice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        field::write_decimal(f, u64::from(self.0), 2)
    }
}
impl FromStr for ShortPrice {
    type Err = Error;
    /// Reads "102.5" as dollars; refuses more than two places.
    fn from_str(s: &str) -> Result<Self, Error> {
        u16::try_from(field::parse_decimal(s, 2).map_err(|_| Error::Price)?)
            .map(Self)
            .map_err(|_| Error::Price)
    }
}
impl Field for ShortPrice {
    const LEN: usize = 2;
    fn get(b: &[u8]) -> Result<Self, Error> {
        u16::get(b).map(Self)
    }
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
    }
}

// Alphanumeric fields are read as they are, any byte included: Cboe's
// Reserved bytes can sit inside one (the options layout of TradingStatus
// keeps two in `symbol`), and a feed may fill them with NUL.
impl<const N: usize> Field for Alpha<N> {
    const LEN: usize = N;
    fn get(b: &[u8]) -> Result<Self, Error> {
        array(b).map(Alpha::from)
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.as_bytes());
    }
}

/// A side indicator ("Add Order Message Fields").
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    /// "B": a buy order, on the bid side of the book.
    Buy,
    /// "S": a sell order, on the ask side of the book.
    Sell,
}
impl Side {
    /// The byte on the wire.
    pub fn code(self) -> u8 {
        match self {
            Side::Buy => b'B',
            Side::Sell => b'S',
        }
    }
}
impl Field for Side {
    const LEN: usize = 1;
    fn get(b: &[u8]) -> Result<Self, Error> {
        match u8::get(b)? {
            b'B' => Ok(Side::Buy),
            b'S' => Ok(Side::Sell),
            other => Err(Error::Side(other)),
        }
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.push(self.code());
    }
}

/// A six-byte symbol, as the long and short messages carry it.
pub type Symbol6 = Alpha<6>;
/// An eight-byte symbol, as the expanded messages carry it. [`Book`] keys
/// every order by this width.
pub type Symbol = Alpha<8>;

/// A message whose type this module does not define. Cboe may add types
/// without notice ("Message Format").
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unknown {
    /// The type byte.
    pub kind: u8,
    /// The bytes after the type byte.
    pub body: Vec<u8>,
}

fn check_length(b: &[u8], len: usize) -> Result<(), Error> {
    if b.len() < len {
        return Err(Error::Length);
    }
    Ok(())
}

fn write_head(kind: u8, len: usize, out: &mut Vec<u8>) -> Result<(), Error> {
    let length = u8::try_from(len).map_err(|_| Error::Length)?;
    out.reserve(len);
    out.push(length);
    out.push(kind);
    Ok(())
}

fn envelope(b: &[u8]) -> Result<(u8, &[u8]), Error> {
    let kind = framed(b)?;
    Ok((kind, &b[2..]))
}

fn write_unknown(u: &Unknown, kinds: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
    if kinds.contains(&u.kind) {
        return Err(Error::Type(u.kind));
    }
    write_head(u.kind, 2 + u.body.len(), out)?;
    out.extend_from_slice(&u.body);
    Ok(())
}

/// Checks a message's Length byte against its bytes and returns its type.
fn framed(b: &[u8]) -> Result<u8, Error> {
    match b {
        [len, kind, ..] if usize::from(*len) == b.len() => Ok(*kind),
        _ => Err(Error::Length),
    }
}

fictionet::stdlib::codec::layout! {
    error = Error; type_error = Error::Type;
    field = Field; take = take; put = Field::put; prefix = 2;
    read = envelope; check = check_length; write = write_head;
    unknown = |kind, body: &[u8]| Ok(Self::Unknown(Unknown { kind, body: body.to_vec() }));
    message = { [#[derive(Clone, Debug, PartialEq, Eq)]]
        /// The specified Total Length, Length and type bytes included.
        const LEN; pub fn wire_len;
    };
    header = {}; tail = { /// Bytes after the fields this revision defines, kept so
        /// the message writes back as read. Empty for a message of
        /// exactly the specified length.
        extra: Vec<u8> => (|b: &[u8]| Ok(b.to_vec()), |_: &Vec<u8>| Ok(()),
            Vec::len, |extra: &Vec<u8>, out: &mut Vec<u8>| out.extend_from_slice(extra));
    }; tail_ops = ();
    items = []; access = {};
    length = { /// The specified length for a known message type.
        length_of
    }; variants = { /// A type this module does not define.
        Unknown(Unknown) => (|u: &Unknown| u.kind, |u: &Unknown| 2 + u.body.len(), write_unknown);
    };
    /// Any PITCH 2.X message ("PITCH 2.X Messages").
    #[derive(Clone, Debug, PartialEq, Eq)]
    Message;

    /// 0xB1, Time Reference: the midnight reference for later Time
    /// messages, and the trade date. Effective 11/02/26 on BZX and EDGX
    /// Equities.
    TimeReference = 0xB1, 18 {
        /// Midnight Eastern Time, in seconds since the Unix epoch.
        midnight_reference: u32,
        /// Whole seconds since the start of the Eastern Time day.
        time: u32,
        /// Nanoseconds since `time`.
        time_offset: u32,
        /// The trade date as YYYYMMDD.
        trade_date: u32,
    }

    /// 0x20, Time: the unit's clock second; later Time Offsets count from
    /// it. The 10-byte form adds Epoch Time, kept in `extra` (see
    /// [`Time::epoch_time`]).
    Time = 0x20, 6 {
        /// Whole seconds since midnight Eastern Time.
        time: u32,
    }

    /// 0x97, Unit Clear: clear every order of the unit.
    UnitClear = 0x97, 6 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
    }

    /// 0xBC, Transaction Begin (options only).
    TransactionBegin = 0xBC, 6 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
    }

    /// 0xBD, Transaction End (options only).
    TransactionEnd = 0xBD, 6 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
    }

    /// 0x21, Add Order (long): a new visible order.
    AddOrderLong = 0x21, 34 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The day-specific order identifier.
        order_id: u64,
        /// The side.
        side: Side,
        /// Shares added to the book.
        quantity: u32,
        /// The symbol.
        symbol: Symbol6,
        /// The limit price.
        price: Price,
        /// Add Flags: bit 0 reserved and set, bit 3 AON (options).
        flags: u8,
    }

    /// 0x22, Add Order (short).
    AddOrderShort = 0x22, 26 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The day-specific order identifier.
        order_id: u64,
        /// The side.
        side: Side,
        /// Shares added to the book.
        quantity: u16,
        /// The symbol.
        symbol: Symbol6,
        /// The limit price.
        price: ShortPrice,
        /// Add Flags.
        flags: u8,
    }

    /// 0x2F, Add Order (expanded), equities layout. Options add Client ID
    /// and five reserved bytes, kept in `extra`.
    AddOrderExpanded = 0x2F, 41 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The day-specific order identifier.
        order_id: u64,
        /// The side.
        side: Side,
        /// Shares added to the book.
        quantity: u32,
        /// The symbol.
        symbol: Symbol,
        /// The limit price.
        price: Price,
        /// Add Flags.
        flags: u8,
        /// The attributed MPID, "RTAL", or spaces.
        participant_id: Alpha<4>,
        /// "N", "C", "R" (EDGX retail priority), or a space.
        customer_indicator: u8,
    }

    /// 0x23, Order Executed, equities layout: shares of a book order
    /// executed at its price. Options add a Trade Condition byte.
    OrderExecuted = 0x23, 26 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order executed.
        order_id: u64,
        /// Shares executed.
        executed_quantity: u32,
        /// The day-unique execution identifier.
        execution_id: u64,
    }

    /// 0x24, Order Executed at Price/Size, equities layout.
    OrderExecutedAtPrice = 0x24, 38 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order executed.
        order_id: u64,
        /// Shares executed.
        executed_quantity: u32,
        /// Shares left on the book; 0 removes the order.
        remaining_quantity: u32,
        /// The day-unique execution identifier.
        execution_id: u64,
        /// The execution price.
        price: Price,
    }

    /// 0x25, Reduce Size (long): shares canceled from a book order.
    ReduceSizeLong = 0x25, 18 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order reduced.
        order_id: u64,
        /// Shares canceled.
        canceled_quantity: u32,
    }

    /// 0x26, Reduce Size (short).
    ReduceSizeShort = 0x26, 16 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order reduced.
        order_id: u64,
        /// Shares canceled.
        canceled_quantity: u16,
    }

    /// 0x27, Modify Order (long): a book order's size and price after a
    /// modify.
    ModifyOrderLong = 0x27, 27 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order modified.
        order_id: u64,
        /// Shares after the modify.
        quantity: u32,
        /// The price after the modify.
        price: Price,
        /// Modify Flags: bit 0 display, bit 1 maintain priority.
        flags: u8,
    }

    /// 0x28, Modify Order (short).
    ModifyOrderShort = 0x28, 19 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order modified.
        order_id: u64,
        /// Shares after the modify.
        quantity: u16,
        /// The price after the modify.
        price: ShortPrice,
        /// Modify Flags.
        flags: u8,
    }

    /// 0x29, Delete Order: the order leaves the book. The same Order Id may
    /// be added again later.
    DeleteOrder = 0x29, 14 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order removed.
        order_id: u64,
    }

    /// 0x2A, Trade (long), equities layout: an execution of a hidden or
    /// routed order. It does not change the book.
    TradeLong = 0x2A, 41 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order executed, usually obfuscated.
        order_id: u64,
        /// Always "B".
        side: Side,
        /// Shares executed.
        quantity: u32,
        /// The symbol.
        symbol: Symbol6,
        /// The execution price.
        price: Price,
        /// The day-unique execution identifier.
        execution_id: u64,
    }

    /// 0x2B, Trade (short), equities layout.
    TradeShort = 0x2B, 33 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order executed, usually obfuscated.
        order_id: u64,
        /// Always "B".
        side: Side,
        /// Shares executed.
        quantity: u16,
        /// The symbol.
        symbol: Symbol6,
        /// The execution price.
        price: ShortPrice,
        /// The day-unique execution identifier.
        execution_id: u64,
    }

    /// 0x30, Trade (expanded), equities layout.
    TradeExpanded = 0x30, 43 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The order executed, usually obfuscated.
        order_id: u64,
        /// Always "B".
        side: Side,
        /// Shares executed.
        quantity: u32,
        /// The symbol.
        symbol: Symbol,
        /// The execution price.
        price: Price,
        /// The day-unique execution identifier.
        execution_id: u64,
    }

    /// 0x2C, Trade Break: an execution was broken.
    TradeBreak = 0x2C, 14 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The execution broken.
        execution_id: u64,
    }

    /// 0x2D, End of Session: the unit sends no more sequenced messages.
    EndOfSession = 0x2D, 6 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
    }

    /// 0x2E, Symbol Mapping (options only, unsequenced).
    SymbolMapping = 0x2E, 38 {
        /// The six-character feed symbol.
        feed_symbol: Symbol6,
        /// The OSI symbol.
        osi_symbol: Alpha<21>,
        /// "N" normal, "C" closing only.
        symbol_condition: u8,
        /// The underlying.
        underlying: Symbol,
    }

    /// 0x31, Trading Status, equities layout. The options layout has the
    /// same length: a six-byte symbol and two reserved bytes in `symbol`,
    /// and the GTH Trading Status in `reserved1`.
    TradingStatus = 0x31, 18 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol,
        /// See [`codes::trading_status`].
        trading_status: u8,
        /// "0" no Reg SHO price test, "1" restriction in effect.
        reg_sho_action: u8,
        /// Reserved.
        reserved1: u8,
        /// Reserved.
        reserved2: u8,
    }

    /// 0xD2, Width Update (options only).
    WidthUpdate = 0xD2, 19 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The underlying.
        underlying: Symbol,
        /// "Q", "R" or "V".
        width_type: u8,
        /// The multiplier with one implied decimal place.
        multiplier: u32,
    }

    /// 0x95, Auction Update (BYX and BZX Equities).
    AuctionUpdate = 0x95, 47 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol,
        /// See [`codes::auction_type`].
        auction_type: u8,
        /// The collared auction price.
        reference_price: Price,
        /// Buy shares at the reference price.
        buy_shares: u32,
        /// Sell shares at the reference price.
        sell_shares: u32,
        /// Where the auction and continuous books would match.
        indicative_price: Price,
        /// Where eligible auction orders alone would match.
        auction_only_price: Price,
    }

    /// 0xD1, Options Auction Update (options only).
    OptionsAuctionUpdate = 0xD1, 64 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol,
        /// "G", "O", "H" or "V".
        auction_type: u8,
        /// The collared price on the queuing book.
        reference_price: Price,
        /// Buy contracts at the reference price and above.
        buy_contracts: u32,
        /// Sell contracts at the reference price and below.
        sell_contracts: u32,
        /// The collared price on both books.
        indicative_price: Price,
        /// The uncollared price on the queuing book.
        auction_only_price: Price,
        /// "O", "Q", "B", "S" or "C".
        opening_condition: u8,
        /// The composite market bid.
        composite_bid_price: Price,
        /// The composite market offer.
        composite_offer_price: Price,
    }

    /// 0x96, Auction Summary: an auction's result.
    AuctionSummary = 0x96, 27 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol,
        /// See [`codes::auction_type`].
        auction_type: u8,
        /// The auction price.
        price: Price,
        /// Shares executed.
        shares: u32,
    }

    /// 0xAD, Auction Notification (options only).
    AuctionNotification = 0xAD, 47 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol6,
        /// The day-specific auction identifier.
        auction_id: u64,
        /// "B", "S", "T" or "A".
        auction_type: u8,
        /// The side.
        side: Side,
        /// The price.
        price: Price,
        /// Contracts in the auction.
        contracts: u32,
        /// "N" or "C".
        customer_indicator: u8,
        /// The executing broker, or spaces.
        participant_id: Alpha<4>,
        /// The auction's end, in nanoseconds since the unit's last Time.
        auction_end_offset: u32,
        /// The client identifier, or spaces.
        client_id: Alpha<4>,
    }

    /// 0xAE, Auction Cancel (options only).
    AuctionCancel = 0xAE, 14 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The auction canceled.
        auction_id: u64,
    }

    /// 0xAF, Auction Trade (options only).
    AuctionTrade = 0xAF, 34 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The auction.
        auction_id: u64,
        /// The execution.
        execution_id: u64,
        /// The trade price.
        price: Price,
        /// Contracts traded.
        contracts: u32,
    }

    /// 0x98, Retail Price Improvement (BYX and EDGX).
    RetailPriceImprovement = 0x98, 15 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The symbol.
        symbol: Symbol,
        /// "B", "S", "A" (both) or "N" (none).
        retail_price_improvement: u8,
    }

    /// 0x9D, SOQ Strike Range Update (C1 only).
    SoqStrikeRangeUpdate = 0x9D, 42 {
        /// Nanoseconds since the unit's last Time.
        time_offset: u32,
        /// The SOQ's dissemination symbol.
        soq_identifier: Alpha<20>,
        /// The lower strike price.
        lower_strike_price: Price,
        /// The upper strike price.
        upper_strike_price: Price,
    }

    /// 0x9E, Constituent Symbol Mapping (C1 only, unsequenced).
    ConstituentSymbolMapping = 0x9E, 58 {
        /// The six-character feed symbol.
        feed_symbol: Symbol6,
        /// The OSI symbol.
        osi_symbol: Alpha<21>,
        /// "N" normal, "C" closing only.
        symbol_condition: u8,
        /// The underlying.
        underlying: Symbol,
        /// The SOQ's dissemination symbol.
        soq_identifier: Alpha<20>,
    }
}

fictionet::stdlib::codec::layout! {
    error = Error; type_error = Error::Type;
    field = Field; take = take; put = Field::put; prefix = 2;
    read = envelope; check = check_length; write = write_head;
    unknown = |kind, body: &[u8]| Ok(Self::Unknown(Unknown { kind, body: body.to_vec() }));
    message = { [#[derive(Clone, Debug, PartialEq, Eq)]]
        /// The specified Total Length, Length and type bytes included.
        const LEN; pub fn wire_len;
    };
    header = {}; tail = { /// Bytes after the fields this revision defines, kept so
        /// the message writes back as read. Empty for a message of
        /// exactly the specified length.
        extra: Vec<u8> => (|b: &[u8]| Ok(b.to_vec()), |_: &Vec<u8>| Ok(()),
            Vec::len, |extra: &Vec<u8>, out: &mut Vec<u8>| out.extend_from_slice(extra));
    }; tail_ops = ();
    items = []; access = {};
    length = { /// The specified length for a known message type.
        length_of
    }; variants = { /// A type this module does not define.
        Unknown(Unknown) => (|u: &Unknown| u.kind, |u: &Unknown| 2 + u.body.len(), write_unknown);
    };
    /// Any Gap Request Proxy or Spin Server message ("Gap Request Proxy
    /// Messages", "Spin Messages"). Both servers share Login and Login
    /// Response.
    #[derive(Clone, Debug, PartialEq, Eq)]
    Control;

    /// 0x01, Login: the first message to a GRP or Spin Server.
    Login = 0x01, 22 {
        /// The SessionSubId supplied by Cboe.
        session_sub_id: Alpha<4>,
        /// The username supplied by Cboe.
        username: Alpha<4>,
        /// Space filled.
        filler: Alpha<2>,
        /// The password supplied by Cboe.
        password: Alpha<10>,
    }

    /// 0x02, Login Response.
    LoginResponse = 0x02, 3 {
        /// See [`codes::login_status`].
        status: u8,
    }

    /// 0x03, Gap Request: retransmit `count` messages from `sequence`.
    GapRequest = 0x03, 9 {
        /// The unit.
        unit: u8,
        /// The first sequence requested.
        sequence: u32,
        /// Messages requested.
        count: u16,
    }

    /// 0x04, Gap Response.
    GapResponse = 0x04, 10 {
        /// The unit requested.
        unit: u8,
        /// The first sequence requested.
        sequence: u32,
        /// Messages requested.
        count: u16,
        /// See [`codes::gap_status`].
        status: u8,
    }

    /// 0x80, Spin Image Available: a spin is current through `sequence`.
    SpinImageAvailable = 0x80, 6 {
        /// The last sequence the spin includes.
        sequence: u32,
    }

    /// 0x81, Spin Request.
    SpinRequest = 0x81, 6 {
        /// A sequence from a Spin Image Available message.
        sequence: u32,
    }

    /// 0x82, Spin Response.
    SpinResponse = 0x82, 11 {
        /// The sequence requested.
        sequence: u32,
        /// Add Order messages the spin will hold.
        order_count: u32,
        /// See [`codes::spin_status`].
        status: u8,
    }

    /// 0x83, Spin Finished.
    SpinFinished = 0x83, 6 {
        /// The sequence requested.
        sequence: u32,
    }

    /// 0x84, Instrument Definition Request.
    InstrumentDefinitionRequest = 0x84, 6 {
        /// Must be 0.
        sequence: u32,
    }

    /// 0x85, Instrument Definition Response.
    InstrumentDefinitionResponse = 0x85, 11 {
        /// Always 0.
        sequence: u32,
        /// Instruments the spin will hold.
        instrument_count: u32,
        /// See [`codes::spin_status`].
        status: u8,
    }

    /// 0x86, Instrument Definition Finished.
    InstrumentDefinitionFinished = 0x86, 2 {
    }
}

impl Time {
    /// The Epoch Time field of the 10-byte form: seconds since the Unix
    /// epoch, sent on C1 Options and, from 11/02/26, BZX and EDGX Equities.
    pub fn epoch_time(&self) -> Option<u32> {
        self.extra
            .get(..4)
            .and_then(|b| b.try_into().ok())
            .map(u32::from_le_bytes)
    }
}

/// The values the specification lists for one-byte code fields.
pub mod codes {
    /// Trading Status values (equities and options).
    pub mod trading_status {
        /// Accepting orders for queuing (equities).
        pub const ACCEPTING: u8 = b'A';
        /// Halted.
        pub const HALTED: u8 = b'H';
        /// Curb trading (C1 only).
        pub const CURB: u8 = b'L';
        /// Quote-only.
        pub const QUOTE_ONLY: u8 = b'Q';
        /// Opening rotation (options).
        pub const OPENING_ROTATION: u8 = b'R';
        /// Exchange-specific suspension (equities).
        pub const SUSPENDED: u8 = b'S';
        /// Trading.
        pub const TRADING: u8 = b'T';
    }
    /// Auction types (Auction Update, Auction Summary).
    pub mod auction_type {
        /// Opening auction.
        pub const OPENING: u8 = b'O';
        /// Closing auction.
        pub const CLOSING: u8 = b'C';
        /// Halt auction.
        pub const HALT: u8 = b'H';
        /// IPO auction.
        pub const IPO: u8 = b'I';
        /// Cboe Market Close.
        pub const MARKET_CLOSE: u8 = b'M';
        /// Periodic auction (BYX).
        pub const PERIODIC: u8 = b'P';
    }
    /// Login Response status values.
    pub mod login_status {
        /// Login accepted.
        pub const ACCEPTED: u8 = b'A';
        /// Not authorized.
        pub const NOT_AUTHORIZED: u8 = b'N';
        /// Session in use.
        pub const SESSION_IN_USE: u8 = b'B';
        /// Invalid session.
        pub const INVALID_SESSION: u8 = b'S';
    }
    /// Gap Response status values; anything but `ACCEPTED` is a reject.
    pub mod gap_status {
        /// Accepted.
        pub const ACCEPTED: u8 = b'A';
        /// Out of range.
        pub const OUT_OF_RANGE: u8 = b'O';
        /// Daily allocation exhausted.
        pub const DAILY_LIMIT: u8 = b'D';
        /// Minute allocation exhausted.
        pub const MINUTE_LIMIT: u8 = b'M';
        /// Second allocation exhausted.
        pub const SECOND_LIMIT: u8 = b'S';
        /// Count limit exceeded.
        pub const COUNT_LIMIT: u8 = b'C';
        /// Invalid unit.
        pub const INVALID_UNIT: u8 = b'I';
        /// Unit unavailable.
        pub const UNIT_UNAVAILABLE: u8 = b'U';
    }
    /// Spin Response and Instrument Definition Response status values.
    pub mod spin_status {
        /// Accepted.
        pub const ACCEPTED: u8 = b'A';
        /// Out of range.
        pub const OUT_OF_RANGE: u8 = b'O';
        /// A spin is already running.
        pub const IN_PROGRESS: u8 = b'S';
    }
}

/// One Sequenced Unit Header and the messages after it: a multicast
/// datagram, or one block on a GRP or Spin Server connection
/// ("Sequenced Unit Header Message Fields").
///
/// Each message is kept as its bytes, Length byte included, because the
/// same header carries PITCH, GRP and Spin messages; read each with
/// [`Message::parse`] or [`Control::parse`]. A unit with no messages is a
/// heartbeat ("Heartbeat Messages"). Sequence 0 marks unsequenced data.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Unit {
    /// Hdr Unit: the unit the messages belong to.
    pub unit: u8,
    /// Hdr Sequence: the first message's sequence number, 0 if unsequenced.
    pub sequence: u32,
    /// The messages, each with its Length byte.
    pub messages: Vec<Vec<u8>>,
}
impl Unit {
    /// A unit holding `messages`, written.
    pub fn of(unit: u8, sequence: u32, messages: &[Message]) -> Result<Self, Error> {
        let messages = messages
            .iter()
            .map(Wire::to_bytes)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            unit,
            sequence,
            messages,
        })
    }
    /// A unit holding one GRP or Spin message, unsequenced.
    pub fn control(message: &Control) -> Result<Self, Error> {
        Ok(Self {
            unit: 0,
            sequence: 0,
            messages: vec![message.to_bytes()?],
        })
    }
    /// A heartbeat: no messages.
    pub fn heartbeat(unit: u8, sequence: u32) -> Self {
        Self {
            unit,
            sequence,
            messages: Vec::new(),
        }
    }
    /// Whether this unit is a heartbeat.
    pub fn is_heartbeat(&self) -> bool {
        self.messages.is_empty()
    }
    /// The sequence number of the first message of the next unit: Hdr
    /// Sequence plus Hdr Count, across the rollover. `None` if unsequenced.
    pub fn next_sequence(&self) -> Option<u32> {
        if self.sequence == 0 {
            return None;
        }
        Some(sequence_after(self.sequence, self.messages.len() as u32))
    }
    /// Bytes on the wire.
    pub fn wire_len(&self) -> usize {
        HEADER_LENGTH + self.messages.iter().map(Vec::len).sum::<usize>()
    }
}
impl Wire for Unit {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one whole unit: Hdr Length must equal the bytes, and Hdr
    /// Count messages, each framed by its Length byte, must fill the rest.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        let mut rest = b;
        let length: u16 = take(&mut rest)?;
        let count: u8 = take(&mut rest)?;
        let unit = take(&mut rest)?;
        let sequence = take(&mut rest)?;
        if usize::from(length) != b.len() {
            return Err(Error::Length);
        }
        let mut messages = Vec::with_capacity(usize::from(count));
        while let Some(&len) = rest.first() {
            if messages.len() == usize::from(count) {
                return Err(Error::Count);
            }
            let len = usize::from(len);
            if len < 2 {
                return Err(Error::Length);
            }
            let (message, after) = rest.split_at_checked(len).ok_or(Error::Length)?;
            messages.push(message.to_vec());
            rest = after;
        }
        if messages.len() != usize::from(count) {
            return Err(Error::Count);
        }
        Ok(Self {
            unit,
            sequence,
            messages,
        })
    }
    /// Writes the unit. Refuses more than [`MAX_MESSAGES`] messages, one
    /// whose Length byte disagrees with its bytes, and a unit over
    /// [`MAX_UNIT_LENGTH`].
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let count = u8::try_from(self.messages.len()).map_err(|_| Error::Count)?;
        for m in &self.messages {
            framed(m)?;
        }
        let length = u16::try_from(self.wire_len()).map_err(|_| Error::TooLong)?;
        out.reserve(self.wire_len());
        length.put(out);
        count.put(out);
        self.unit.put(out);
        self.sequence.put(out);
        for m in &self.messages {
            out.extend_from_slice(m);
        }
        Ok(())
    }
}

/// The sequence number `n` messages after `sequence`, rolling over from
/// [`MAX_SEQUENCE`] to 1. Sequence 0 means unsequenced and stays 0.
pub fn sequence_after(sequence: u32, n: u32) -> u32 {
    if sequence == 0 {
        return 0;
    }
    let span = u64::from(MAX_SEQUENCE);
    let next = (u64::from(sequence) - 1 + u64::from(n)) % span + 1;
    // `next` is in 1..=MAX_SEQUENCE.
    u32::try_from(next).unwrap_or(MAX_SEQUENCE)
}
/// How many steps forward `to` is from `from` across the rollover, both
/// nonzero: 0 when equal, `MAX_SEQUENCE - 1` when `to` is one behind.
pub fn sequence_distance(from: u32, to: u32) -> u32 {
    let span = u64::from(MAX_SEQUENCE);
    let d = (u64::from(to) + span - u64::from(from)) % span;
    u32::try_from(d).unwrap_or(0)
}

fictionet::prefixed! {
    /// Reads units from a GRP or Spin Server TCP connection, where blocks may
    /// cross segments ("Message Format"). Each item is one unit, parsed: `Err`
    /// for a block that frames by its Hdr Length but does not parse. A Hdr
    /// Length below the header ends the stream with [`FrameError::Length`];
    /// one over the limit ends it with [`FrameError::TooLong`]. Both are
    /// read from the header alone.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::protocols::cboe_pitch::{Control, LoginResponse, Unit};
    /// use fictionet::stdlib::codec::{finish, pump, Stream, Wire};
    ///
    /// let response = Control::from(LoginResponse { status: b'A', extra: Vec::new() });
    /// let bytes = Unit::control(&response)?.to_bytes()?;
    /// let mut stream = Stream::new(Frames::<Unit>::default());
    /// let mut units = Vec::new();
    /// pump(&mut stream, &bytes[..5], |u| units.push(u))?;
    /// pump(&mut stream, &bytes[5..], |u| units.push(u))?;
    /// finish(&mut stream, |u| units.push(u))?;
    /// let unit = units.remove(0)?;
    /// assert_eq!(Control::parse(&unit.messages[0])?, response);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Unit => (Result<Unit, Error>, FrameError, usize);
    name = "PITCH";
    default { MAX_UNIT_LENGTH }
    normalize(limit) { limit.clamp(HEADER_LENGTH, MAX_UNIT_LENGTH) }
    capacity(limit) { *limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some(prefix) = input.get(..2) else {
            return Ok(None);
        };
        let length = usize::from(u16::from_le_bytes([prefix[0], prefix[1]]));
        if length < HEADER_LENGTH {
            return Err(FrameError::Length);
        }
        if length > limit {
            return Err(FrameError::TooLong);
        }
        let Some(unit) = input.get(..length) else {
            return Ok(None);
        };
        Ok(Some((Unit::parse(unit), length)))
    }
}

/// Missing messages on one unit, ready to request from the GRP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gap {
    /// The unit.
    pub unit: u8,
    /// The first missing sequence number.
    pub sequence: u32,
    /// How many are missing.
    pub count: u32,
}
impl Gap {
    /// Gap Request messages covering the gap, each for at most
    /// [`MAX_GAP_COUNT`] messages, across the rollover.
    pub fn requests(&self) -> Vec<GapRequest> {
        let mut out = Vec::new();
        let mut sequence = self.sequence;
        let mut left = self.count;
        while left > 0 {
            let n = left.min(MAX_GAP_COUNT);
            out.push(GapRequest {
                unit: self.unit,
                sequence,
                // `n` is at most u16::MAX.
                count: u16::try_from(n).unwrap_or(u16::MAX),
                extra: Vec::new(),
            });
            sequence = sequence_after(sequence, n);
            left -= n;
        }
        out
    }
}

/// What [`GapDetector::receive`] found in one unit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Seen {
    /// Whether the unit is sequenced.
    pub sequenced: bool,
    /// Messages at the front already seen, to skip.
    pub skip: usize,
    /// Messages after those to process.
    pub count: usize,
    /// Messages missing before this unit, if any.
    pub gap: Option<Gap>,
}

/// Follows each unit's sequence numbers, without I/O.
///
/// Pass every unit received, from any of a unit's feeds, to
/// [`receive`](Self::receive) and process the messages it says are new.
/// The first sequenced unit seen for a unit number sets where that unit
/// starts. A unit ahead of the next expected number reports the [`Gap`]
/// before it (heartbeats included, since their Hdr Sequence is the next
/// sequence to be sent, "Heartbeat Messages"); its messages are still new,
/// so a caller that fills gaps from the GRP or a spin buffers them. A unit
/// behind it is a duplicate, in whole or in part, as when arbitrating the
/// A and B feeds. Ahead and behind are judged across the rollover: up to
/// 2^31 sequence numbers forward is ahead.
///
/// After an End of Session, or the daily restart that resets sequences,
/// call [`reset`](Self::reset). State is a fixed size.
#[derive(Clone, Debug)]
pub struct GapDetector {
    expected: [u32; 256],
}
impl Default for GapDetector {
    fn default() -> Self {
        Self::new()
    }
}
impl GapDetector {
    /// A detector that knows no unit.
    pub fn new() -> Self {
        Self { expected: [0; 256] }
    }
    /// The next sequence number expected on `unit`, once known.
    pub fn expected(&self, unit: u8) -> Option<u32> {
        Some(self.expected[usize::from(unit)]).filter(|s| *s != 0)
    }
    /// Forgets `unit`, so its next sequenced unit sets where it starts.
    pub fn reset(&mut self, unit: u8) {
        self.expected[usize::from(unit)] = 0;
    }
    /// Sets the next sequence number expected on `unit`, as after a spin
    /// current through `sequence - 1`. 0 forgets the unit.
    pub fn set_expected(&mut self, unit: u8, sequence: u32) {
        self.expected[usize::from(unit)] = sequence;
    }
    /// Classifies one unit and moves the unit's expected number past it.
    pub fn receive(&mut self, unit: &Unit) -> Seen {
        let count = unit.messages.len();
        if unit.sequence == 0 {
            return Seen {
                sequenced: false,
                skip: 0,
                count,
                gap: None,
            };
        }
        let slot = &mut self.expected[usize::from(unit.unit)];
        // Up to 255 messages: fits u32.
        let n = count as u32;
        let next = sequence_after(unit.sequence, n);
        if *slot == 0 {
            *slot = next;
            return Seen {
                sequenced: true,
                skip: 0,
                count,
                gap: None,
            };
        }
        let ahead = sequence_distance(*slot, unit.sequence);
        if ahead < 1 << 31 {
            let gap = (ahead > 0).then_some(Gap {
                unit: unit.unit,
                sequence: *slot,
                count: ahead,
            });
            *slot = next;
            return Seen {
                sequenced: true,
                skip: 0,
                count,
                gap,
            };
        }
        // Behind: `seen` of this unit's messages came before the expected.
        let seen = sequence_distance(unit.sequence, *slot);
        if seen >= n {
            return Seen {
                sequenced: true,
                skip: count,
                count: 0,
                gap: None,
            };
        }
        *slot = next;
        let skip = seen as usize;
        Seen {
            sequenced: true,
            skip,
            count: count - skip,
            gap: None,
        }
    }
}

/// The limits of a [`Book`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BookConfig {
    /// The most live orders, 1 to [`MAX_ORDERS`].
    pub max_orders: usize,
    /// The most price levels over every symbol and side, 1 to
    /// [`MAX_LEVELS`].
    pub max_levels: usize,
    /// The most symbols with orders, 1 to [`MAX_SYMBOLS`].
    pub max_symbols: usize,
}
impl Default for BookConfig {
    fn default() -> Self {
        Self {
            max_orders: DEFAULT_MAX_ORDERS,
            max_levels: DEFAULT_MAX_LEVELS,
            max_symbols: DEFAULT_MAX_SYMBOLS,
        }
    }
}

/// A live order on a [`Book`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The unit that added it.
    pub unit: u8,
    /// The symbol, widened to eight bytes.
    pub symbol: Symbol,
    /// The side.
    pub side: Side,
    /// The limit price, with four places.
    pub price: Price,
    /// Shares left.
    pub quantity: u32,
}

/// One price level of one side of a symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// The price.
    pub price: Price,
    /// Shares at this price.
    pub quantity: u64,
    /// Orders at this price.
    pub orders: usize,
}

/// What [`Book::apply`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applied {
    /// The message does not change the book: trades, statuses, auctions.
    Ignored,
    /// The message changed this side of this symbol.
    Changed {
        /// The symbol.
        symbol: Symbol,
        /// The side changed.
        side: Side,
    },
    /// A Unit Clear removed every order of the unit.
    Cleared {
        /// The unit cleared.
        unit: u8,
        /// Orders removed.
        orders: usize,
    },
}

#[derive(Clone, Debug, Default)]
struct SymbolBook {
    bids: Levels<Price>,
    asks: Levels<Price>,
}
impl SymbolBook {
    fn side(&self, side: Side) -> &Levels<Price> {
        match side {
            Side::Buy => &self.bids,
            Side::Sell => &self.asks,
        }
    }
    fn side_mut(&mut self, side: Side) -> &mut Levels<Price> {
        match side {
            Side::Buy => &mut self.bids,
            Side::Sell => &mut self.asks,
        }
    }
}

/// A full-depth order book built from PITCH order messages, without I/O.
///
/// [`apply`](Self::apply) each new message with the unit it arrived on,
/// in sequence order. Add Order (long, short, expanded) puts an order on
/// the book; Order Executed and Reduce Size take shares off it, removing
/// it at zero; Order Executed at Price/Size leaves its Remaining Quantity;
/// Modify Order sets its shares and price, removing it at zero; Delete
/// Order removes it; Unit Clear removes every order of the unit ("Order
/// Modification Messages", "Unit Clear Message Fields"). Other messages
/// leave the book as it is. Short prices are widened to four places and
/// six-byte symbols to eight.
///
/// Orders, price levels and symbols are each bounded by [`BookConfig`]. A
/// message that would pass a limit, or that does not fit the book, is
/// refused and the book is unchanged.
#[derive(Clone, Debug)]
pub struct Book {
    config: BookConfig,
    orders: HashMap<u64, Order>,
    /// Order Ids per unit, so Unit Clear costs the orders it removes.
    by_unit: HashMap<u8, HashSet<u64>>,
    symbols: HashMap<Symbol, SymbolBook>,
    levels: usize,
}
impl Book {
    /// An empty book. Refuses limits outside their named ranges.
    pub fn new(config: BookConfig) -> Result<Self, Error> {
        if !(1..=MAX_ORDERS).contains(&config.max_orders)
            || !(1..=MAX_LEVELS).contains(&config.max_levels)
            || !(1..=MAX_SYMBOLS).contains(&config.max_symbols)
        {
            return Err(Error::Config);
        }
        Ok(Self {
            config,
            orders: HashMap::new(),
            by_unit: HashMap::new(),
            symbols: HashMap::new(),
            levels: 0,
        })
    }
    /// Live orders.
    pub fn order_count(&self) -> usize {
        self.orders.len()
    }
    /// Price levels over every symbol and side.
    pub fn level_count(&self) -> usize {
        self.levels
    }
    /// Symbols with orders.
    pub fn symbol_count(&self) -> usize {
        self.symbols.len()
    }
    /// A live order by Order Id.
    pub fn order(&self, order_id: u64) -> Option<&Order> {
        self.orders.get(&order_id)
    }
    /// The highest bid of `symbol`.
    pub fn best_bid(&self, symbol: Symbol) -> Option<Level> {
        let (price, a) = self.symbols.get(&symbol)?.bids.iter().next_back()?;
        Some(level(*price, a))
    }
    /// The lowest ask of `symbol`.
    pub fn best_ask(&self, symbol: Symbol) -> Option<Level> {
        let (price, a) = self.symbols.get(&symbol)?.asks.iter().next()?;
        Some(level(*price, a))
    }
    /// Up to `n` levels of one side of `symbol`, best first.
    pub fn depth(&self, symbol: Symbol, side: Side, n: usize) -> Vec<Level> {
        let Some(book) = self.symbols.get(&symbol) else {
            return Vec::new();
        };
        let levels = book.side(side).iter().map(|(p, a)| level(*p, a));
        match side {
            Side::Buy => levels.rev().take(n).collect(),
            Side::Sell => levels.take(n).collect(),
        }
    }

    /// Applies one message that arrived on `unit`. See [`Book`] for which
    /// messages change it.
    pub fn apply(&mut self, unit: u8, message: &Message) -> Result<Applied, Error> {
        let widen = |s: &Symbol6| -> Symbol {
            let mut b = [b' '; 8];
            b[..6].copy_from_slice(s.as_bytes());
            Alpha::from(b)
        };
        match message {
            Message::AddOrderLong(m) => self.add(
                m.order_id,
                Order {
                    unit,
                    symbol: widen(&m.symbol),
                    side: m.side,
                    price: m.price,
                    quantity: m.quantity,
                },
            ),
            Message::AddOrderShort(m) => self.add(
                m.order_id,
                Order {
                    unit,
                    symbol: widen(&m.symbol),
                    side: m.side,
                    price: m.price.to_price(),
                    quantity: u32::from(m.quantity),
                },
            ),
            Message::AddOrderExpanded(m) => self.add(
                m.order_id,
                Order {
                    unit,
                    symbol: m.symbol,
                    side: m.side,
                    price: m.price,
                    quantity: m.quantity,
                },
            ),
            Message::OrderExecuted(m) => self.reduce(unit, m.order_id, m.executed_quantity),
            Message::OrderExecutedAtPrice(m) => {
                let old = self.live(unit, m.order_id)?;
                self.modify(m.order_id, old, old.price, m.remaining_quantity)
            }
            Message::ReduceSizeLong(m) => self.reduce(unit, m.order_id, m.canceled_quantity),
            Message::ReduceSizeShort(m) => {
                self.reduce(unit, m.order_id, u32::from(m.canceled_quantity))
            }
            Message::ModifyOrderLong(m) => {
                let old = self.live(unit, m.order_id)?;
                self.modify(m.order_id, old, m.price, m.quantity)
            }
            Message::ModifyOrderShort(m) => {
                let old = self.live(unit, m.order_id)?;
                self.modify(m.order_id, old, m.price.to_price(), u32::from(m.quantity))
            }
            Message::DeleteOrder(m) => {
                let old = self.live(unit, m.order_id)?;
                self.modify(m.order_id, old, old.price, 0)
            }
            Message::UnitClear(_) => {
                let ids = self.by_unit.remove(&unit).unwrap_or_default();
                for id in &ids {
                    if let Some(order) = self.orders.get(id).copied() {
                        self.remove(*id, order);
                    }
                }
                Ok(Applied::Cleared {
                    unit,
                    orders: ids.len(),
                })
            }
            _ => Ok(Applied::Ignored),
        }
    }

    fn live(&self, unit: u8, order_id: u64) -> Result<Order, Error> {
        let order = *self
            .orders
            .get(&order_id)
            .ok_or(Error::UnknownOrder(order_id))?;
        if order.unit != unit {
            return Err(Error::Unit(order_id));
        }
        Ok(order)
    }
    fn aggregate(&self, symbol: Symbol, side: Side, price: Price) -> Option<&Aggregate> {
        self.symbols.get(&symbol)?.side(side).get(&price)
    }
    /// Checks that `new` can be placed once `old`, an order the change
    /// takes off the book first, is gone.
    fn check_place(&self, new: Order, old: Option<Order>) -> Result<(), Error> {
        let mut orders = self.orders.len();
        let mut levels = self.levels;
        let mut symbol_empties = false;
        let mut joins = self.aggregate(new.symbol, new.side, new.price).is_some();
        if let Some(old) = old {
            orders -= 1;
            if self
                .aggregate(old.symbol, old.side, old.price)
                .is_some_and(|a| a.orders == 1)
            {
                levels -= 1;
                if (old.side, old.price) == (new.side, new.price) {
                    joins = false;
                }
                symbol_empties = self
                    .symbols
                    .get(&old.symbol)
                    .is_some_and(|b| b.bids.len() + b.asks.len() == 1);
            }
        }
        if orders >= self.config.max_orders {
            return Err(Error::TooManyOrders);
        }
        if !joins && levels >= self.config.max_levels {
            return Err(Error::TooManyLevels);
        }
        let known = self.symbols.contains_key(&new.symbol)
            && !(symbol_empties && old.is_some_and(|o| o.symbol == new.symbol));
        let symbols = self.symbols.len() - usize::from(symbol_empties);
        if !known && symbols >= self.config.max_symbols {
            return Err(Error::TooManySymbols);
        }
        Ok(())
    }
    fn insert(&mut self, order_id: u64, order: Order) {
        let book = self.symbols.entry(order.symbol).or_default();
        if book
            .side_mut(order.side)
            .add(order.price, u64::from(order.quantity))
        {
            self.levels += 1;
        }
        self.by_unit.entry(order.unit).or_default().insert(order_id);
        self.orders.insert(order_id, order);
    }
    fn remove(&mut self, order_id: u64, order: Order) {
        if let Some(book) = self.symbols.get_mut(&order.symbol) {
            if book
                .side_mut(order.side)
                .reduce(&order.price, u64::from(order.quantity), true)
            {
                self.levels = self.levels.saturating_sub(1);
            }
            if book.bids.is_empty() && book.asks.is_empty() {
                self.symbols.remove(&order.symbol);
            }
        }
        if let Some(ids) = self.by_unit.get_mut(&order.unit) {
            ids.remove(&order_id);
            if ids.is_empty() {
                self.by_unit.remove(&order.unit);
            }
        }
        self.orders.remove(&order_id);
    }
    fn add(&mut self, order_id: u64, order: Order) -> Result<Applied, Error> {
        if order.quantity == 0 {
            return Err(Error::Shares(order_id));
        }
        if self.orders.contains_key(&order_id) {
            return Err(Error::DuplicateOrder(order_id));
        }
        self.check_place(order, None)?;
        self.insert(order_id, order);
        Ok(Applied::Changed {
            symbol: order.symbol,
            side: order.side,
        })
    }
    fn reduce(&mut self, unit: u8, order_id: u64, shares: u32) -> Result<Applied, Error> {
        let old = self.live(unit, order_id)?;
        let left = old
            .quantity
            .checked_sub(shares)
            .ok_or(Error::Shares(order_id))?;
        self.modify(order_id, old, old.price, left)
    }
    /// Sets a live order's price and shares; zero shares removes it.
    fn modify(
        &mut self,
        order_id: u64,
        old: Order,
        price: Price,
        quantity: u32,
    ) -> Result<Applied, Error> {
        let changed = Applied::Changed {
            symbol: old.symbol,
            side: old.side,
        };
        if quantity == 0 {
            self.remove(order_id, old);
            return Ok(changed);
        }
        let new = Order {
            price,
            quantity,
            ..old
        };
        if price == old.price {
            // Same level: only its share total changes.
            if let Some(book) = self.symbols.get_mut(&old.symbol) {
                book.side_mut(old.side).replace_quantity(
                    &price,
                    u64::from(old.quantity),
                    u64::from(quantity),
                );
            }
            self.orders.insert(order_id, new);
            return Ok(changed);
        }
        self.check_place(new, Some(old))?;
        self.remove(order_id, old);
        self.insert(order_id, new);
        Ok(changed)
    }
}
fn level(price: Price, a: &Aggregate) -> Level {
    Level {
        price,
        quantity: a.quantity,
        orders: a.orders,
    }
}


//! Nasdaq TotalView-ITCH 5.0: every message type as a fixed-layout
//! [`Wire`] value, a framer for length-prefixed message streams, and a
//! bounded order book that applies the order messages, with no I/O.
//! Message tables use [`codec::layout!`](fictionet::stdlib::codec::layout!).
//!
//! `Book` is feed state, not a client or server session. The module supplies no
//! feed recovery, server layer, or live transport. Callers supply MoldUDP64 or
//! SoupBinTCP payloads, or use the length-prefixed stream decoder.
//!
//! ITCH is Nasdaq's outbound market data feed: a sequence of binary
//! messages that describe the day (system events, the stock directory,
//! trading actions) and every displayed order's life (add, execute,
//! cancel, delete, replace), plus trades, crosses and imbalances. This
//! module follows the
//! [Nasdaq TotalView-ITCH 5.0 specification](https://www.nasdaqtrader.com/content/technicalsupport/specifications/dataproducts/NQTVITCHspecification.pdf),
//! revision of April 28, 2023, which added the Direct Listing with Capital
//! Raise message. Section numbers below are that document's.
//!
//! Every message starts with a type byte, a two-byte stock locate, a
//! two-byte tracking number and a six-byte timestamp in nanoseconds since
//! midnight ([`Header`]). Integers are unsigned and big-endian; alpha
//! fields are ASCII padded on the right with spaces ([`Alpha`]); prices
//! are integers with four implied decimal places ([`Price4`]), except the
//! circuit breaker levels, which have eight ([`Price8`]) ("Data Types").
//! One-byte code fields are kept as the byte (`u8`), so a code Nasdaq adds
//! later still parses; [`codes`] names the values the specification lists.
//!
//! Messages travel one per MoldUDP64 message block, one per SoupBinTCP
//! sequenced data packet, or in a binary file where each message has a
//! two-byte length in front ([`codec::Frames<Message>`](fictionet::stdlib::codec::Frames)). Parse each block or payload
//! with [`Message::parse`]. [`Book`] applies the order messages to
//! per-stock bid and ask price levels, within named limits.
//! Stream items keep [`Error`] for refused messages. A length prefix over
//! the configured limit ends the stream with [`FrameError::TooLong`].
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::codec::field::Alpha;
//! use fictionet::stdlib::protocols::itch::{AddOrder, Book, BookConfig, Header, Message, OrderDelete, Price4, Side, Timestamp};
//! use fictionet::stdlib::protocols::moldudp64::{Body, Downstream, Session};
//!
//! let header = Header { locate: 7, tracking: 0, timestamp: Timestamp::new(34_200_000_000_000)? };
//! let add = AddOrder {
//!     header,
//!     order_ref: 1,
//!     side: Side::Buy,
//!     shares: 300,
//!     stock: Alpha::right_padded("ZXZZT")?,
//!     price: "10.25".parse()?,
//! };
//! let delete = OrderDelete { header, order_ref: 1 };
//!
//! // Two messages in one MoldUDP64 packet, as a listener receives them.
//! let packet = Downstream {
//!     session: Session::left_padded("20261006").unwrap(),
//!     sequence: 1,
//!     body: Body::Messages(vec![add.to_bytes()?, delete.to_bytes()?]),
//! };
//! let mut book = Book::new(BookConfig::default())?;
//! let mut messages = packet.messages().iter().map(|block| Message::parse(block));
//! book.apply(&messages.next().unwrap()?)?;
//! let best = book.best_bid(7).unwrap();
//! assert_eq!((best.price, best.shares), (Price4(102_500), 300));
//! book.apply(&messages.next().unwrap()?)?;
//! assert_eq!(book.best_bid(7), None);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::codec::field::{self, Alpha};
use fictionet::stdlib::protocols::book_levels::{Aggregate, Levels};
use std::collections::HashMap;
use std::fmt;
use std::str::FromStr;

/// Bytes in the common header after the type byte: stock locate, tracking
/// number and timestamp.
pub const HEADER_LENGTH: usize = 10;
/// The longest ITCH 5.0 message: the NOII message (1.6).
pub const MAX_MESSAGE_LENGTH: usize = 50;
/// Bytes in the length prefix of a framed message.
pub const LENGTH_PREFIX: usize = 2;
/// The largest frame [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) can describe.
pub const MAX_FRAME: usize = u16::MAX as usize;
/// The largest timestamp the six-byte field holds.
pub const MAX_TIMESTAMP: u64 = (1 << 48) - 1;

/// The default most live orders a [`Book`] holds.
pub const DEFAULT_MAX_ORDERS: usize = 1 << 20;
/// The most live orders a [`Book`] may be configured to hold.
pub const MAX_ORDERS: usize = 1 << 26;
/// The default most price levels, over every stock and side, of a [`Book`].
pub const DEFAULT_MAX_LEVELS: usize = 1 << 18;
/// The most price levels a [`Book`] may be configured to hold.
pub const MAX_LEVELS: usize = 1 << 24;
/// The default most stocks a [`Book`] tracks.
pub const DEFAULT_MAX_STOCKS: usize = 16_384;
/// The most stocks a [`Book`] can track: one per locate code.
pub const MAX_STOCKS: usize = 1 << 16;

/// Why bytes or a value were refused, or why a [`Book`] refused a
/// message. A refused message leaves the book unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The bytes are not the length the message type fixes, or are empty.
    Length,
    /// An unknown message type byte, or bytes of another type than the
    /// one asked for.
    Type(u8),
    /// An alpha field has a byte outside printable ASCII.
    Field,
    /// A buy/sell indicator other than "B" or "S".
    Side(u8),
    /// A timestamp over [`MAX_TIMESTAMP`].
    Timestamp,
    /// A decimal price with more places than the field, or too large.
    Price,
    /// A configuration value outside its named limits.
    Config,
    /// An execute, cancel, delete or replace names an order not on the
    /// book.
    UnknownOrder(u64),
    /// An add or replace reuses a reference number already on the book.
    DuplicateOrder(u64),
    /// An add or replace with zero shares, or an execute or cancel of
    /// more shares than the order has.
    Shares(u64),
    /// The message's locate differs from the order's.
    Locate(u64),
    /// The book holds [`BookConfig::max_orders`] orders.
    TooManyOrders,
    /// The book holds [`BookConfig::max_levels`] price levels.
    TooManyLevels,
    /// The book tracks [`BookConfig::max_stocks`] stocks.
    TooManyStocks,
}
fictionet::error_display!(Error, f, {
    Error::Length => f.write_str("ITCH message length is wrong"),
    Error::Type(t) => write!(f, "unexpected ITCH message type {t:#04x}"),
    Error::Field => f.write_str("ITCH alpha field is invalid"),
    Error::Side(s) => write!(f, "invalid ITCH buy/sell indicator {s:#04x}"),
    Error::Timestamp => f.write_str("ITCH timestamp does not fit six bytes"),
    Error::Price => f.write_str("ITCH price is invalid"),
    Error::Config => f.write_str("ITCH book configuration is out of range"),
    Error::UnknownOrder(r) => write!(f, "ITCH order {r} is not on the book"),
    Error::DuplicateOrder(r) => write!(f, "ITCH order {r} is already on the book"),
    Error::Shares(r) => write!(f, "ITCH order {r} share count is invalid"),
    Error::Locate(r) => write!(f, "ITCH order {r} belongs to another locate"),
    Error::TooManyOrders => f.write_str("ITCH book order limit reached"),
    Error::TooManyLevels => f.write_str("ITCH book price level limit reached"),
    Error::TooManyStocks => f.write_str("ITCH book stock limit reached"),
});

/// A fault that ends a length-prefixed ITCH stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// A frame length prefix over the configured limit.
    TooLong,
}
fictionet::error_display!(FrameError, f, {
    FrameError::TooLong => f.write_str("ITCH frame is too long"),
});

fictionet::fixed_fields!(Field, take, array; Error, Error::Length;
    from_be_bytes, to_be_bytes; u16, u32, u64);
impl Field for u8 {
    const LEN: usize = 1;
    fn get(b: &[u8]) -> Result<Self, Error> {
        b.first().copied().ok_or(Error::Length)
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.push(*self);
    }
}

/// Nanoseconds since midnight, in six bytes ("Data Types").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Timestamp(u64);
impl Timestamp {
    /// A timestamp. Refuses one over [`MAX_TIMESTAMP`].
    pub fn new(nanos: u64) -> Result<Self, Error> {
        if nanos <= MAX_TIMESTAMP {
            Ok(Self(nanos))
        } else {
            Err(Error::Timestamp)
        }
    }
    /// Nanoseconds since midnight.
    pub fn nanos(self) -> u64 {
        self.0
    }
}
impl Field for Timestamp {
    const LEN: usize = 6;
    fn get(b: &[u8]) -> Result<Self, Error> {
        let b: [u8; 6] = array(b)?;
        let mut wide = [0; 8];
        wide[2..].copy_from_slice(&b);
        Ok(Self(u64::from_be_bytes(wide)))
    }
    fn put(&self, out: &mut Vec<u8>) {
        // The constructor keeps the value within 48 bits.
        out.extend_from_slice(&self.0.to_be_bytes()[2..]);
    }
}

/// A Price (4) field: four bytes with four implied decimal places. The
/// raw value 102500 is $10.2500 ("Data Types").
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Price4(pub u32);
impl fmt::Display for Price4 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        field::write_decimal(f, u64::from(self.0), 4)
    }
}
impl FromStr for Price4 {
    type Err = Error;
    /// Reads "10.25" or "10" as dollars; refuses more than four places.
    fn from_str(s: &str) -> Result<Self, Error> {
        u32::try_from(field::parse_decimal(s, 4).map_err(|_| Error::Price)?)
            .map(Self)
            .map_err(|_| Error::Price)
    }
}
impl Field for Price4 {
    const LEN: usize = 4;
    fn get(b: &[u8]) -> Result<Self, Error> {
        u32::get(b).map(Self)
    }
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
    }
}

/// A Price (8) field: eight bytes with eight implied decimal places, used
/// for the circuit breaker levels (1.2.5.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Price8(pub u64);
impl fmt::Display for Price8 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        field::write_decimal(f, self.0, 8)
    }
}
impl FromStr for Price8 {
    type Err = Error;
    /// Reads a decimal with at most eight places.
    fn from_str(s: &str) -> Result<Self, Error> {
        field::parse_decimal(s, 8)
            .map_err(|_| Error::Price)
            .map(Self)
    }
}
impl Field for Price8 {
    const LEN: usize = 8;
    fn get(b: &[u8]) -> Result<Self, Error> {
        u64::get(b).map(Self)
    }
    fn put(&self, out: &mut Vec<u8>) {
        self.0.put(out);
    }
}

// Alpha fields are printable ASCII ("Data Types"): a byte outside
// 0x20..=0x7e refuses the message.
impl<const N: usize> Field for Alpha<N> {
    const LEN: usize = N;
    fn get(b: &[u8]) -> Result<Self, Error> {
        Alpha::new(array(b)?).map_err(|_| Error::Field)
    }
    fn put(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.as_bytes());
    }
}

/// A buy/sell indicator (1.3, 1.5.1).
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

/// The fields every message carries after its type byte.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Header {
    /// The stock locate code from the day's Stock Directory, or 0 for
    /// messages about no stock ("Architecture").
    pub locate: u16,
    /// Nasdaq's internal tracking number.
    pub tracking: u16,
    /// Nanoseconds since midnight.
    pub timestamp: Timestamp,
}
impl Field for Header {
    const LEN: usize = HEADER_LENGTH;
    fn get(mut b: &[u8]) -> Result<Self, Error> {
        Ok(Self {
            locate: take(&mut b)?,
            tracking: take(&mut b)?,
            timestamp: take(&mut b)?,
        })
    }
    fn put(&self, out: &mut Vec<u8>) {
        self.locate.put(out);
        self.tracking.put(out);
        self.timestamp.put(out);
    }
}

/// An eight-byte stock symbol, padded on the right with spaces.
pub type Stock = Alpha<8>;
/// A four-byte market participant identifier.
pub type Mpid = Alpha<4>;

fn envelope(b: &[u8]) -> Result<(u8, &[u8]), Error> {
    let (&kind, body) = b.split_first().ok_or(Error::Length)?;
    Ok((kind, body))
}

fn check_length(b: &[u8], len: usize) -> Result<(), Error> {
    if b.len() != len {
        return Err(Error::Length);
    }
    Ok(())
}

fn write_head(kind: u8, len: usize, out: &mut Vec<u8>) -> Result<(), Error> {
    out.reserve(len);
    out.push(kind);
    Ok(())
}

fictionet::stdlib::codec::layout! {
    error = Error; type_error = Error::Type;
    field = Field; take = take; put = Field::put; prefix = 1;
    read = envelope; check = check_length; write = write_head;
    unknown = |kind, _| Err(Error::Type(kind));
    message = { [#[derive(Clone, Copy, Debug, PartialEq, Eq)]]
        /// Bytes on the wire, type byte included.
        const LEN; fn wire_len;
    };
    header = { /// Stock locate, tracking number and timestamp.
        header: Header,
    }; tail = {}; tail_ops = ();
    items = []; access = { /// Stock locate, tracking number and timestamp.
        header(&self) -> header: Header;
    };
    length = { /// The specified length for a known message type.
        length_of
    }; variants = {};
    /// Any ITCH 5.0 message.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    Message;

    /// "S", System Event (1.1): a market or feed event. The locate is 0.
    SystemEvent = b'S', 12 {
        /// See [`codes::event`].
        event: u8,
    }

    /// "R", Stock Directory (1.2.1): one active symbol, sent at the start
    /// of the day. It assigns the day's locate code.
    StockDirectory = b'R', 39 {
        /// The symbol.
        stock: Stock,
        /// The listing market or tier: "Q", "G", "S" (Nasdaq), "N", "A",
        /// "P", "Z", "V", or a space.
        market_category: u8,
        /// The Financial Status Indicator: "D", "E", "Q", "S", "G", "H",
        /// "J", "K", "C", "N", or a space.
        financial_status: u8,
        /// Shares in a round lot.
        round_lot_size: u32,
        /// "Y" if Nasdaq accepts only round lots, else "N".
        round_lots_only: u8,
        /// The issue classification (Appendix D).
        issue_classification: u8,
        /// The issue sub-type (Appendix E).
        issue_sub_type: Alpha<2>,
        /// "P" live/production or "T" test.
        authenticity: u8,
        /// Rule 203(b)(3) threshold: "Y", "N", or a space.
        short_sale_threshold: u8,
        /// "Y" if set up as a new IPO, "N", or a space.
        ipo_flag: u8,
        /// LULD reference price tier: "1", "2", or a space.
        luld_reference_price_tier: u8,
        /// "Y" for an exchange traded product, "N", or a space.
        etp_flag: u8,
        /// The ETP's leverage factor, as an integer.
        etp_leverage_factor: u32,
        /// "Y" for an inverse ETP, else "N".
        inverse_indicator: u8,
    }

    /// "H", Stock Trading Action (1.2.2): a stock's trading state.
    StockTradingAction = b'H', 25 {
        /// The symbol.
        stock: Stock,
        /// See [`codes::trading_state`].
        trading_state: u8,
        /// Reserved.
        reserved: u8,
        /// The trading action reason (Appendix C), padded with spaces.
        reason: Alpha<4>,
    }

    /// "Y", Reg SHO Short Sale Price Test Restricted Indicator (1.2.3).
    RegShoRestriction = b'Y', 20 {
        /// The symbol.
        stock: Stock,
        /// "0" no price test, "1" restriction in effect after an intraday
        /// drop, "2" restriction remains in effect.
        action: u8,
    }

    /// "L", Market Participant Position (1.2.4).
    MarketParticipantPosition = b'L', 26 {
        /// The market participant.
        mpid: Mpid,
        /// The symbol.
        stock: Stock,
        /// "Y" primary market maker, "N" not.
        primary_market_maker: u8,
        /// "N" normal, "P" passive, "S" syndicate, "R" pre-syndicate,
        /// "L" penalty.
        market_maker_mode: u8,
        /// "A" active, "E" excused, "W" withdrawn, "S" suspended,
        /// "D" deleted.
        market_participant_state: u8,
    }

    /// "V", MWCB Decline Level (1.2.5.1): the day's market-wide circuit
    /// breaker levels. The locate is 0.
    MwcbDeclineLevel = b'V', 35 {
        /// Level 1.
        level1: Price8,
        /// Level 2.
        level2: Price8,
        /// Level 3.
        level3: Price8,
    }

    /// "W", MWCB Status (1.2.5.2): a circuit breaker level was breached.
    MwcbStatus = b'W', 12 {
        /// "1", "2" or "3".
        breached_level: u8,
    }

    /// "K", IPO Quoting Period Update (1.2.6).
    IpoQuotingPeriodUpdate = b'K', 28 {
        /// The symbol.
        stock: Stock,
        /// The quotation release time, in seconds since midnight; 0 when
        /// canceled or postponed.
        release_time: u32,
        /// "A" anticipated release time, "C" canceled or postponed.
        release_qualifier: u8,
        /// The IPO price; 0 when canceled or postponed.
        ipo_price: Price4,
    }

    /// "J", LULD Auction Collar (1.2.7).
    LuldAuctionCollar = b'J', 35 {
        /// The symbol.
        stock: Stock,
        /// The reference price the collars are set from.
        reference_price: Price4,
        /// The upper auction collar.
        upper_price: Price4,
        /// The lower auction collar.
        lower_price: Price4,
        /// How many times the reopening auction has been extended.
        extension: u32,
    }

    /// "h", Operational Halt (1.2.8): a halt on one Nasdaq market center.
    OperationalHalt = b'h', 21 {
        /// The symbol.
        stock: Stock,
        /// "Q" Nasdaq, "B" BX, "X" PSX.
        market_code: u8,
        /// "H" halted, "T" resumed.
        action: u8,
    }

    /// "A", Add Order without MPID attribution (1.3.1): a new displayed
    /// order on the book.
    AddOrder = b'A', 36 {
        /// The day-unique order reference number.
        order_ref: u64,
        /// The side of the book.
        side: Side,
        /// Displayed shares.
        shares: u32,
        /// The symbol.
        stock: Stock,
        /// The display price.
        price: Price4,
    }

    /// "F", Add Order with MPID attribution (1.3.2).
    AddOrderAttributed = b'F', 40 {
        /// The day-unique order reference number.
        order_ref: u64,
        /// The side of the book.
        side: Side,
        /// Displayed shares.
        shares: u32,
        /// The symbol.
        stock: Stock,
        /// The display price.
        price: Price4,
        /// The market participant the order is attributed to.
        attribution: Mpid,
    }

    /// "E", Order Executed (1.4.1): shares of a book order executed at its
    /// display price.
    OrderExecuted = b'E', 31 {
        /// The order executed.
        order_ref: u64,
        /// Shares executed; subtract from the order.
        executed_shares: u32,
        /// The day-unique match number.
        match_number: u64,
    }

    /// "C", Order Executed With Price (1.4.2): shares of a book order
    /// executed at a price other than its display price.
    OrderExecutedWithPrice = b'C', 36 {
        /// The order executed.
        order_ref: u64,
        /// Shares executed; subtract from the order.
        executed_shares: u32,
        /// The day-unique match number.
        match_number: u64,
        /// "Y" printable, "N" non-printable (counted in a later print).
        printable: u8,
        /// The execution price.
        execution_price: Price4,
    }

    /// "X", Order Cancel (1.4.3): a partial cancel.
    OrderCancel = b'X', 23 {
        /// The order reduced.
        order_ref: u64,
        /// Shares removed from the order.
        cancelled_shares: u32,
    }

    /// "D", Order Delete (1.4.4): the order leaves the book.
    OrderDelete = b'D', 19 {
        /// The order removed.
        order_ref: u64,
    }

    /// "U", Order Replace (1.4.5): the order leaves the book and a new one
    /// with the same side, stock and attribution takes its place.
    OrderReplace = b'U', 35 {
        /// The order removed.
        original_ref: u64,
        /// The replacement's reference number.
        new_ref: u64,
        /// The replacement's displayed shares.
        shares: u32,
        /// The replacement's display price.
        price: Price4,
    }

    /// "P", Trade, non-cross (1.5.1): an execution of a non-displayed
    /// order. It does not change the book.
    Trade = b'P', 44 {
        /// Always zero since December 6, 2010.
        order_ref: u64,
        /// Always "B" since July 14, 2014.
        side: Side,
        /// Shares matched.
        shares: u32,
        /// The symbol.
        stock: Stock,
        /// The match price.
        price: Price4,
        /// The day-unique match number.
        match_number: u64,
    }

    /// "Q", Cross Trade (1.5.2): the bulk print of a cross.
    CrossTrade = b'Q', 40 {
        /// Shares matched in the cross.
        shares: u64,
        /// The symbol.
        stock: Stock,
        /// The cross price.
        cross_price: Price4,
        /// The day-unique match number.
        match_number: u64,
        /// See [`codes::cross_type`].
        cross_type: u8,
    }

    /// "B", Broken Trade / Order Execution (1.5.3).
    BrokenTrade = b'B', 19 {
        /// The match number of the execution broken.
        match_number: u64,
    }

    /// "I", Net Order Imbalance Indicator (1.6).
    Noii = b'I', 50 {
        /// Shares paired at the current reference price.
        paired_shares: u64,
        /// Shares not paired at the current reference price.
        imbalance_shares: u64,
        /// "B" buy, "S" sell, "N" none, "O" insufficient orders, "P"
        /// paused.
        imbalance_direction: u8,
        /// The symbol.
        stock: Stock,
        /// The hypothetical clearing price for cross orders only.
        far_price: Price4,
        /// The hypothetical clearing price for cross and continuous
        /// orders.
        near_price: Price4,
        /// The price the shares are calculated at.
        current_reference_price: Price4,
        /// See [`codes::cross_type`].
        cross_type: u8,
        /// The near price's deviation from the reference: "L", "1" to
        /// "9", "A", "B", "C", or a space.
        price_variation: u8,
    }

    /// "N", Retail Price Improvement Indicator (1.7).
    Rpii = b'N', 20 {
        /// The symbol.
        stock: Stock,
        /// "B" buy side, "S" sell side, "A" both, "N" none.
        interest_flag: u8,
    }

    /// "O", Direct Listing with Capital Raise Price Discovery (1.8).
    DirectListing = b'O', 48 {
        /// The symbol.
        stock: Stock,
        /// "Y" eligible to be released for trading, "N" not.
        open_eligibility: u8,
        /// The minimum allowable price.
        minimum_price: Price4,
        /// The maximum allowable price.
        maximum_price: Price4,
        /// The reference price when the volatility test passed.
        near_execution_price: Price4,
        /// When the near execution price was set. The specification gives
        /// an eight-byte integer and no unit.
        near_execution_time: u64,
        /// The lower auction collar.
        lower_collar: Price4,
        /// The upper auction collar.
        upper_collar: Price4,
    }
}

/// The values the specification lists for one-byte code fields.
pub mod codes {
    /// System event codes (1.1).
    pub mod event {
        /// Start of messages: the first message of the day.
        pub const START_OF_MESSAGES: u8 = b'O';
        /// Start of system hours: Nasdaq accepts orders.
        pub const START_OF_SYSTEM_HOURS: u8 = b'S';
        /// Start of market hours.
        pub const START_OF_MARKET_HOURS: u8 = b'Q';
        /// End of market hours.
        pub const END_OF_MARKET_HOURS: u8 = b'M';
        /// End of system hours: no new orders today.
        pub const END_OF_SYSTEM_HOURS: u8 = b'E';
        /// End of messages: the last message of the day.
        pub const END_OF_MESSAGES: u8 = b'C';
    }
    /// Stock trading states (1.2.2).
    pub mod trading_state {
        /// Halted across all U.S. equity markets.
        pub const HALTED: u8 = b'H';
        /// Paused across all U.S. equity markets.
        pub const PAUSED: u8 = b'P';
        /// Quotation only period.
        pub const QUOTATION_ONLY: u8 = b'Q';
        /// Trading on Nasdaq.
        pub const TRADING: u8 = b'T';
    }
    /// Cross types (1.5.2, 1.6).
    pub mod cross_type {
        /// Nasdaq Opening Cross.
        pub const OPENING: u8 = b'O';
        /// Nasdaq Closing Cross.
        pub const CLOSING: u8 = b'C';
        /// Cross for IPO and halted or paused securities.
        pub const HALT_OR_IPO: u8 = b'H';
        /// Extended Trading Close (NOII only).
        pub const EXTENDED_TRADING_CLOSE: u8 = b'A';
    }
}

fictionet::prefixed! {
    /// Reads length-prefixed messages (a two-byte big-endian length, then the
    /// message) from a byte stream, without holding input. This is the layout
    /// of Nasdaq's binary ITCH files, and of MoldUDP64 message blocks.
    ///
    /// Each item is one message, parsed: `Err` for a frame that does not
    /// parse (an unknown type, a length that does not match the type), so
    /// the caller decides whether to skip it. A length prefix over the limit
    /// ends the stream with [`FrameError::TooLong`], read from the prefix alone.
    ///
    /// ```
    /// use fictionet::stdlib::codec::Frames;
    /// use fictionet::stdlib::codec::{finish, pump, Stream, Wire};
    /// use fictionet::stdlib::protocols::itch::{Header, Message, MwcbStatus};
    ///
    /// let status = MwcbStatus { header: Header::default(), breached_level: b'1' };
    /// let mut file = vec![0, 12];
    /// status.write(&mut file)?;
    /// let mut stream = Stream::new(Frames::<Message>::default());
    /// let mut messages = Vec::new();
    /// pump(&mut stream, &file[..5], |m| messages.push(m))?;
    /// pump(&mut stream, &file[5..], |m| messages.push(m))?;
    /// finish(&mut stream, |m| messages.push(m))?;
    /// assert_eq!(messages, [Ok(Message::MwcbStatus(status))]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    Message => (Result<Message, Error>, FrameError, usize);
    name = "ITCH";
    default { MAX_FRAME }
    normalize(limit) { limit.min(MAX_FRAME) }
    capacity(limit) { let limit = *limit;
        LENGTH_PREFIX + limit }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some((prefix, rest)) = input.split_at_checked(LENGTH_PREFIX) else {
            return Ok(None);
        };
        let length = usize::from(u16::from_be_bytes([prefix[0], prefix[1]]));
        if length > limit {
            return Err(FrameError::TooLong);
        }
        let Some(body) = rest.get(..length) else {
            return Ok(None);
        };
        Ok(Some((Message::parse(body), LENGTH_PREFIX + length)))
    }
}

/// The limits of a [`Book`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BookConfig {
    /// The most live orders, 1 to [`MAX_ORDERS`].
    pub max_orders: usize,
    /// The most price levels over every stock and side, 1 to
    /// [`MAX_LEVELS`].
    pub max_levels: usize,
    /// The most stocks with orders or a directory entry, 1 to
    /// [`MAX_STOCKS`].
    pub max_stocks: usize,
}
impl Default for BookConfig {
    fn default() -> Self {
        Self {
            max_orders: DEFAULT_MAX_ORDERS,
            max_levels: DEFAULT_MAX_LEVELS,
            max_stocks: DEFAULT_MAX_STOCKS,
        }
    }
}

/// A live order on a [`Book`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Order {
    /// The stock's locate code.
    pub locate: u16,
    /// The side of the book.
    pub side: Side,
    /// The display price.
    pub price: Price4,
    /// Displayed shares left.
    pub shares: u32,
}

/// One price level of one side of a stock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Level {
    /// The price.
    pub price: Price4,
    /// Displayed shares at this price.
    pub shares: u64,
    /// Orders at this price.
    pub orders: usize,
}

/// What [`Book::apply`] did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applied {
    /// The message does not change the book: trades, crosses, events,
    /// and an execute or cancel of zero shares of an order on the book.
    Ignored,
    /// The message changed this side of this stock.
    Changed {
        /// The stock's locate code.
        locate: u16,
        /// The side changed.
        side: Side,
    },
    /// A Stock Directory entry recorded the locate's symbol.
    Directory {
        /// The locate code assigned.
        locate: u16,
    },
}

#[derive(Clone, Debug, Default)]
struct StockBook {
    symbol: Option<Stock>,
    bids: Levels<Price4>,
    asks: Levels<Price4>,
}
impl StockBook {
    fn side(&self, side: Side) -> &Levels<Price4> {
        match side {
            Side::Buy => &self.bids,
            Side::Sell => &self.asks,
        }
    }
    fn side_mut(&mut self, side: Side) -> &mut Levels<Price4> {
        match side {
            Side::Buy => &mut self.bids,
            Side::Sell => &mut self.asks,
        }
    }
}

/// A full-depth order book built from ITCH order messages, without I/O.
///
/// [`apply`](Self::apply) each message in sequence order. Add Order ("A",
/// "F") puts an order on the book; Order Executed ("E", "C") and Order
/// Cancel ("X") take shares off it, removing it at zero; Order Delete
/// ("D") removes it; Order Replace ("U") removes it and adds the
/// replacement on the same side and stock (1.3, 1.4). Stock Directory
/// ("R") records each locate's symbol. Other messages leave the book as
/// it is. Prices are display prices: an execution at another price ("C")
/// takes shares from the order's level.
///
/// Orders, price levels and stocks are each bounded by [`BookConfig`]. A
/// message that would pass a limit, or that does not fit the book (an
/// unknown order, too many shares), is refused and the book is unchanged.
#[derive(Clone, Debug)]
pub struct Book {
    config: BookConfig,
    orders: HashMap<u64, Order>,
    stocks: HashMap<u16, StockBook>,
    levels: usize,
}
impl Book {
    /// An empty book. Refuses limits outside their named ranges.
    pub fn new(config: BookConfig) -> Result<Self, Error> {
        if !(1..=MAX_ORDERS).contains(&config.max_orders)
            || !(1..=MAX_LEVELS).contains(&config.max_levels)
            || !(1..=MAX_STOCKS).contains(&config.max_stocks)
        {
            return Err(Error::Config);
        }
        Ok(Self {
            config,
            orders: HashMap::new(),
            stocks: HashMap::new(),
            levels: 0,
        })
    }
    /// Live orders.
    pub fn order_count(&self) -> usize {
        self.orders.len()
    }
    /// Price levels over every stock and side.
    pub fn level_count(&self) -> usize {
        self.levels
    }
    /// Stocks with orders or a directory entry.
    pub fn stock_count(&self) -> usize {
        self.stocks.len()
    }
    /// A live order by reference number.
    pub fn order(&self, order_ref: u64) -> Option<&Order> {
        self.orders.get(&order_ref)
    }
    /// The symbol a Stock Directory message gave `locate`.
    pub fn symbol(&self, locate: u16) -> Option<Stock> {
        self.stocks.get(&locate).and_then(|s| s.symbol)
    }
    /// The highest bid of `locate`.
    pub fn best_bid(&self, locate: u16) -> Option<Level> {
        let (price, a) = self.stocks.get(&locate)?.bids.iter().next_back()?;
        Some(level(*price, a))
    }
    /// The lowest ask of `locate`.
    pub fn best_ask(&self, locate: u16) -> Option<Level> {
        let (price, a) = self.stocks.get(&locate)?.asks.iter().next()?;
        Some(level(*price, a))
    }
    /// Up to `n` levels of one side of `locate`, best first.
    pub fn depth(&self, locate: u16, side: Side, n: usize) -> Vec<Level> {
        let Some(stock) = self.stocks.get(&locate) else {
            return Vec::new();
        };
        let map = stock.side(side);
        let levels = map.iter().map(|(p, a)| level(*p, a));
        match side {
            Side::Buy => levels.rev().take(n).collect(),
            Side::Sell => levels.take(n).collect(),
        }
    }

    /// Applies one message. See [`Book`] for which messages change it.
    pub fn apply(&mut self, message: &Message) -> Result<Applied, Error> {
        let locate = message.header().locate;
        match message {
            Message::AddOrder(m) => self.add(m.order_ref, locate, m.side, m.price, m.shares),
            Message::AddOrderAttributed(m) => {
                self.add(m.order_ref, locate, m.side, m.price, m.shares)
            }
            Message::OrderExecuted(m) => self.reduce(m.order_ref, locate, m.executed_shares),
            Message::OrderExecutedWithPrice(m) => {
                self.reduce(m.order_ref, locate, m.executed_shares)
            }
            Message::OrderCancel(m) => self.reduce(m.order_ref, locate, m.cancelled_shares),
            Message::OrderDelete(m) => {
                let order = self.live(m.order_ref, locate)?;
                self.reduce(m.order_ref, locate, order.shares)
            }
            Message::OrderReplace(m) => self.replace(m, locate),
            Message::StockDirectory(m) => {
                if !self.stocks.contains_key(&locate) && self.stocks.len() >= self.config.max_stocks
                {
                    return Err(Error::TooManyStocks);
                }
                self.stocks.entry(locate).or_default().symbol = Some(m.stock);
                Ok(Applied::Directory { locate })
            }
            _ => Ok(Applied::Ignored),
        }
    }

    fn live(&self, order_ref: u64, locate: u16) -> Result<Order, Error> {
        let order = *self
            .orders
            .get(&order_ref)
            .ok_or(Error::UnknownOrder(order_ref))?;
        if order.locate != locate {
            return Err(Error::Locate(order_ref));
        }
        Ok(order)
    }
    fn has_level(&self, locate: u16, side: Side, price: Price4) -> bool {
        self.stocks
            .get(&locate)
            .is_some_and(|s| s.side(side).get(&price).is_some())
    }
    /// Checks that an order can be added after `freed`, the order a
    /// replace takes off the book first, is gone.
    fn check_add(
        &self,
        order_ref: u64,
        order: Order,
        freed: Option<(u64, Order)>,
    ) -> Result<(), Error> {
        if order.shares == 0 {
            return Err(Error::Shares(order_ref));
        }
        let reused = freed.is_some_and(|(r, _)| r == order_ref);
        if self.orders.contains_key(&order_ref) && !reused {
            return Err(Error::DuplicateOrder(order_ref));
        }
        let orders = self.orders.len() - usize::from(freed.is_some());
        if orders >= self.config.max_orders {
            return Err(Error::TooManyOrders);
        }
        if !self.stocks.contains_key(&order.locate) && self.stocks.len() >= self.config.max_stocks {
            return Err(Error::TooManyStocks);
        }
        let mut levels = self.levels;
        let mut joins = self.has_level(order.locate, order.side, order.price);
        if let Some((_, old)) = freed {
            let empties = self
                .stocks
                .get(&old.locate)
                .and_then(|s| s.side(old.side).get(&old.price))
                .is_some_and(|a| a.orders == 1);
            if empties {
                levels -= 1;
                if (old.locate, old.side, old.price) == (order.locate, order.side, order.price) {
                    joins = false;
                }
            }
        }
        if !joins && levels >= self.config.max_levels {
            return Err(Error::TooManyLevels);
        }
        Ok(())
    }
    fn insert(&mut self, order_ref: u64, order: Order) {
        let stock = self.stocks.entry(order.locate).or_default();
        if stock
            .side_mut(order.side)
            .add(order.price, u64::from(order.shares))
        {
            self.levels += 1;
        }
        self.orders.insert(order_ref, order);
    }
    /// Takes `shares` off a live order's level, and the order off the
    /// book when none are left. A stock with no levels left and no
    /// directory entry is forgotten. The caller has checked the shares.
    fn take_shares(&mut self, order_ref: u64, order: Order, shares: u32) {
        let left = order.shares - shares;
        if let Some(stock) = self.stocks.get_mut(&order.locate) {
            if stock
                .side_mut(order.side)
                .reduce(&order.price, u64::from(shares), left == 0)
            {
                self.levels = self.levels.saturating_sub(1);
            }
            if stock.symbol.is_none() && stock.bids.is_empty() && stock.asks.is_empty() {
                self.stocks.remove(&order.locate);
            }
        }
        if left == 0 {
            self.orders.remove(&order_ref);
        } else if let Some(o) = self.orders.get_mut(&order_ref) {
            o.shares = left;
        }
    }
    fn add(
        &mut self,
        order_ref: u64,
        locate: u16,
        side: Side,
        price: Price4,
        shares: u32,
    ) -> Result<Applied, Error> {
        let order = Order {
            locate,
            side,
            price,
            shares,
        };
        self.check_add(order_ref, order, None)?;
        self.insert(order_ref, order);
        Ok(Applied::Changed { locate, side })
    }
    fn reduce(&mut self, order_ref: u64, locate: u16, shares: u32) -> Result<Applied, Error> {
        let order = self.live(order_ref, locate)?;
        if shares > order.shares {
            return Err(Error::Shares(order_ref));
        }
        if shares == 0 {
            return Ok(Applied::Ignored);
        }
        self.take_shares(order_ref, order, shares);
        Ok(Applied::Changed {
            locate,
            side: order.side,
        })
    }
    fn replace(&mut self, m: &OrderReplace, locate: u16) -> Result<Applied, Error> {
        let old = self.live(m.original_ref, locate)?;
        let new = Order {
            locate,
            side: old.side,
            price: m.price,
            shares: m.shares,
        };
        self.check_add(m.new_ref, new, Some((m.original_ref, old)))?;
        self.take_shares(m.original_ref, old, old.shares);
        self.insert(m.new_ref, new);
        Ok(Applied::Changed {
            locate,
            side: old.side,
        })
    }
}
fn level(price: Price4, a: &Aggregate) -> Level {
    Level {
        price,
        shares: a.quantity,
        orders: a.orders,
    }
}


//! QPACK (RFC 9204): Fictionet's encoder and decoder, with their encoder
//! and decoder streams and field sections between them.
//!
//! The environment is an HTTP/3 connection with one QPACK encoder and one
//! decoder. The encoder is the production [`Encoder`], driven by the
//! input: it sets the table capacity, inserts and duplicates entries, and
//! encodes field sections on request streams. The decoder is the
//! production [`Table`] and [`BlockedSections`]. Between them are the
//! encoder stream, the decoder stream and the request streams: each
//! stream is in order, and the input chooses which stream moves next and
//! by how much, as QUIC may. The input may also write any bytes onto any
//! of the three, so the decoder faces any encoder and the encoder any
//! decoder.
//!
//! The specification is [`rfc`], below: the RFC's integers (section
//! 4.1.1), strings (4.1.2, with RFC 7541's Huffman code from
//! [`crate::hpack::rfc`]), the static table (Appendix A, generated from
//! the RFC text), encoder and decoder instructions (4.3, 4.4), the
//! dynamic table and its eviction (3.2), the Required Insert Count and
//! Base (4.5.1), field lines (4.5.2 to 4.5.6) and the Known Received Count
//! (2.1.4). The limits RFC 9204 leaves to an implementation are the ones
//! the code documents: integers below 2^62 in at most
//! `qpack::MAX_INTEGER_BYTES` bytes, strings of at most `qpack::MAX_STRING`
//! octets, a table capacity of at most `qpack::MAX_TABLE_CAPACITY`, and
//! the field section limits `MAX_SECTION_BYTES`, `MAX_FIELDS` and
//! `MAX_FIELD_SECTION_SIZE`. Where the RFC says a decoder MAY refuse a
//! Required Insert Count larger than needed (section 2.2.1), the code
//! refuses it, as `qpack::Error::InsertCount` documents, and so does the
//! reference.
//!
//! The properties: the decoder's table and every section it decodes,
//! blocks or refuses agree with the reference on any bytes; the table's
//! size stays within its capacity and the capacity within its maximum
//! (3.2.1 to 3.2.3); the Required Insert Count encodes and decodes as
//! 4.5.1.1 says; the decoder blocks no more streams than it allows
//! (2.1.2); the encoder only references entries the decoder has
//! acknowledged, so no stream can block, and only evicts evictable
//! entries (2.1.1, 3.2.2); the Known Received Count follows 2.1.4 and
//! 4.4 on any decoder stream; an encoded section decodes to the fields it
//! was given; the two tables stay in step; and the decoder's feedback
//! accounts for exactly its inserts. These are the invariants of the
//! deleted TLA+ models `QpackSync` (`KnownBound`, `NoBlocking`,
//! `ReferencesRetained`, `UnreceivedRetained`, `AcknowledgmentsOrdered`,
//! `CancellationPreservesCount`) and `QpackFeedback`
//! (`FeedbackAccounts`, `KnownBound`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use fictionet::stdlib::codec::{Frames, Stream, Wire};
use fictionet::stdlib::protocols::qpack::{
    self, BlockedSections, DecoderInstruction, Encoder, EncoderInstruction, Field, Huffman,
    SectionResult, Style, Table,
};

use crate::input::Input;
use crate::seed::Seed;
use crate::spec::{Spec, Why};

/// RFC 9204, as an encoder and a decoder read it.
pub mod rfc {
    use std::collections::{BTreeSet, VecDeque};

    use fictionet::stdlib::protocols::qpack::{
        MAX_FIELD_SECTION_SIZE, MAX_FIELDS, MAX_INTEGER_BYTES, MAX_SECTION_BYTES, MAX_STRING,
        MAX_TABLE_CAPACITY,
    };

    use crate::hpack::rfc::huffman_decode;

    /// The largest integer the code accepts: a QUIC variable-length
    /// integer, as `quic::MAX_VARINT` documents.
    pub const MAX_INTEGER: u64 = (1 << 62) - 1;

    /// Appendix A, generated from the RFC text, in index order from 0.
    pub const STATIC: [(&[u8], &[u8]); 99] = [
        (b":authority", b""),                                    // 0
        (b":path", b"/"),                                        // 1
        (b"age", b"0"),                                          // 2
        (b"content-disposition", b""),                           // 3
        (b"content-length", b"0"),                               // 4
        (b"cookie", b""),                                        // 5
        (b"date", b""),                                          // 6
        (b"etag", b""),                                          // 7
        (b"if-modified-since", b""),                             // 8
        (b"if-none-match", b""),                                 // 9
        (b"last-modified", b""),                                 // 10
        (b"link", b""),                                          // 11
        (b"location", b""),                                      // 12
        (b"referer", b""),                                       // 13
        (b"set-cookie", b""),                                    // 14
        (b":method", b"CONNECT"),                                // 15
        (b":method", b"DELETE"),                                 // 16
        (b":method", b"GET"),                                    // 17
        (b":method", b"HEAD"),                                   // 18
        (b":method", b"OPTIONS"),                                // 19
        (b":method", b"POST"),                                   // 20
        (b":method", b"PUT"),                                    // 21
        (b":scheme", b"http"),                                   // 22
        (b":scheme", b"https"),                                  // 23
        (b":status", b"103"),                                    // 24
        (b":status", b"200"),                                    // 25
        (b":status", b"304"),                                    // 26
        (b":status", b"404"),                                    // 27
        (b":status", b"503"),                                    // 28
        (b"accept", b"*/*"),                                     // 29
        (b"accept", b"application/dns-message"),                 // 30
        (b"accept-encoding", b"gzip, deflate, br"),              // 31
        (b"accept-ranges", b"bytes"),                            // 32
        (b"access-control-allow-headers", b"cache-control"),     // 33
        (b"access-control-allow-headers", b"content-type"),      // 34
        (b"access-control-allow-origin", b"*"),                  // 35
        (b"cache-control", b"max-age=0"),                        // 36
        (b"cache-control", b"max-age=2592000"),                  // 37
        (b"cache-control", b"max-age=604800"),                   // 38
        (b"cache-control", b"no-cache"),                         // 39
        (b"cache-control", b"no-store"),                         // 40
        (b"cache-control", b"public, max-age=31536000"),         // 41
        (b"content-encoding", b"br"),                            // 42
        (b"content-encoding", b"gzip"),                          // 43
        (b"content-type", b"application/dns-message"),           // 44
        (b"content-type", b"application/javascript"),            // 45
        (b"content-type", b"application/json"),                  // 46
        (b"content-type", b"application/x-www-form-urlencoded"), // 47
        (b"content-type", b"image/gif"),                         // 48
        (b"content-type", b"image/jpeg"),                        // 49
        (b"content-type", b"image/png"),                         // 50
        (b"content-type", b"text/css"),                          // 51
        (b"content-type", b"text/html; charset=utf-8"),          // 52
        (b"content-type", b"text/plain"),                        // 53
        (b"content-type", b"text/plain;charset=utf-8"),          // 54
        (b"range", b"bytes=0-"),                                 // 55
        (b"strict-transport-security", b"max-age=31536000"),     // 56
        (
            b"strict-transport-security",
            b"max-age=31536000; includesubdomains",
        ), // 57
        (
            b"strict-transport-security",
            b"max-age=31536000; includesubdomains; preload",
        ), // 58
        (b"vary", b"accept-encoding"),                           // 59
        (b"vary", b"origin"),                                    // 60
        (b"x-content-type-options", b"nosniff"),                 // 61
        (b"x-xss-protection", b"1; mode=block"),                 // 62
        (b":status", b"100"),                                    // 63
        (b":status", b"204"),                                    // 64
        (b":status", b"206"),                                    // 65
        (b":status", b"302"),                                    // 66
        (b":status", b"400"),                                    // 67
        (b":status", b"403"),                                    // 68
        (b":status", b"421"),                                    // 69
        (b":status", b"425"),                                    // 70
        (b":status", b"500"),                                    // 71
        (b"accept-language", b""),                               // 72
        (b"access-control-allow-credentials", b"FALSE"),         // 73
        (b"access-control-allow-credentials", b"TRUE"),          // 74
        (b"access-control-allow-headers", b"*"),                 // 75
        (b"access-control-allow-methods", b"get"),               // 76
        (b"access-control-allow-methods", b"get, post, options"), // 77
        (b"access-control-allow-methods", b"options"),           // 78
        (b"access-control-expose-headers", b"content-length"),   // 79
        (b"access-control-request-headers", b"content-type"),    // 80
        (b"access-control-request-method", b"get"),              // 81
        (b"access-control-request-method", b"post"),             // 82
        (b"alt-svc", b"clear"),                                  // 83
        (b"authorization", b""),                                 // 84
        (
            b"content-security-policy",
            b"script-src 'none'; object-src 'none'; base-uri 'none'",
        ), // 85
        (b"early-data", b"1"),                                   // 86
        (b"expect-ct", b""),                                     // 87
        (b"forwarded", b""),                                     // 88
        (b"if-range", b""),                                      // 89
        (b"origin", b""),                                        // 90
        (b"purpose", b"prefetch"),                               // 91
        (b"server", b""),                                        // 92
        (b"timing-allow-origin", b"*"),                          // 93
        (b"upgrade-insecure-requests", b"1"),                    // 94
        (b"user-agent", b""),                                    // 95
        (b"x-forwarded-for", b""),                               // 96
        (b"x-frame-options", b"deny"),                           // 97
        (b"x-frame-options", b"sameorigin"),                     // 98
    ];

    /// What a reader found at the start of some bytes.
    #[derive(Debug, PartialEq, Eq)]
    pub enum Read<T> {
        /// The bytes end before the value does.
        Need,
        /// The bytes cannot be the value.
        Bad,
        /// The value and how many bytes it took.
        Got(T, usize),
    }

    /// Section 4.1.1, RFC 7541 section 5.1: an integer with an N-bit
    /// prefix, of at most `MAX_INTEGER_BYTES` bytes and at most
    /// `MAX_INTEGER`.
    pub fn int(p: u8, bs: &[u8]) -> Read<u64> {
        let Some(&b0) = bs.first() else {
            return Read::Need;
        };
        let max = (1u16 << p) - 1;
        let first = u16::from(b0) & max;
        if first < max {
            return Read::Got(u64::from(first), 1);
        }
        let mut value = u128::from(max);
        for i in 1..MAX_INTEGER_BYTES {
            let Some(&b) = bs.get(i) else {
                return Read::Need;
            };
            value += u128::from(b & 127) << (7 * (i - 1));
            if b & 128 == 0 {
                return if value > u128::from(MAX_INTEGER) {
                    Read::Bad
                } else {
                    Read::Got(value as u64, i + 1)
                };
            }
        }
        Read::Bad
    }

    /// Section 4.1.2: a string whose H bit sits just above its N-bit
    /// length: its H bit and octets, still coded. A length above
    /// `MAX_STRING` is refused as soon as it is read.
    pub fn string(p: u8, bs: &[u8]) -> Read<(bool, &[u8])> {
        let Some(&b0) = bs.first() else {
            return Read::Need;
        };
        let huffman = b0 & (1 << p) != 0;
        let (len, n) = match int(p, bs) {
            Read::Got(len, n) => (len, n),
            Read::Need => return Read::Need,
            Read::Bad => return Read::Bad,
        };
        if len > MAX_STRING as u64 {
            return Read::Bad;
        }
        match bs.get(n..n + len as usize) {
            Some(octets) => Read::Got((huffman, octets), n + len as usize),
            None => Read::Need,
        }
    }

    /// A string's octets: Huffman decoded (RFC 7541 section 5.2) when
    /// its H bit is set, within `MAX_STRING`.
    pub fn octets(s: (bool, &[u8])) -> Option<Vec<u8>> {
        if s.0 {
            huffman_decode(s.1, MAX_STRING)
        } else {
            Some(s.1.to_vec())
        }
    }

    /// Reads several values in a row, stopping at the first that needs
    /// more bytes or is bad.
    struct Cursor<'a> {
        bs: &'a [u8],
        at: usize,
    }

    impl<'a> Cursor<'a> {
        fn int(&mut self, p: u8) -> Result<u64, Read<()>> {
            match int(p, &self.bs[self.at..]) {
                Read::Got(v, n) => {
                    self.at += n;
                    Ok(v)
                }
                Read::Need => Err(Read::Need),
                Read::Bad => Err(Read::Bad),
            }
        }

        fn string(&mut self, p: u8) -> Result<(bool, &'a [u8]), Read<()>> {
            match string(p, &self.bs[self.at..]) {
                Read::Got(s, n) => {
                    self.at += n;
                    Ok(s)
                }
                Read::Need => Err(Read::Need),
                Read::Bad => Err(Read::Bad),
            }
        }

        fn first(&self) -> Option<u8> {
            self.bs.get(self.at).copied()
        }
    }

    fn lift<T>(r: Result<T, Read<()>>, at: usize) -> Read<T> {
        match r {
            Ok(v) => Read::Got(v, at),
            Err(Read::Need) => Read::Need,
            Err(_) => Read::Bad,
        }
    }

    /// Section 4.3: an encoder instruction.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Ins {
        SetCapacity(u64),
        InsertNameRef {
            static_table: bool,
            index: u64,
            value: Vec<u8>,
        },
        InsertLiteral {
            name: Vec<u8>,
            value: Vec<u8>,
        },
        Duplicate(u64),
    }

    /// Sections 4.3.1 to 4.3.4: '001' Set Dynamic Table Capacity with a
    /// 5-bit prefix; '1T' Insert with Name Reference, a 6-bit index and a
    /// value with a 7-bit length; '01H' Insert with Literal Name, a name
    /// with a 5-bit length and a value with a 7-bit length; '000'
    /// Duplicate with a 5-bit relative index.
    pub fn encoder_instruction(bs: &[u8]) -> Read<Ins> {
        let mut c = Cursor { bs, at: 0 };
        let Some(b0) = c.first() else {
            return Read::Need;
        };
        let read = |c: &mut Cursor| -> Result<Ins, Read<()>> {
            Ok(if b0 & 0x80 != 0 {
                let index = c.int(6)?;
                let value = c.string(7)?;
                Ins::InsertNameRef {
                    static_table: b0 & 0x40 != 0,
                    index,
                    value: octets(value).ok_or(Read::Bad)?,
                }
            } else if b0 & 0x40 != 0 {
                let name = c.string(5)?;
                let value = c.string(7)?;
                Ins::InsertLiteral {
                    name: octets(name).ok_or(Read::Bad)?,
                    value: octets(value).ok_or(Read::Bad)?,
                }
            } else if b0 & 0x20 != 0 {
                Ins::SetCapacity(c.int(5)?)
            } else {
                Ins::Duplicate(c.int(5)?)
            })
        };
        let r = read(&mut c);
        lift(r, c.at)
    }

    /// Section 4.4: a decoder instruction.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum DecIns {
        Ack(u64),
        Cancel(u64),
        Increment(u64),
    }

    /// Sections 4.4.1 to 4.4.3: '1' Section Acknowledgment with a 7-bit
    /// stream ID; '01' Stream Cancellation with a 6-bit stream ID; '00'
    /// Insert Count Increment with a 6-bit increment.
    pub fn decoder_instruction(bs: &[u8]) -> Read<DecIns> {
        let mut c = Cursor { bs, at: 0 };
        let Some(b0) = c.first() else {
            return Read::Need;
        };
        let r = if b0 & 0x80 != 0 {
            c.int(7).map(DecIns::Ack)
        } else if b0 & 0x40 != 0 {
            c.int(6).map(DecIns::Cancel)
        } else {
            c.int(6).map(DecIns::Increment)
        };
        lift(r, c.at)
    }

    /// Section 3.2.1: an entry's size is its name, its value and 32.
    pub fn size(name: &[u8], value: &[u8]) -> u64 {
        name.len() as u64 + value.len() as u64 + 32
    }

    /// Section 3.2: the dynamic table, oldest entry first, with absolute
    /// indexes counting inserts from 0 (3.2.4).
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct Table {
        pub entries: VecDeque<(Vec<u8>, Vec<u8>)>,
        pub size: u64,
        pub capacity: u64,
        /// SETTINGS_QPACK_MAX_TABLE_CAPACITY as the decoder sent it.
        pub advertised: u64,
        /// Insert Count: inserts and duplicates so far.
        pub inserted: u64,
    }

    impl Table {
        pub fn new(advertised: u64) -> Table {
            Table {
                entries: VecDeque::new(),
                size: 0,
                capacity: 0,
                advertised,
                inserted: 0,
            }
        }

        /// Section 3.2.3: the most the capacity may be, lowered to the
        /// documented `MAX_TABLE_CAPACITY`.
        pub fn max_capacity(&self) -> u64 {
            self.advertised.min(MAX_TABLE_CAPACITY)
        }

        /// Section 4.5.1.1: MaxEntries = floor(MaxTableCapacity / 32).
        pub fn max_entries(&self) -> u64 {
            self.advertised / 32
        }

        pub fn first(&self) -> u64 {
            self.inserted - self.entries.len() as u64
        }

        /// The entry with absolute index `abs`, if not evicted.
        pub fn get(&self, abs: u64) -> Option<&(Vec<u8>, Vec<u8>)> {
            let i = abs.checked_sub(self.first())?;
            self.entries.get(usize::try_from(i).ok()?)
        }

        /// Section 4.3: a relative index on the encoder stream counts back
        /// from the newest entry, 0 being the newest.
        fn relative(&self, r: u64) -> Option<&(Vec<u8>, Vec<u8>)> {
            self.get(self.inserted.checked_sub(r.checked_add(1)?)?)
        }

        /// Evicts the oldest entries until the size is at most `room`,
        /// and returns the absolute indexes evicted.
        fn evict_to(&mut self, room: u64, out: &mut Vec<u64>) {
            while self.size > room {
                let abs = self.first();
                let (n, v) = self.entries.pop_front().expect("size counts entries");
                self.size -= size(&n, &v);
                out.push(abs);
            }
        }

        /// Applies an instruction, as section 3.2.2 says, and returns the
        /// absolute indexes it evicted, or `None` where the decoder must
        /// fail the connection: a capacity above the maximum (3.2.3), a
        /// reference to an entry it does not hold (2.2.3, 3.1), or an
        /// entry larger than the capacity (3.2.2). On `None` nothing
        /// changes.
        pub fn apply(&mut self, ins: &Ins) -> Option<Vec<u64>> {
            let mut evicted = Vec::new();
            let (name, value) = match ins {
                Ins::SetCapacity(c) => {
                    if *c > self.max_capacity() {
                        return None;
                    }
                    self.capacity = *c;
                    self.evict_to(*c, &mut evicted);
                    return Some(evicted);
                }
                Ins::InsertNameRef {
                    static_table: true,
                    index,
                    value,
                } => (
                    STATIC.get(usize::try_from(*index).ok()?)?.0.to_vec(),
                    value.clone(),
                ),
                Ins::InsertNameRef {
                    static_table: false,
                    index,
                    value,
                } => (self.relative(*index)?.0.clone(), value.clone()),
                Ins::InsertLiteral { name, value } => (name.clone(), value.clone()),
                Ins::Duplicate(index) => self.relative(*index)?.clone(),
            };
            let s = size(&name, &value);
            if s > self.capacity {
                return None;
            }
            self.evict_to(self.capacity - s, &mut evicted);
            self.size += s;
            self.entries.push_back((name, value));
            self.inserted += 1;
            Some(evicted)
        }
    }

    /// Section 4.5.1.1, as written there.
    pub fn encode_ric(ric: u64, max_entries: u64) -> u64 {
        if ric == 0 {
            0
        } else {
            (u128::from(ric) % (2 * u128::from(max_entries)) + 1) as u64
        }
    }

    /// Section 4.5.1.1's decoding algorithm, as written there, in
    /// integers that do not overflow. `None` is its "Error".
    pub fn decode_ric(encoded: u64, max_entries: u64, total: u64) -> Option<u64> {
        let full = 2 * u128::from(max_entries);
        if encoded == 0 {
            return Some(0);
        }
        if u128::from(encoded) > full {
            return None;
        }
        let max_value = u128::from(total) + u128::from(max_entries);
        let max_wrapped = max_value / full * full;
        let mut ric = max_wrapped + u128::from(encoded) - 1;
        if ric > max_value {
            if ric <= full {
                return None;
            }
            ric -= full;
        }
        if ric == 0 {
            return None;
        }
        u64::try_from(ric).ok()
    }

    /// A decoded field line: name, value, and the N bit.
    pub type Line = (Vec<u8>, Vec<u8>, bool);

    /// What a decoder makes of an encoded field section.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub enum Section {
        /// The fields, the Required Insert Count (non-zero means a
        /// Section Acknowledgment is due, 4.4.1), and the absolute
        /// indexes of the entries referenced.
        Fields(Vec<Line>, u64, BTreeSet<u64>),
        /// Required Insert Count above the Insert Count (2.2.1): the
        /// prefix as read, and the field lines to read later.
        Blocked { ric: u64, base: u64, body: Vec<u8> },
        /// A connection error (2.2.3, 3.1, 4.5.1.1, 4.5.1.2).
        Bad,
    }

    /// Sections 4.5.1 to 4.5.1.2: the prefix, then the field lines now or
    /// once the inserts arrive.
    pub fn section(table: &Table, bytes: &[u8]) -> Section {
        if bytes.len() > MAX_SECTION_BYTES {
            return Section::Bad;
        }
        let mut c = Cursor { bs: bytes, at: 0 };
        let Ok(encoded) = c.int(8) else {
            return Section::Bad;
        };
        let Some(ric) = decode_ric(encoded, table.max_entries(), table.inserted) else {
            return Section::Bad;
        };
        let Some(sign) = c.first().map(|b| b & 0x80 != 0) else {
            return Section::Bad;
        };
        let Ok(delta) = c.int(7) else {
            return Section::Bad;
        };
        // "An endpoint MUST treat a field block with a Sign bit of 1 as
        // invalid if the value of Required Insert Count is less than or
        // equal to the value of Delta Base."
        let base = if sign {
            if ric <= delta {
                return Section::Bad;
            }
            ric - delta - 1
        } else {
            match ric.checked_add(delta) {
                Some(b) => b,
                None => return Section::Bad,
            }
        };
        let body = bytes[c.at..].to_vec();
        if ric > table.inserted {
            return Section::Blocked { ric, base, body };
        }
        lines(table, ric, base, &body)
    }

    /// Sections 4.5.2 to 4.5.6: the field lines, every dynamic reference
    /// below the Required Insert Count and still in the table (2.2.3), and
    /// the Required Insert Count exactly one more than the largest index
    /// used (2.1.2, 2.2.1).
    pub fn lines(table: &Table, ric: u64, base: u64, body: &[u8]) -> Section {
        let mut c = Cursor { bs: body, at: 0 };
        let mut out: Vec<Line> = Vec::new();
        let mut largest: Option<u64> = None;
        let mut used = BTreeSet::new();
        let mut total = 0u64;
        let mut dynamic = |abs: Option<u64>, largest: &mut Option<u64>| {
            let abs = abs.filter(|&a| a < ric)?;
            let entry = table.get(abs)?;
            *largest = Some(largest.map_or(abs, |l| l.max(abs)));
            used.insert(abs);
            Some(entry.clone())
        };
        let relative = |i: u64| i.checked_add(1).and_then(|d| base.checked_sub(d));
        let post = |i: u64| base.checked_add(i);
        let static_ = |i: u64| STATIC.get(usize::try_from(i).ok()?).copied();
        while c.at < body.len() {
            let b0 = body[c.at];
            let mut read = |c: &mut Cursor, largest: &mut Option<u64>| -> Option<Line> {
                Some(if b0 & 0x80 != 0 {
                    // 4.5.2: '1T', a 6-bit index.
                    let i = c.int(6).ok()?;
                    let (n, v) = if b0 & 0x40 != 0 {
                        let (n, v) = static_(i)?;
                        (n.to_vec(), v.to_vec())
                    } else {
                        dynamic(relative(i), largest)?
                    };
                    (n, v, false)
                } else if b0 & 0x40 != 0 {
                    // 4.5.4: '01NT', a 4-bit index, a value.
                    let i = c.int(4).ok()?;
                    let value = octets(c.string(7).ok()?)?;
                    let name = if b0 & 0x10 != 0 {
                        static_(i)?.0.to_vec()
                    } else {
                        dynamic(relative(i), largest)?.0
                    };
                    (name, value, b0 & 0x20 != 0)
                } else if b0 & 0x20 != 0 {
                    // 4.5.6: '001NH', a name with a 3-bit length, a value.
                    let name = octets(c.string(3).ok()?)?;
                    let value = octets(c.string(7).ok()?)?;
                    (name, value, b0 & 0x10 != 0)
                } else if b0 & 0x10 != 0 {
                    // 4.5.3: '0001', a 4-bit post-base index.
                    let i = c.int(4).ok()?;
                    let (n, v) = dynamic(post(i), largest)?;
                    (n, v, false)
                } else {
                    // 4.5.5: '0000N', a 3-bit post-base index, a value.
                    let i = c.int(3).ok()?;
                    let value = octets(c.string(7).ok()?)?;
                    (dynamic(post(i), largest)?.0, value, b0 & 0x08 != 0)
                })
            };
            let Some(line) = read(&mut c, &mut largest) else {
                return Section::Bad;
            };
            total += size(&line.0, &line.1);
            if out.len() >= MAX_FIELDS || total > MAX_FIELD_SECTION_SIZE {
                return Section::Bad;
            }
            out.push(line);
        }
        if ric != largest.map_or(0, |l| l + 1) {
            return Section::Bad;
        }
        Section::Fields(out, ric, used)
    }

    /// The encoder's view of its peer (2.1.4, 4.4): the Known Received
    /// Count, the inserts it has sent, and its sections with dynamic
    /// references not yet acknowledged, in the order sent, with the
    /// entries each references.
    #[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
    pub struct Known {
        pub known: u64,
        pub sent: u64,
        pub outstanding: Vec<(u64, u64, BTreeSet<u64>)>,
    }

    impl Known {
        /// Section 2.1.1: an entry may be evicted once its insert is
        /// acknowledged and no unacknowledged section references it.
        pub fn evictable(&self, abs: u64) -> bool {
            abs < self.known && self.outstanding.iter().all(|(_, _, r)| !r.contains(&abs))
        }

        /// A decoder instruction, as sections 2.1.4 and 4.4 say. `Err` is a
        /// connection error.
        #[allow(clippy::result_unit_err)]
        pub fn apply(&mut self, ins: DecIns) -> Result<(), ()> {
            match ins {
                // 4.4.1: the earliest unacknowledged section with dynamic
                // references on the stream; none is an error. 2.1.4: the
                // Known Received Count rises to its Required Insert Count.
                DecIns::Ack(s) => {
                    let at = self.outstanding.iter().position(|o| o.0 == s).ok_or(())?;
                    let (_, ric, _) = self.outstanding.remove(at);
                    self.known = self.known.max(ric);
                }
                // 2.2.2.2: references on the stream are no longer
                // outstanding; "An encoder cannot infer from this
                // instruction that any updates to the dynamic table have
                // been received."
                DecIns::Cancel(s) => self.outstanding.retain(|o| o.0 != s),
                // 4.4.3: zero, or past what the encoder has sent, is an
                // error.
                DecIns::Increment(n) => {
                    if n == 0 || self.known.saturating_add(n) > self.sent {
                        return Err(());
                    }
                    self.known += n;
                }
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------
// The connection.

/// SETTINGS_QPACK_MAX_TABLE_CAPACITY the decoder sends: not a multiple of
/// 32, so MaxEntries is 6 and the Required Insert Count wraps every 12.
const ADVERTISED: u64 = 220;
/// SETTINGS_QPACK_BLOCKED_STREAMS the decoder sends.
const BLOCKED_STREAMS: usize = 2;
/// Request streams: client-initiated bidirectional stream IDs.
const STREAMS: [u64; 3] = [0, 4, 8];

/// Fields the encoder is asked to encode: static matches, static names,
/// and names of its own.
const FIELDS: [(&[u8], &[u8]); 8] = [
    (b":method", b"GET"),
    (b":path", b"/index.html"),
    (b"x-a", b""),
    (b"x-a", b"1"),
    (b"x-b", b"bb"),
    (b"content-type", b"text/plain"),
    (b"x-long-name", b"vvvvvvvvvvvvvvvvvvvv"),
    (b"cookie", b"k=v"),
];

const MAX_STEPS: usize = 256;
const MAX_INJECT: usize = 96;
const MAX_FIELDS_PER_SECTION: usize = 5;
const ROUNDS: usize = 4096;

/// One thing the environment does.
#[derive(Clone, Debug)]
pub enum Choice {
    /// The encoder sets its table capacity.
    SetCapacity(u64, u8),
    /// The encoder inserts one of [`FIELDS`].
    Insert(u8, u8),
    /// The encoder duplicates the entry with this absolute index.
    Duplicate(u64),
    /// The encoder encodes these fields (index into [`FIELDS`], and the
    /// never-indexed flag) on a request stream.
    Section(u8, Vec<(u8, bool)>, u8),
    /// The next `n` bytes of the encoder stream reach the decoder.
    DeliverEncoder(usize),
    /// The next field section on a request stream reaches the decoder.
    DeliverSection(u8),
    /// The decoder sends an Insert Count Increment for what it has.
    Increment,
    /// The decoder abandons a request stream.
    Cancel(u8),
    /// The next `n` bytes of the decoder stream reach the encoder.
    DeliverDecoder(usize),
    /// Bytes from the input join the encoder stream.
    InjectEncoder(Vec<u8>),
    /// Bytes from the input are a field section on a request stream.
    InjectSection(u8, Vec<u8>),
    /// Bytes from the input join the decoder stream.
    InjectDecoder(Vec<u8>),
    /// Required Insert Count arithmetic on numbers the input chooses.
    Arithmetic {
        ric: u64,
        encoded: u64,
        max_entries: u64,
        total: u64,
    },
}

pub struct State {
    steps: usize,
    // The encoder side.
    encoder: Encoder,
    from_decoder: Stream<Frames<DecoderInstruction>>,
    encoder_failed: bool,
    /// The encoder's table as the RFC builds it from its instructions.
    mirror: rfc::Table,
    /// The encoder's view of the decoder, from the decoder stream bytes
    /// it took.
    known: rfc::Known,
    // The decoder side.
    table: Table,
    from_encoder: Stream<Frames<EncoderInstruction>>,
    blocked: BlockedSections,
    decoder_failed: bool,
    /// The reference decoder: its table, blocked sections and the bytes
    /// it has not yet read.
    ref_table: rfc::Table,
    ref_blocked: Vec<(u64, u64, u64, Vec<u8>)>,
    ref_buffer: Vec<u8>,
    ref_dec_buffer: Vec<u8>,
    /// The decoder's feedback, applied as it is sent to an RFC encoder
    /// that knows the encoder's sections.
    feedback: rfc::Known,
    just_incremented: bool,
    // The streams.
    encoder_stream: VecDeque<u8>,
    decoder_stream: VecDeque<u8>,
    requests: BTreeMap<u64, VecDeque<Vec<u8>>>,
    closed: BTreeSet<u64>,
    /// Whether every byte on the encoder and request streams came from
    /// the encoder, and on the decoder stream from the decoder.
    clean_encoder: bool,
    clean_decoder: bool,
    /// The first broken property.
    broken: Option<Why>,
}

impl State {
    fn fail(&mut self, why: Why) {
        if self.broken.is_none() {
            self.broken = Some(why);
        }
    }
}

/// The QPACK specification.
pub struct Qpack;

fn style(s: u8) -> Style {
    Style {
        huffman: [Huffman::Shorter, Huffman::NotLonger, Huffman::Never][usize::from(s % 3)],
        never_index: true,
    }
}

fn field(i: u8, never_index: bool) -> Field {
    let (n, v) = FIELDS[usize::from(i) % FIELDS.len()];
    Field {
        name: n.to_vec(),
        value: v.to_vec(),
        never_index,
    }
}

fn line(f: &Field) -> rfc::Line {
    (f.name.clone(), f.value.clone(), f.never_index)
}

impl Qpack {
    /// The encoder sent `ins` as `bytes`.
    fn encoder_sent(&self, s: &mut State, ins: &EncoderInstruction, bytes: Vec<u8>) {
        let before = s.mirror.clone();
        let evicted =
            parse_whole(&bytes, rfc::encoder_instruction).and_then(|p| s.mirror.apply(&p));
        // RFC 9204 sections 3.2.2, 3.2.3 and 4.3: what the encoder sends is
        // one instruction, which a decoder with its table takes.
        // mutant: src/stdlib/protocols/qpack.rs:784 `max_capacity: max_capacity.min(MAX_TABLE_CAPACITY),` -> `max_capacity: max_capacity.min(MAX_TABLE_CAPACITY) + 32,`
        // input: seed-1
        let Some(evicted) = evicted else {
            s.fail(why!(
                "the encoder sends {ins:?} as {bytes:02x?}, which a decoder must refuse"
            ));
            return;
        };
        // RFC 9204 sections 2.1.1 and 3.2.2, QpackSync ReferencesRetained
        // and UnreceivedRetained: "The encoder MUST NOT cause a dynamic
        // table entry to be evicted unless that entry is evictable".
        // mutant: src/stdlib/protocols/qpack.rs:evict_limit `referenced.min(received)` -> `referenced`
        // input: seed-16
        if let Some(abs) = evicted.iter().find(|a| !s.known.evictable(**a)) {
            s.fail(why!(
                "the encoder's {ins:?} evicts entry {abs}, which is not evictable (known {}, outstanding {:?})",
                s.known.known, s.known.outstanding
            ));
        }
        // The encoder's own table is the one the RFC builds from what it
        // sent.
        // mutant: src/stdlib/protocols/qpack.rs:duplicate `let relative = self.table.insert_count() - 1 - index;` -> `let relative = self.table.insert_count() - index;`
        // input: seed-0
        if !same(&s.mirror, s.encoder.table()) {
            s.fail(why!(
                "the encoder's table is not what its instructions build: {:?} from {before:?}",
                ins
            ));
        }
        s.known.sent = s.mirror.inserted;
        s.feedback.sent = s.mirror.inserted;
        s.encoder_stream.extend(bytes);
    }

    /// The decoder's encoder stream: what arrived, read and applied one
    /// instruction at a time, by the code and by the reference, with the
    /// blocked sections each instruction releases.
    fn decoder_reads(&self, s: &mut State, bytes: &[u8]) {
        if s.decoder_failed {
            return;
        }
        let took = s.from_encoder.push(bytes);
        s.ref_buffer.extend_from_slice(&bytes[..took]);
        for _ in 0..ROUNDS {
            let code = match s.from_encoder.next() {
                None => None,
                Some(Ok(Ok(ins))) => Some(s.table.apply(ins).is_ok()),
                Some(_) => Some(false),
            };
            let reference = match rfc::encoder_instruction(&s.ref_buffer) {
                rfc::Read::Need => None,
                rfc::Read::Bad => Some(false),
                rfc::Read::Got(ins, n) => {
                    s.ref_buffer.drain(..n);
                    Some(s.ref_table.apply(&ins).is_some())
                }
            };
            // RFC 9204 sections 2.2.3, 3.1, 3.2.2, 3.2.3 and 4.3: the
            // decoder reads each instruction the reference reads, and
            // fails the connection exactly where the reference must.
            // mutant: src/stdlib/protocols/qpack.rs:899 `if check && capacity > self.max_capacity {` -> `if check && capacity >= self.max_capacity {`
            // input: seed-4
            if code != reference {
                s.fail(why!(
                    "the decoder's encoder stream: code {code:?}, RFC {reference:?}"
                ));
                return;
            }
            match code {
                None => break,
                Some(false) => {
                    s.decoder_failed = true;
                    return;
                }
                Some(true) => {
                    self.compare_tables(s);
                    self.release(s);
                    if s.decoder_failed {
                        return;
                    }
                }
            }
        }
    }

    /// RFC 9204 section 3.2: the decoder's table is the reference's.
    fn compare_tables(&self, s: &mut State) {
        // mutant: src/stdlib/protocols/qpack.rs:931 `self.evict_to(self.capacity.saturating_sub(size));` -> `self.evict_to(0);`
        // input: seed-4
        if !same(&s.ref_table, &s.table) {
            s.fail(why!(
                "the decoder's table {:?} is not the RFC's {:?}",
                s.table.snapshot(),
                s.ref_table
            ));
        }
    }

    /// Blocked sections the Insert Count now reaches (2.2.1), oldest
    /// first, by the code and by the reference.
    fn release(&self, s: &mut State) {
        for _ in 0..ROUNDS {
            let code = s.blocked.next_ready(&s.table);
            let at = s
                .ref_blocked
                .iter()
                .position(|b| b.1 <= s.ref_table.inserted);
            let ref_stream = at.map(|at| s.ref_blocked[at].0);
            // RFC 9204 section 2.2.1: "A stream becomes unblocked when the
            // Insert Count becomes greater than or equal to the Required
            // Insert Count for all encoded field sections the decoder has
            // started reading from the stream", and not before.
            // mutant: src/stdlib/protocols/qpack.rs:next_ready `first && s.required_insert_count() <= table.insert_count()` -> `first && s.required_insert_count() < table.insert_count()`
            // input: seed-2
            if code.as_ref().map(|c| c.0) != ref_stream {
                s.fail(why!(
                    "the code unblocks stream {:?}, the RFC {ref_stream:?}",
                    code.map(|c| c.0)
                ));
                return;
            }
            let (Some((stream, result)), Some(at)) = (code, at) else {
                return;
            };
            let (_, ric, base, body) = s.ref_blocked.remove(at);
            let reference = rfc::lines(&s.ref_table, ric, base, &body);
            self.decoded(s, stream, result.ok(), reference);
        }
    }

    /// A section the decoder decoded or refused, against the reference.
    fn decoded(
        &self,
        s: &mut State,
        stream: u64,
        code: Option<SectionResult>,
        reference: rfc::Section,
    ) {
        match (code, reference) {
            (Some(SectionResult::Fields { fields, ack }), rfc::Section::Fields(lines, ric, _)) => {
                // RFC 9204 sections 4.5.2 to 4.5.6: the fields the RFC
                // reads, in order.
                let got: Vec<rfc::Line> = fields.iter().map(line).collect();
                // mutant: src/stdlib/protocols/qpack.rs:1499 `=> Field::new(static_(index)?.0, static_(index)?.1),` -> `=> Field::new(static_(index)?.0, static_(index)?.0),`
                // input: seed-7
                if got != lines {
                    s.fail(why!(
                        "a decoded section's fields differ from the RFC's: stream {stream} reads {got:?}, the RFC {lines:?}"
                    ));
                }
                // Section 4.4.1: a Section Acknowledgment after a section
                // whose Required Insert Count is not zero, and only then.
                let want = (ric != 0).then_some(DecoderInstruction::SectionAck(stream));
                // mutant: src/stdlib/protocols/qpack.rs:section_fields `let ack = (prefix.required_insert_count != 0)` -> `let ack = (prefix.required_insert_count != 1)`
                // input: seed-7
                if ack != want {
                    s.fail(why!(
                        "a Section Acknowledgment differs from the RFC's: stream {stream} sends {ack:?}, the RFC {want:?}"
                    ));
                }
                if let Some(a) = ack {
                    self.decoder_sends(s, a);
                }
            }
            (None, rfc::Section::Bad) => s.decoder_failed = true,
            // mutant: src/stdlib/protocols/qpack.rs:decode_fields `if required != largest.map_or(0, |l| l + 1) {` -> `if required < largest.map_or(0, |l| l + 1) {`
            // input: seed-4
            (code, reference) => s.fail(why!(
                "a section is taken or refused unlike the RFC: stream {stream}, code {:?}, RFC {reference:?}",
                code.map(|c| matches!(c, SectionResult::Blocked(_)))
            )),
        }
    }

    /// The decoder writes `ins` on the decoder stream.
    fn decoder_sends(&self, s: &mut State, ins: DecoderInstruction) {
        // An instruction the decoder cannot write is no bytes, which is no
        // instruction.
        let bytes = ins.to_bytes().unwrap_or_default();
        let parsed = parse_whole(&bytes, rfc::decoder_instruction);
        let valid = match parsed {
            Some(p) => !s.clean_encoder || s.feedback.apply(p).is_ok(),
            None => false,
        };
        // RFC 9204 sections 4.4.1 to 4.4.3, QpackFeedback: the decoder
        // writes one decoder instruction, which, while every section and
        // insert came from the encoder, that encoder takes.
        // mutant: src/stdlib/protocols/qpack.rs:take_increment `let increment = count.saturating_sub(self.reported.get());` -> `let increment = count.saturating_sub(self.reported.get()) + 1;`
        // input: seed-0
        if !valid {
            s.fail(why!(
                "the decoder sends {ins:?} as {bytes:02x?}, which its encoder must refuse"
            ));
        }
        s.decoder_stream.extend(bytes);
    }

    /// A field section arrives on `stream`.
    fn section_arrives(&self, s: &mut State, stream: u64, bytes: Vec<u8>) {
        let code = qpack::decode_section(&s.table, stream, &bytes);
        let reference = rfc::section(&s.ref_table, &bytes);
        let code_blocks = matches!(code, Ok(SectionResult::Blocked(_)));
        let ref_blocks = matches!(reference, rfc::Section::Blocked { .. });
        // RFC 9204 section 2.2.1: a section blocks exactly when its
        // Required Insert Count is above the decoder's Insert Count.
        // mutant: src/stdlib/protocols/qpack.rs:decode_section_with_limit `if prefix.required_insert_count > table.insert_count() {` -> `if prefix.required_insert_count >= table.insert_count() {`
        // input: seed-0
        if code_blocks != ref_blocks {
            s.fail(why!(
                "a section blocks unlike the RFC: stream {stream}, the code {code_blocks}, the RFC {ref_blocks}"
            ));
            return;
        }
        match (code, reference) {
            (Ok(SectionResult::Blocked(b)), rfc::Section::Blocked { ric, base, body }) => {
                let streams: BTreeSet<u64> = s.ref_blocked.iter().map(|b| b.0).collect();
                let code_takes = s.blocked.push(b).is_ok();
                let ref_takes = streams.contains(&stream) || streams.len() < BLOCKED_STREAMS;
                // RFC 9204 section 2.1.2: a decoder takes blocked streams up
                // to SETTINGS_QPACK_BLOCKED_STREAMS, and "If a decoder
                // encounters more blocked streams than it promised to
                // support, it MUST treat this as a connection error".
                // mutant: src/stdlib/protocols/qpack.rs:2547 `max_streams: max_streams.min(MAX_BLOCKED_STREAMS),` -> `max_streams: max_streams.min(MAX_BLOCKED_STREAMS) - 1,`
                // input: seed-2
                if code_takes != ref_takes {
                    s.fail(why!(
                        "the blocked-stream limit is kept unlike the RFC: stream {stream} with {} blocked, code takes it {code_takes}, the RFC {ref_takes}",
                        streams.len()
                    ));
                } else if code_takes {
                    s.ref_blocked.push((stream, ric, base, body));
                } else {
                    s.decoder_failed = true;
                }
            }
            (code, reference) => self.decoded(s, stream, code.ok(), reference),
        }
    }

    /// The encoder's decoder stream: what arrived, read and applied one
    /// instruction at a time, by the code and by the reference.
    fn encoder_reads(&self, s: &mut State, bytes: &[u8]) {
        if s.encoder_failed {
            return;
        }
        let took = s.from_decoder.push(bytes);
        s.ref_dec_buffer.extend_from_slice(&bytes[..took]);
        for _ in 0..ROUNDS {
            let code = match s.from_decoder.next() {
                None => None,
                Some(Ok(Ok(ins))) => Some(s.encoder.apply_instruction(ins).is_ok()),
                Some(_) => Some(false),
            };
            let reference = match rfc::decoder_instruction(&s.ref_dec_buffer) {
                rfc::Read::Need => None,
                rfc::Read::Bad => Some(false),
                rfc::Read::Got(ins, n) => {
                    s.ref_dec_buffer.drain(..n);
                    Some(s.known.apply(ins).is_ok())
                }
            };
            // RFC 9204 sections 2.1.4, 4.4.1 and 4.4.3, QpackSync
            // KnownBound, AcknowledgmentsOrdered and
            // CancellationPreservesCount: the encoder reads each decoder
            // instruction as the RFC does, fails where it must, and keeps
            // the same Known Received Count.
            // mutant: src/stdlib/protocols/qpack.rs:Encoder::apply `let exceeds = k > self.table.insert_count();` -> `let exceeds = k > self.table.insert_count() + 1;`
            // input: seed-13
            if code != reference {
                s.fail(why!(
                    "the encoder's decoder stream: code {code:?}, RFC {reference:?}"
                ));
                return;
            }
            match code {
                None => break,
                Some(false) => {
                    s.encoder_failed = true;
                    return;
                }
                Some(true) => {
                    // mutant: src/stdlib/protocols/qpack.rs:1988 `self.known_received = self.known_received.max(o.required);` -> `self.known_received = o.required;`
                    // input: seed-0
                    if s.encoder.known_received_count() != s.known.known {
                        s.fail(why!(
                            "the encoder's Known Received Count is {}, the RFC's {}",
                            s.encoder.known_received_count(),
                            s.known.known
                        ));
                        return;
                    }
                }
            }
        }
    }
}

/// The RFC's table and the code's hold the same entries, size, capacity
/// and insert count.
fn same(r: &rfc::Table, t: &Table) -> bool {
    let snap = t.snapshot();
    snap.entries.iter().eq(r.entries.iter())
        && snap.size == r.size
        && snap.capacity == r.capacity
        && snap.inserted == r.inserted
}

/// `bytes` as exactly one value of `read`.
fn parse_whole<T>(bytes: &[u8], read: fn(&[u8]) -> rfc::Read<T>) -> Option<T> {
    match read(bytes) {
        rfc::Read::Got(v, n) if n == bytes.len() => Some(v),
        _ => None,
    }
}

/// The encoder stream, the decoder stream, and each request stream's
/// sections, as bytes in flight.
type Streams = (Vec<u8>, Vec<u8>, Vec<(u64, Vec<Vec<u8>>)>);

/// Everything the explorer tells states apart by.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    encoder: qpack::EncoderSnapshot,
    table: qpack::TableSnapshot,
    blocked: qpack::BlockedSectionsState,
    failed: (bool, bool),
    mirror: rfc::Table,
    known: rfc::Known,
    ref_table: rfc::Table,
    buffers: (Vec<u8>, Vec<u8>),
    streams: Streams,
    closed: Vec<u64>,
    clean: (bool, bool),
    broken: bool,
}

impl Spec for Qpack {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        State {
            steps: 0,
            encoder: Encoder::new(ADVERTISED, qpack::MAX_FIELD_SECTION_SIZE),
            from_decoder: Stream::new(Frames::new()),
            encoder_failed: false,
            mirror: rfc::Table::new(ADVERTISED),
            known: rfc::Known::default(),
            table: Table::new(ADVERTISED),
            from_encoder: Stream::new(Frames::new()),
            blocked: BlockedSections::new(BLOCKED_STREAMS),
            decoder_failed: false,
            ref_table: rfc::Table::new(ADVERTISED),
            ref_blocked: Vec::new(),
            ref_buffer: Vec::new(),
            ref_dec_buffer: Vec::new(),
            feedback: rfc::Known::default(),
            just_incremented: false,
            encoder_stream: VecDeque::new(),
            decoder_stream: VecDeque::new(),
            requests: STREAMS.iter().map(|&s| (s, VecDeque::new())).collect(),
            closed: BTreeSet::new(),
            clean_encoder: true,
            clean_decoder: true,
            broken: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.broken.is_some() {
            return;
        }
        out.push(Choice::SetCapacity(ADVERTISED, 0));
        out.push(Choice::SetCapacity(40, 0));
        out.push(Choice::Insert(3, 0));
        out.push(Choice::Insert(4, 2));
        out.push(Choice::Duplicate(0));
        out.push(Choice::Section(0, vec![(0, false), (3, false)], 0));
        out.push(Choice::Section(1, vec![(4, false), (7, true)], 1));
        if !state.encoder_stream.is_empty() {
            out.push(Choice::DeliverEncoder(1));
            out.push(Choice::DeliverEncoder(usize::MAX));
        }
        for (i, stream) in STREAMS.iter().enumerate().take(2) {
            if !state.requests[stream].is_empty() {
                out.push(Choice::DeliverSection(i as u8));
            }
        }
        out.push(Choice::Increment);
        out.push(Choice::Cancel(0));
        if !state.decoder_stream.is_empty() {
            out.push(Choice::DeliverDecoder(usize::MAX));
        }
        // A section that needs one insert more than there are.
        out.push(Choice::InjectSection(1, vec![0x02, 0x00, 0x80]));
        out.push(Choice::InjectDecoder(vec![0x01]));
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() || state.steps >= MAX_STEPS {
            return None;
        }
        Some(match input.u8() % 13 {
            0 => Choice::SetCapacity(u64::from(input.u16()) % (2 * ADVERTISED + 2), input.u8()),
            1 => Choice::Insert(input.u8(), input.u8()),
            2 => Choice::Duplicate(u64::from(input.u8())),
            3 => {
                let stream = input.u8();
                let n = usize::from(input.u8()) % (MAX_FIELDS_PER_SECTION + 1);
                let fields = (0..n)
                    .map(|_| {
                        let b = input.u8();
                        (b >> 1, b & 1 == 1)
                    })
                    .collect();
                Choice::Section(stream, fields, input.u8())
            }
            4 => Choice::DeliverEncoder(usize::from(input.u16()).max(1)),
            5 => Choice::DeliverSection(input.u8()),
            6 => Choice::Increment,
            7 => Choice::Cancel(input.u8()),
            8 => Choice::DeliverDecoder(usize::from(input.u16()).max(1)),
            9 => Choice::InjectEncoder(input.bytes(MAX_INJECT).to_vec()),
            10 => Choice::InjectSection(input.u8(), input.bytes(MAX_INJECT).to_vec()),
            11 => Choice::InjectDecoder(input.bytes(MAX_INJECT).to_vec()),
            _ => Choice::Arithmetic {
                ric: input.u64() % (1 << 62),
                encoded: input.u64() % (1 << 62),
                max_entries: input.u64() % ((1 << 62) / 32),
                total: input.u64() % (1 << 62),
            },
        })
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        s.steps += 1;
        s.just_incremented = false;
        let stream_of = |i: u8| STREAMS[usize::from(i) % STREAMS.len()];
        match choice {
            Choice::SetCapacity(c, st) if !s.encoder_failed => {
                if let Ok(ins) = s.encoder.set_capacity(c) {
                    let bytes = written(&ins, style(st));
                    self.encoder_sent(s, &ins, bytes);
                }
            }
            Choice::Insert(f, st) if !s.encoder_failed => {
                let f = field(f, false);
                if let Ok((abs, ins)) = s.encoder.insert(&f.name, &f.value) {
                    let bytes = written(&ins, style(st));
                    self.encoder_sent(s, &ins, bytes);
                    let newest = s.mirror.get(abs).cloned();
                    // The entry the encoder says it inserted is the one
                    // the RFC inserts.
                    // mutant: src/stdlib/protocols/qpack.rs:1804 `Ok((abs, ins))` -> `Ok((abs + 1, ins))`
                    // input: seed-0
                    if newest != Some((f.name.clone(), f.value.clone()))
                        || abs + 1 != s.mirror.inserted
                    {
                        s.fail(why!(
                            "the encoder inserts {f:?} at {abs}, the RFC table has {newest:?}"
                        ));
                    }
                }
            }
            Choice::Duplicate(abs) if !s.encoder_failed => {
                let source = s.mirror.get(abs).cloned();
                if let Ok((copy, ins)) = s.encoder.duplicate(abs) {
                    let bytes = written(&ins, style(0));
                    self.encoder_sent(s, &ins, bytes);
                    // Section 4.3.4: a Duplicate inserts a copy of the
                    // entry.
                    // mutant: src/stdlib/protocols/qpack.rs:duplicate `Ok((abs, EncoderInstruction::Duplicate(relative)))` -> `Ok((abs + 1, EncoderInstruction::Duplicate(relative)))`
                    // input: seed-0
                    if s.mirror.get(copy).cloned() != source || source.is_none() {
                        s.fail(why!("the duplicate of {abs} at {copy} is not a copy of it"));
                    }
                }
            }
            Choice::Section(i, lines, st) if !s.encoder_failed => {
                let stream = stream_of(i);
                if s.closed.contains(&stream) {
                    return;
                }
                let fields: Vec<Field> = lines.iter().map(|&(f, n)| field(f, n)).collect();
                let Ok(section) = s.encoder.section(stream, &fields) else {
                    return;
                };
                // A section the encoder cannot write is no bytes, which no
                // decoder reads as the fields.
                let mut bytes = Vec::new();
                if section.write_styled(style(st), &mut bytes).is_err() {
                    bytes.clear();
                }
                // The section as a decoder with the encoder's own table
                // reads it.
                let want: Vec<rfc::Line> = fields.iter().map(line).collect();
                let read = rfc::section(&s.mirror, &bytes);
                // RFC 9204 section 2.1, QpackSync's round trip: a decoder
                // with the encoder's table reads the section as the fields
                // the encoder was given, in order ("QPACK preserves the
                // ordering of field lines"), never-indexed ones marked so.
                // mutant: src/stdlib/protocols/qpack.rs:1924 `index: required - 1 - a,` -> `index: required - a,`
                // input: seed-0
                if !matches!(&read, rfc::Section::Fields(got, _, _) if *got == want) {
                    s.fail(why!("the encoder's section for {want:?} reads as {read:?}"));
                    return;
                }
                let rfc::Section::Fields(_, ric, refs) = read else {
                    return;
                };
                // RFC 9204 section 2.1.2, QpackSync NoBlocking: "An encoder
                // MUST limit the number of streams that could become
                // blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS
                // at all times." The encoder is not told that setting, so
                // it keeps it for every peer, 0 included: no section needs
                // an insert the decoder has not acknowledged.
                // mutant: src/stdlib/protocols/qpack.rs:1868 `let acknowledged = absolute < self.known_received;` -> `let acknowledged = absolute <= self.known_received;`
                // input: seed-0
                if ric > s.known.known {
                    s.fail(why!(
                        "the encoder's section needs {ric} inserts; the decoder has acknowledged {}",
                        s.known.known
                    ));
                }
                if ric > 0 {
                    s.known.outstanding.push((stream, ric, refs.clone()));
                    s.feedback.outstanding.push((stream, ric, refs));
                }
                s.requests
                    .get_mut(&stream)
                    .expect("a stream")
                    .push_back(bytes);
            }
            Choice::DeliverEncoder(n) => {
                let n = n.min(s.encoder_stream.len());
                let bytes: Vec<u8> = s.encoder_stream.drain(..n).collect();
                self.decoder_reads(s, &bytes);
            }
            Choice::DeliverSection(i) => {
                let stream = stream_of(i);
                // A blocked stream is not read further (2.2.1).
                if s.decoder_failed || s.ref_blocked.iter().any(|b| b.0 == stream) {
                    return;
                }
                if let Some(bytes) = s.requests.get_mut(&stream).and_then(VecDeque::pop_front) {
                    self.section_arrives(s, stream, bytes);
                }
            }
            Choice::Increment if !s.decoder_failed => {
                if let Some(ins) = s.table.take_increment() {
                    self.decoder_sends(s, ins);
                }
                s.just_incremented = true;
            }
            Choice::Cancel(i) if !s.decoder_failed => {
                let stream = stream_of(i);
                let ins = s.blocked.cancel(&s.table, stream);
                s.ref_blocked.retain(|b| b.0 != stream);
                s.requests.get_mut(&stream).expect("a stream").clear();
                s.closed.insert(stream);
                // Section 4.4.2: a decoder with a maximum capacity sends a
                // Stream Cancellation for the stream.
                // mutant: src/stdlib/protocols/qpack.rs:cancel `(table.max_capacity() > 0).then_some` -> `(table.max_capacity() > 1000).then_some`
                // input: seed-3
                if ins != Some(DecoderInstruction::StreamCancel(stream)) {
                    s.fail(why!(
                        "the decoder abandons stream {stream} and sends {ins:?}"
                    ));
                }
                if let Some(ins) = ins {
                    self.decoder_sends(s, ins);
                }
            }
            Choice::DeliverDecoder(n) => {
                let n = n.min(s.decoder_stream.len());
                let bytes: Vec<u8> = s.decoder_stream.drain(..n).collect();
                self.encoder_reads(s, &bytes);
            }
            Choice::InjectEncoder(bytes) => {
                s.clean_encoder = false;
                s.encoder_stream.extend(bytes);
            }
            Choice::InjectSection(i, bytes) => {
                let stream = stream_of(i);
                s.clean_encoder = false;
                s.requests
                    .get_mut(&stream)
                    .expect("a stream")
                    .push_back(bytes);
            }
            Choice::InjectDecoder(bytes) => {
                s.clean_decoder = false;
                s.decoder_stream.extend(bytes);
            }
            Choice::Arithmetic {
                ric,
                encoded,
                max_entries,
                total,
            } => {
                // RFC 9204 section 4.5.1.1: the code's encoding and
                // decoding are the RFC's.
                let code = qpack::encode_insert_count(ric, max_entries);
                let want = (ric == 0 || max_entries > 0).then(|| rfc::encode_ric(ric, max_entries));
                // mutant: src/stdlib/protocols/qpack.rs:encode_insert_count `Some(required % full + 1)` -> `Some(required % full)`
                // input: seed-18
                if code != want {
                    s.fail(why!("Required Insert Count {ric}, MaxEntries {max_entries}: encoded {code:?}, the RFC {want:?}"));
                }
                let code = qpack::decode_insert_count(encoded, max_entries, total).ok();
                let want = rfc::decode_ric(encoded, max_entries, total);
                // mutant: src/stdlib/protocols/qpack.rs:decode_insert_count `let max_wrapped = max_value / full * full;` -> `let max_wrapped = max_value / full * full + full;`
                // input: seed-18
                if code != want {
                    s.fail(why!("EncodedInsertCount {encoded}, MaxEntries {max_entries}, {total} inserts: decoded {code:?}, the RFC {want:?}"));
                }
            }
            _ => {}
        }
    }

    fn check(&self, s: &State) -> Result<(), Why> {
        // RFC 9204 sections 3.2.1 to 3.2.3: the size is at most the
        // capacity, and the capacity at most the maximum.
        for (side, t) in [("decoder", &s.table), ("encoder", s.encoder.table())] {
            // mutant: src/stdlib/protocols/qpack.rs:903 `self.evict_to(capacity);` -> `let _ = capacity;`
            // input: seed-4
            if t.size() > t.capacity() || t.capacity() > t.max_capacity() {
                return Err(why!(
                    "a dynamic table outgrows its capacity or maximum: the {side}'s holds {} in {} of {}",
                    t.size(),
                    t.capacity(),
                    t.max_capacity()
                ));
            }
        }
        // Section 2.1.2: no more blocked streams than promised.
        let blocked: BTreeSet<u64> = s
            .blocked
            .state()
            .sections
            .iter()
            .map(|b| b.stream)
            .collect();
        // mutant: src/stdlib/protocols/qpack.rs:2547 `max_streams: max_streams.min(MAX_BLOCKED_STREAMS),` -> `max_streams: max_streams.min(MAX_BLOCKED_STREAMS) + 1,`
        // input: seed-2
        if blocked.len() > BLOCKED_STREAMS {
            return Err(why!(
                "more streams blocked than allowed: {} of {BLOCKED_STREAMS}",
                blocked.len()
            ));
        }
        if s.clean_encoder {
            // QpackFeedback KnownBound: the feedback never acknowledges an
            // insert the decoder does not have (4.4.3: "The decoder should
            // send an Increment value that increases the Known Received
            // Count to the total number of dynamic table insertions and
            // duplications processed so far").
            // mutant: src/stdlib/protocols/qpack.rs:take_increment `let increment = count.saturating_sub(self.reported.get());` -> `let increment = count.saturating_sub(self.reported.get()) + 1;`
            // input: seed-17
            if s.feedback.known > s.table.insert_count() {
                return Err(why!(
                    "the decoder's feedback acknowledges {} inserts; it has {}",
                    s.feedback.known,
                    s.table.insert_count()
                ));
            }
            // QpackFeedback FeedbackAccounts: after an Insert Count
            // Increment it accounts for every insert.
            // mutant: src/stdlib/protocols/qpack.rs:take_increment `let increment = count.saturating_sub(self.reported.get());` -> `let increment = count.saturating_sub(self.reported.get() + 1);`
            // input: seed-0
            if s.just_incremented && s.feedback.known != s.table.insert_count() {
                return Err(why!(
                    "after an Insert Count Increment the decoder's feedback acknowledges {} of {} inserts",
                    s.feedback.known,
                    s.table.insert_count()
                ));
            }
        }
        // A `&'static str` in the proved build, a `String` with reasons.
        #[allow(clippy::clone_on_copy)]
        s.broken.clone().map_or(Ok(()), Err)
    }

    /// QPACK has no timers: every step is the environment acting, and a
    /// cycle of steps (an insert the encoder may refuse for want of
    /// evictable room, a capacity set back and forth) is the
    /// environment's choice, not the code standing still. So the clock
    /// is the number of steps, and the explorer's check that time moves
    /// is not a property here; the properties are [`Spec::check`]'s.
    fn clock(&self, s: &State) -> u64 {
        s.steps as u64
    }

    fn key(&self, s: &State) -> Key {
        Key {
            encoder: s.encoder.snapshot(),
            table: s.table.snapshot(),
            blocked: s.blocked.state(),
            failed: (s.encoder_failed, s.decoder_failed),
            mirror: s.mirror.clone(),
            known: s.known.clone(),
            ref_table: s.ref_table.clone(),
            buffers: (s.ref_buffer.clone(), s.ref_dec_buffer.clone()),
            streams: (
                s.encoder_stream.iter().copied().collect(),
                s.decoder_stream.iter().copied().collect(),
                s.requests
                    .iter()
                    .map(|(k, v)| (*k, v.iter().cloned().collect()))
                    .collect(),
            ),
            closed: s.closed.iter().copied().collect(),
            clean: (s.clean_encoder, s.clean_decoder),
            broken: s.broken.is_some(),
        }
    }
}

/// An encoder instruction as written in `style`; no bytes if it cannot be.
fn written(ins: &EncoderInstruction, style: Style) -> Vec<u8> {
    let mut out = Vec::new();
    if ins.write_styled(style, &mut out).is_err() {
        out.clear();
    }
    out
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Qpack, data);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = Vec::new();
    let mut s = Seed::new();
    let cap = |s: &mut Seed, c: u16| {
        s.u8(0).u16(c).u8(0);
    };
    let insert = |s: &mut Seed, f: u8, st: u8| {
        s.u8(1).u8(f).u8(st);
    };
    let section = |s: &mut Seed, stream: u8, fields: &[(u8, bool)], st: u8| {
        s.u8(3).u8(stream).u8(fields.len() as u8);
        for &(f, n) in fields {
            s.u8(f << 1 | u8::from(n));
        }
        s.u8(st);
    };
    let deliver_all = |s: &mut Seed| {
        s.u8(4).u16(u16::MAX);
    };
    let to_encoder = |s: &mut Seed| {
        s.u8(8).u16(u16::MAX);
    };
    let deliver_section = |s: &mut Seed, stream: u8| {
        s.u8(5).u8(stream);
    };

    // 0: capacity, inserts, acknowledgment by increment, sections that
    // use the table, decoded and acknowledged, then a section after.
    cap(&mut s, 220);
    insert(&mut s, 3, 0);
    insert(&mut s, 4, 1);
    insert(&mut s, 6, 2);
    deliver_all(&mut s);
    s.u8(6);
    to_encoder(&mut s);
    section(
        &mut s,
        0,
        &[(0, false), (3, false), (4, false), (7, true), (2, false)],
        0,
    );
    section(&mut s, 1, &[(6, false), (5, false)], 2);
    deliver_section(&mut s, 0);
    deliver_section(&mut s, 1);
    to_encoder(&mut s);
    insert(&mut s, 2, 0);
    insert(&mut s, 7, 0);
    s.u8(2).u8(1);
    section(&mut s, 2, &[(2, false), (3, false)], 0);
    deliver_all(&mut s);
    s.u8(6);
    to_encoder(&mut s);
    section(&mut s, 2, &[(3, false), (2, false)], 1);
    deliver_section(&mut s, 2);
    to_encoder(&mut s);
    seeds.push(s.take());

    // 1: a capacity above the maximum, which the encoder must not send;
    // inserts past the capacity, so the oldest are evicted once they are
    // acknowledged and unreferenced; a capacity cut; bytes one at a time;
    // many inserts so the Required Insert Count wraps.
    cap(&mut s, 240);
    cap(&mut s, 220);
    for i in 0..14u8 {
        insert(&mut s, 2 + i % 6, i);
        s.u8(4).u16(1).u8(4).u16(3);
        deliver_all(&mut s);
        s.u8(6);
        to_encoder(&mut s);
        section(&mut s, i % 3, &[(2 + i % 6, false), (0, false)], i);
        deliver_section(&mut s, i % 3);
        to_encoder(&mut s);
    }
    cap(&mut s, 40);
    cap(&mut s, 0);
    deliver_all(&mut s);
    seeds.push(s.take());

    // 2: a section that blocks, then the insert it needs; the third
    // blocked stream is a connection error.
    cap(&mut s, 220);
    deliver_all(&mut s);
    s.u8(10).u8(0).bytes(&[0x02, 0x00, 0x80]);
    deliver_section(&mut s, 0);
    s.u8(10).u8(1).bytes(&[0x02, 0x00, 0x80, 0xd1]);
    deliver_section(&mut s, 1);
    insert(&mut s, 3, 0);
    deliver_all(&mut s);
    to_encoder(&mut s);
    s.u8(10).u8(2).bytes(&[0x03, 0x00, 0x80]);
    s.u8(10).u8(0).bytes(&[0x04, 0x00, 0x80]);
    deliver_section(&mut s, 2);
    deliver_section(&mut s, 0);
    s.u8(10).u8(1).bytes(&[0x05, 0x00, 0x80]);
    deliver_section(&mut s, 1);
    seeds.push(s.take());

    // 3: a stream abandoned while blocked; feedback for it.
    cap(&mut s, 220);
    deliver_all(&mut s);
    s.u8(10).u8(1).bytes(&[0x02, 0x00, 0x80]);
    deliver_section(&mut s, 1);
    s.u8(7).u8(1);
    to_encoder(&mut s);
    seeds.push(s.take());

    // 4: encoder stream bytes from the input: a good insert, a bad
    // capacity, a reference to an entry that is not there.
    s.u8(9)
        .bytes(&[0x3f, 0xbd, 0x01, 0x43, b'x', b'-', b'z', 0x01, b'q']);
    deliver_all(&mut s);
    s.u8(9).bytes(&[0x00]);
    deliver_all(&mut s);
    s.u8(9).bytes(&[0x3f, 0x09, 0x00]);
    deliver_all(&mut s);
    // A section that asks for one insert and uses none.
    s.u8(10).u8(0).bytes(&[0x02, 0x00, 0xd1]);
    deliver_section(&mut s, 0);
    seeds.push(s.take());
    s.u8(9).bytes(&[0x3f, 0xbe, 0x01]);
    deliver_all(&mut s);
    seeds.push(s.take());
    s.u8(9).bytes(&[
        0x3f,
        0xbd,
        0x01,
        0xc0 | 17,
        0x02,
        b'h',
        b'i',
        0x80,
        0x01,
        b'v',
        0x05,
    ]);
    deliver_all(&mut s);
    seeds.push(s.take());

    // 7: field sections from the input, against an empty table: static
    // references, a bad static index, literals, Huffman, a dynamic
    // reference with no entries, a negative Base.
    for bytes in [
        &[
            0x00, 0x00, 0xd1, 0x51, 0x0b, b'/', b'i', b'n', b'd', b'e', b'x', b'.', b'h', b't',
            b'm', b'l',
        ][..],
        &[0x00, 0x00, 0xff, 0x64][..],
        &[0x00, 0x00, 0x23, b'a', b'b', b'c', 0x82, 0xe3, 0xff][..],
        &[0x00, 0x00, 0x80][..],
        &[0x01, 0x81, 0x10][..],
        &[0x00, 0x00, 0x2a, 0x63, 0x01, b'v'][..],
    ] {
        s.u8(10).u8(0).bytes(bytes);
        deliver_section(&mut s, 0);
        seeds.push(s.take());
    }

    // 13: decoder stream bytes from the input: an increment one past the
    // inserts, an acknowledgment of nothing, a zero increment, a cancel.
    cap(&mut s, 220);
    insert(&mut s, 3, 0);
    s.u8(11).bytes(&[0x40, 0x01]);
    to_encoder(&mut s);
    s.u8(11).bytes(&[0x01]);
    to_encoder(&mut s);
    seeds.push(s.take());
    s.u8(11).bytes(&[0x84]);
    to_encoder(&mut s);
    seeds.push(s.take());
    s.u8(11).bytes(&[0x00]);
    to_encoder(&mut s);
    seeds.push(s.take());

    // 16: inserts with none acknowledged, past the capacity: the encoder
    // must not evict them. Then one of two inserts reaches the decoder
    // before it sends an increment.
    cap(&mut s, 220);
    for f in [6, 6, 6, 6] {
        insert(&mut s, f, 0);
    }
    seeds.push(s.take());
    cap(&mut s, 220);
    insert(&mut s, 3, 0);
    insert(&mut s, 4, 0);
    s.u8(4).u16(5);
    s.u8(6);
    seeds.push(s.take());

    // 18: Required Insert Count arithmetic.
    for (ric, enc, me, total) in [
        (9u64, 4u64, 3u64, 10u64),
        (0, 0, 0, 0),
        (12, 13, 6, 7),
        (1 << 40, 7, 1 << 30, (1 << 40) - 5),
    ] {
        s.u8(12).u64(ric).u64(enc).u64(me).u64(total);
    }
    seeds.push(s.take());
    seeds
}

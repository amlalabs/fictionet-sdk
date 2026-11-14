//! HPACK (RFC 7541): integers (section 5.1), string literals (5.2), the
//! Huffman code (Appendix B), header blocks (section 6) and the dynamic
//! table (sections 2.3, 4.1 to 4.4).
//!
//! The specification is `rfc`, below, written from the RFC: its integer
//! pseudo-code, Appendix A's static table and Appendix B's codes (copied
//! from `verification/hpack-grpc/lean/Hpack/Table.lean` and
//! `Huffman.lean`, which take them from the RFC text), and a block decoder
//! that follows section 6 with a dynamic table that follows section 4. The
//! limits RFC 7541 leaves to an implementation (sections 5.1 and 5.2: the
//! largest integer and string it accepts) are the ones the code documents:
//! integers below 2^64 in at most `prefix_int::MAX_BYTES` bytes, strings of
//! at most `hpack::MAX_STRING` octets coded and decoded, blocks of at most
//! `hpack::MAX_BLOCK` bytes, and a settings limit capped at
//! `hpack::MAX_TABLE`.
//!
//! The properties are the Lean theorems of `verification/hpack-grpc`:
//! `decode_encode`, `decode_complete` and `decode_truncated` for integers,
//! `readStr_write` for strings, `decode_encode_huffman` and `decode_exact`
//! for the Huffman code, `block_round_trip` (an encoder's block decodes to
//! the fields it was given, and the two tables stay in step) and
//! `decode_state` (the table never holds more than its maximum), and the
//! TLA+ model `HpackSync` with its invariant that the encoder's and the
//! decoder's tables agree.

use fictionet::Budget;
use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::protocols::fields::Fields;
use fictionet::stdlib::protocols::hpack::{
    self, Encoder, MAX_DECODED, MAX_HEADERS, MAX_TABLE, StringLiteral, Table,
};
use fictionet::stdlib::protocols::{huffman, prefix_int};

use crate::input::Input;
use crate::spec::{self, Spec, Why};

/// RFC 7541, as a decoder and an encoder read it.
pub mod rfc {
    use fictionet::stdlib::protocols::hpack::{MAX_BLOCK, MAX_STRING, MAX_TABLE};
    use fictionet::stdlib::protocols::prefix_int::MAX_BYTES;

    /// RFC 7541 Appendix B, row by row: each symbol's code and its length
    /// in bits, EOS last (`Huffman.lean`, `codeTable`), and Appendix A,
    /// the static table, in index order from 1 (`Table.lean`, `staticTable`).
    pub const CODES: [(u32, u8); 257] = [
        (0x1ff8, 13),     // 0
        (0x7fffd8, 23),   // 1
        (0xfffffe2, 28),  // 2
        (0xfffffe3, 28),  // 3
        (0xfffffe4, 28),  // 4
        (0xfffffe5, 28),  // 5
        (0xfffffe6, 28),  // 6
        (0xfffffe7, 28),  // 7
        (0xfffffe8, 28),  // 8
        (0xffffea, 24),   // 9
        (0x3ffffffc, 30), // 10
        (0xfffffe9, 28),  // 11
        (0xfffffea, 28),  // 12
        (0x3ffffffd, 30), // 13
        (0xfffffeb, 28),  // 14
        (0xfffffec, 28),  // 15
        (0xfffffed, 28),  // 16
        (0xfffffee, 28),  // 17
        (0xfffffef, 28),  // 18
        (0xffffff0, 28),  // 19
        (0xffffff1, 28),  // 20
        (0xffffff2, 28),  // 21
        (0x3ffffffe, 30), // 22
        (0xffffff3, 28),  // 23
        (0xffffff4, 28),  // 24
        (0xffffff5, 28),  // 25
        (0xffffff6, 28),  // 26
        (0xffffff7, 28),  // 27
        (0xffffff8, 28),  // 28
        (0xffffff9, 28),  // 29
        (0xffffffa, 28),  // 30
        (0xffffffb, 28),  // 31
        (0x14, 6),        // 32
        (0x3f8, 10),      // 33
        (0x3f9, 10),      // 34
        (0xffa, 12),      // 35
        (0x1ff9, 13),     // 36
        (0x15, 6),        // 37
        (0xf8, 8),        // 38
        (0x7fa, 11),      // 39
        (0x3fa, 10),      // 40
        (0x3fb, 10),      // 41
        (0xf9, 8),        // 42
        (0x7fb, 11),      // 43
        (0xfa, 8),        // 44
        (0x16, 6),        // 45
        (0x17, 6),        // 46
        (0x18, 6),        // 47
        (0x0, 5),         // 48
        (0x1, 5),         // 49
        (0x2, 5),         // 50
        (0x19, 6),        // 51
        (0x1a, 6),        // 52
        (0x1b, 6),        // 53
        (0x1c, 6),        // 54
        (0x1d, 6),        // 55
        (0x1e, 6),        // 56
        (0x1f, 6),        // 57
        (0x5c, 7),        // 58
        (0xfb, 8),        // 59
        (0x7ffc, 15),     // 60
        (0x20, 6),        // 61
        (0xffb, 12),      // 62
        (0x3fc, 10),      // 63
        (0x1ffa, 13),     // 64
        (0x21, 6),        // 65
        (0x5d, 7),        // 66
        (0x5e, 7),        // 67
        (0x5f, 7),        // 68
        (0x60, 7),        // 69
        (0x61, 7),        // 70
        (0x62, 7),        // 71
        (0x63, 7),        // 72
        (0x64, 7),        // 73
        (0x65, 7),        // 74
        (0x66, 7),        // 75
        (0x67, 7),        // 76
        (0x68, 7),        // 77
        (0x69, 7),        // 78
        (0x6a, 7),        // 79
        (0x6b, 7),        // 80
        (0x6c, 7),        // 81
        (0x6d, 7),        // 82
        (0x6e, 7),        // 83
        (0x6f, 7),        // 84
        (0x70, 7),        // 85
        (0x71, 7),        // 86
        (0x72, 7),        // 87
        (0xfc, 8),        // 88
        (0x73, 7),        // 89
        (0xfd, 8),        // 90
        (0x1ffb, 13),     // 91
        (0x7fff0, 19),    // 92
        (0x1ffc, 13),     // 93
        (0x3ffc, 14),     // 94
        (0x22, 6),        // 95
        (0x7ffd, 15),     // 96
        (0x3, 5),         // 97
        (0x23, 6),        // 98
        (0x4, 5),         // 99
        (0x24, 6),        // 100
        (0x5, 5),         // 101
        (0x25, 6),        // 102
        (0x26, 6),        // 103
        (0x27, 6),        // 104
        (0x6, 5),         // 105
        (0x74, 7),        // 106
        (0x75, 7),        // 107
        (0x28, 6),        // 108
        (0x29, 6),        // 109
        (0x2a, 6),        // 110
        (0x7, 5),         // 111
        (0x2b, 6),        // 112
        (0x76, 7),        // 113
        (0x2c, 6),        // 114
        (0x8, 5),         // 115
        (0x9, 5),         // 116
        (0x2d, 6),        // 117
        (0x77, 7),        // 118
        (0x78, 7),        // 119
        (0x79, 7),        // 120
        (0x7a, 7),        // 121
        (0x7b, 7),        // 122
        (0x7ffe, 15),     // 123
        (0x7fc, 11),      // 124
        (0x3ffd, 14),     // 125
        (0x1ffd, 13),     // 126
        (0xffffffc, 28),  // 127
        (0xfffe6, 20),    // 128
        (0x3fffd2, 22),   // 129
        (0xfffe7, 20),    // 130
        (0xfffe8, 20),    // 131
        (0x3fffd3, 22),   // 132
        (0x3fffd4, 22),   // 133
        (0x3fffd5, 22),   // 134
        (0x7fffd9, 23),   // 135
        (0x3fffd6, 22),   // 136
        (0x7fffda, 23),   // 137
        (0x7fffdb, 23),   // 138
        (0x7fffdc, 23),   // 139
        (0x7fffdd, 23),   // 140
        (0x7fffde, 23),   // 141
        (0xffffeb, 24),   // 142
        (0x7fffdf, 23),   // 143
        (0xffffec, 24),   // 144
        (0xffffed, 24),   // 145
        (0x3fffd7, 22),   // 146
        (0x7fffe0, 23),   // 147
        (0xffffee, 24),   // 148
        (0x7fffe1, 23),   // 149
        (0x7fffe2, 23),   // 150
        (0x7fffe3, 23),   // 151
        (0x7fffe4, 23),   // 152
        (0x1fffdc, 21),   // 153
        (0x3fffd8, 22),   // 154
        (0x7fffe5, 23),   // 155
        (0x3fffd9, 22),   // 156
        (0x7fffe6, 23),   // 157
        (0x7fffe7, 23),   // 158
        (0xffffef, 24),   // 159
        (0x3fffda, 22),   // 160
        (0x1fffdd, 21),   // 161
        (0xfffe9, 20),    // 162
        (0x3fffdb, 22),   // 163
        (0x3fffdc, 22),   // 164
        (0x7fffe8, 23),   // 165
        (0x7fffe9, 23),   // 166
        (0x1fffde, 21),   // 167
        (0x7fffea, 23),   // 168
        (0x3fffdd, 22),   // 169
        (0x3fffde, 22),   // 170
        (0xfffff0, 24),   // 171
        (0x1fffdf, 21),   // 172
        (0x3fffdf, 22),   // 173
        (0x7fffeb, 23),   // 174
        (0x7fffec, 23),   // 175
        (0x1fffe0, 21),   // 176
        (0x1fffe1, 21),   // 177
        (0x3fffe0, 22),   // 178
        (0x1fffe2, 21),   // 179
        (0x7fffed, 23),   // 180
        (0x3fffe1, 22),   // 181
        (0x7fffee, 23),   // 182
        (0x7fffef, 23),   // 183
        (0xfffea, 20),    // 184
        (0x3fffe2, 22),   // 185
        (0x3fffe3, 22),   // 186
        (0x3fffe4, 22),   // 187
        (0x7ffff0, 23),   // 188
        (0x3fffe5, 22),   // 189
        (0x3fffe6, 22),   // 190
        (0x7ffff1, 23),   // 191
        (0x3ffffe0, 26),  // 192
        (0x3ffffe1, 26),  // 193
        (0xfffeb, 20),    // 194
        (0x7fff1, 19),    // 195
        (0x3fffe7, 22),   // 196
        (0x7ffff2, 23),   // 197
        (0x3fffe8, 22),   // 198
        (0x1ffffec, 25),  // 199
        (0x3ffffe2, 26),  // 200
        (0x3ffffe3, 26),  // 201
        (0x3ffffe4, 26),  // 202
        (0x7ffffde, 27),  // 203
        (0x7ffffdf, 27),  // 204
        (0x3ffffe5, 26),  // 205
        (0xfffff1, 24),   // 206
        (0x1ffffed, 25),  // 207
        (0x7fff2, 19),    // 208
        (0x1fffe3, 21),   // 209
        (0x3ffffe6, 26),  // 210
        (0x7ffffe0, 27),  // 211
        (0x7ffffe1, 27),  // 212
        (0x3ffffe7, 26),  // 213
        (0x7ffffe2, 27),  // 214
        (0xfffff2, 24),   // 215
        (0x1fffe4, 21),   // 216
        (0x1fffe5, 21),   // 217
        (0x3ffffe8, 26),  // 218
        (0x3ffffe9, 26),  // 219
        (0xffffffd, 28),  // 220
        (0x7ffffe3, 27),  // 221
        (0x7ffffe4, 27),  // 222
        (0x7ffffe5, 27),  // 223
        (0xfffec, 20),    // 224
        (0xfffff3, 24),   // 225
        (0xfffed, 20),    // 226
        (0x1fffe6, 21),   // 227
        (0x3fffe9, 22),   // 228
        (0x1fffe7, 21),   // 229
        (0x1fffe8, 21),   // 230
        (0x7ffff3, 23),   // 231
        (0x3fffea, 22),   // 232
        (0x3fffeb, 22),   // 233
        (0x1ffffee, 25),  // 234
        (0x1ffffef, 25),  // 235
        (0xfffff4, 24),   // 236
        (0xfffff5, 24),   // 237
        (0x3ffffea, 26),  // 238
        (0x7ffff4, 23),   // 239
        (0x3ffffeb, 26),  // 240
        (0x7ffffe6, 27),  // 241
        (0x3ffffec, 26),  // 242
        (0x3ffffed, 26),  // 243
        (0x7ffffe7, 27),  // 244
        (0x7ffffe8, 27),  // 245
        (0x7ffffe9, 27),  // 246
        (0x7ffffea, 27),  // 247
        (0x7ffffeb, 27),  // 248
        (0xffffffe, 28),  // 249
        (0x7ffffec, 27),  // 250
        (0x7ffffed, 27),  // 251
        (0x7ffffee, 27),  // 252
        (0x7ffffef, 27),  // 253
        (0x7fffff0, 27),  // 254
        (0x3ffffee, 26),  // 255
        (0x3fffffff, 30), // 256
    ];
    pub const STATIC: [(&[u8], &[u8]); 61] = [
        (b":authority", b""),
        (b":method", b"GET"),
        (b":method", b"POST"),
        (b":path", b"/"),
        (b":path", b"/index.html"),
        (b":scheme", b"http"),
        (b":scheme", b"https"),
        (b":status", b"200"),
        (b":status", b"204"),
        (b":status", b"206"),
        (b":status", b"304"),
        (b":status", b"400"),
        (b":status", b"404"),
        (b":status", b"500"),
        (b"accept-charset", b""),
        (b"accept-encoding", b"gzip, deflate"),
        (b"accept-language", b""),
        (b"accept-ranges", b""),
        (b"accept", b""),
        (b"access-control-allow-origin", b""),
        (b"age", b""),
        (b"allow", b""),
        (b"authorization", b""),
        (b"cache-control", b""),
        (b"content-disposition", b""),
        (b"content-encoding", b""),
        (b"content-language", b""),
        (b"content-length", b""),
        (b"content-location", b""),
        (b"content-range", b""),
        (b"content-type", b""),
        (b"cookie", b""),
        (b"date", b""),
        (b"etag", b""),
        (b"expect", b""),
        (b"expires", b""),
        (b"from", b""),
        (b"host", b""),
        (b"if-match", b""),
        (b"if-modified-since", b""),
        (b"if-none-match", b""),
        (b"if-range", b""),
        (b"if-unmodified-since", b""),
        (b"last-modified", b""),
        (b"link", b""),
        (b"location", b""),
        (b"max-forwards", b""),
        (b"proxy-authenticate", b""),
        (b"proxy-authorization", b""),
        (b"range", b""),
        (b"referer", b""),
        (b"refresh", b""),
        (b"retry-after", b""),
        (b"server", b""),
        (b"set-cookie", b""),
        (b"strict-transport-security", b""),
        (b"transfer-encoding", b""),
        (b"user-agent", b""),
        (b"vary", b""),
        (b"via", b""),
        (b"www-authenticate", b""),
    ];

    /// Section 5.1: a `p`-bit prefix integer at the start of `bs`, its value
    /// and the bytes it takes, or `None` if `bs` ends inside it. The value
    /// is `None` when it is 2^64 or more.
    ///
    /// ```text
    /// decode I from the next N bits
    /// if I < 2^N - 1, return I
    /// else
    ///     M = 0
    ///     repeat
    ///         B = next octet
    ///         I = I + (B & 127) * 2^M
    ///         M = M + 7
    ///     while B & 128 == 128
    ///     return I
    /// ```
    pub fn int(p: u8, bs: &[u8]) -> Option<(Option<u64>, usize)> {
        let max = (1u16 << p) - 1;
        let first = u16::from(*bs.first()?) & max;
        if first < max {
            return Some((Some(u64::from(first)), 1));
        }
        let mut i = Some(u128::from(max));
        let mut m = 0u32;
        for (n, &b) in bs[1..].iter().enumerate() {
            let low = u128::from(b & 127);
            i = match i {
                Some(i) if low == 0 => Some(i),
                Some(i) if m < 64 => Some(i + (low << m)),
                _ => None,
            };
            m += 7;
            if b & 128 == 0 {
                return Some((i.and_then(|i| u64::try_from(i).ok()), n + 2));
            }
        }
        None
    }

    /// An integer as the decoder must read it: the value and its length if
    /// it is below 2^64 and takes at most `MAX_BYTES` bytes, the limits it
    /// documents (section 5.1: "Integer encodings that exceed
    /// implementation limits ... MUST be treated as decoding errors").
    pub fn bounded_int(p: u8, bs: &[u8]) -> Option<(u64, usize)> {
        match int(p, bs)? {
            (Some(v), n) if n <= MAX_BYTES => Some((v, n)),
            _ => None,
        }
    }

    /// Section 5.1:
    ///
    /// ```text
    /// if I < 2^N - 1, encode I on N bits
    /// else
    ///     encode (2^N - 1) on N bits
    ///     I = I - (2^N - 1)
    ///     while I >= 128
    ///          encode (I % 128 + 128) on 8 bits
    ///          I = I / 128
    ///     encode I on 8 bits
    /// ```
    ///
    /// `flags` fill the bits above the prefix of the first byte.
    pub fn encode_int(p: u8, flags: u8, v: u64) -> Vec<u8> {
        let max = (1u64 << p) - 1;
        if v < max {
            return vec![flags | v as u8];
        }
        let mut out = vec![flags | max as u8];
        let mut i = v - max;
        while i >= 128 {
            out.push((i % 128 + 128) as u8);
            i /= 128;
        }
        out.push(i as u8);
        out
    }

    /// Appendix B's code for symbol `s`, as bits, most significant first.
    fn bits(s: usize) -> impl Iterator<Item = bool> {
        let (code, len) = CODES[s];
        (0..len).rev().map(move |i| (code >> i) & 1 == 1)
    }

    /// Section 5.2: the codes of the octets, then "the most significant
    /// bits of the code corresponding to the EOS symbol" (ones) to the end
    /// of the byte.
    pub fn huffman_encode(s: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let (mut byte, mut n) = (0u8, 0);
        let pad = std::iter::repeat(true);
        let code = s.iter().flat_map(|&b| bits(usize::from(b)));
        let total: usize = s
            .iter()
            .map(|&b| usize::from(CODES[usize::from(b)].1))
            .sum();
        for bit in code.chain(pad).take(total.div_ceil(8) * 8) {
            byte = (byte << 1) | u8::from(bit);
            n += 1;
            if n == 8 {
                out.push(byte);
                (byte, n) = (0, 0);
            }
        }
        out
    }

    /// Appendix B's codes of each length, as (code, symbol), sorted.
    fn by_length() -> &'static [Vec<(u32, u16)>; 31] {
        static TABLE: std::sync::OnceLock<[Vec<(u32, u16)>; 31]> = std::sync::OnceLock::new();
        TABLE.get_or_init(|| {
            let mut table: [Vec<(u32, u16)>; 31] = std::array::from_fn(|_| Vec::new());
            for (s, &(code, len)) in CODES.iter().enumerate() {
                table[usize::from(len)].push((code, s as u16));
            }
            for codes in &mut table {
                codes.sort_unstable();
            }
            table
        })
    }

    /// Section 5.2 decoding, at most `limit` octets: each code read as its
    /// symbol; "A Huffman-encoded string literal containing the EOS symbol
    /// MUST be treated as a decoding error"; "A padding strictly longer
    /// than 7 bits MUST be treated as a decoding error"; "A padding not
    /// corresponding to the most significant bits of the code for the EOS
    /// symbol MUST be treated as a decoding error".
    pub fn huffman_decode(bytes: &[u8], limit: usize) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        let (mut code, mut len) = (0u32, 0u8);
        for &byte in bytes {
            for i in (0..8).rev() {
                code = (code << 1) | u32::from((byte >> i) & 1);
                len += 1;
                if len > 30 {
                    return None;
                }
                let codes = &by_length()[usize::from(len)];
                let Ok(at) = codes.binary_search_by_key(&code, |&(c, _)| c) else {
                    continue;
                };
                let s = codes[at].1;
                if s == 256 || out.len() >= limit {
                    return None;
                }
                out.push(s as u8);
                (code, len) = (0, 0);
            }
        }
        (len < 8 && code == (1 << len) - 1).then_some(out)
    }

    /// Section 5.2: a string literal at the start of `bs`, `H` then a 7-bit
    /// prefix length, then that many octets, Huffman coded when `H` is set.
    /// The octets and the bytes it takes, within the documented limits:
    /// `MAX_STRING` octets coded and decoded.
    pub fn string(bs: &[u8]) -> Option<(Vec<u8>, usize)> {
        let huffman = bs.first()? & 0x80 != 0;
        let (len, n) = bounded_int(7, bs)?;
        let len = usize::try_from(len).ok().filter(|&l| l <= MAX_STRING)?;
        let octets = bs.get(n..n + len)?;
        let value = if huffman {
            huffman_decode(octets, MAX_STRING)?
        } else {
            octets.to_vec()
        };
        Some((value, n + len))
    }

    /// A header field: its name and value, and whether it was sent never
    /// indexed (section 6.2.3).
    pub type Field = (Vec<u8>, Vec<u8>, bool);

    /// Section 4.1: an entry's size is its name, its value and 32.
    fn size(name: &[u8], value: &[u8]) -> usize {
        name.len() + value.len() + 32
    }

    /// One endpoint's decoding context: the dynamic table, newest first
    /// (section 2.3.2), its size, its maximum, the acknowledged settings
    /// limit, and the least limit acknowledged below the maximum since the
    /// last size update, which the next block must start by meeting.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct Decoder {
        pub entries: Vec<(Vec<u8>, Vec<u8>)>,
        pub size: usize,
        pub max: usize,
        pub settings: usize,
        pub owed: Option<usize>,
    }

    impl Decoder {
        /// The table starts at 4096 octets (RFC 9113 section 6.5.2's initial
        /// SETTINGS_HEADER_TABLE_SIZE); a smaller limit is owed at once.
        pub fn new(limit: usize) -> Decoder {
            let mut d = Decoder {
                entries: Vec::new(),
                size: 0,
                max: 4096,
                settings: 4096,
                owed: None,
            };
            d.ack(limit);
            d
        }

        /// An acknowledged SETTINGS_HEADER_TABLE_SIZE, capped at `MAX_TABLE`.
        /// Section 4.2: after a reduction, "the smallest maximum table size
        /// that occurs in that interval MUST be signaled in a dynamic table
        /// size update".
        pub fn ack(&mut self, limit: usize) {
            let limit = limit.min(MAX_TABLE);
            self.settings = limit;
            if limit < self.max {
                self.owed = Some(self.owed.map_or(limit, |o| o.min(limit)));
            }
        }

        /// Section 4.3: entries are evicted from the end until the size is
        /// at most the maximum.
        fn evict(&mut self, max: usize) {
            while self.size > max {
                let (name, value) = self.entries.pop().expect("a size has entries");
                self.size -= size(&name, &value);
            }
        }

        /// Section 4.4: entries are evicted until the new one fits, then it
        /// is added first; "an attempt to add an entry larger than the
        /// maximum size causes the table to be emptied of all existing
        /// entries and results in an empty table".
        fn insert(&mut self, name: Vec<u8>, value: Vec<u8>) {
            let s = size(&name, &value);
            if s > self.max {
                self.evict(0);
                return;
            }
            self.evict(self.max - s);
            self.size += s;
            self.entries.insert(0, (name, value));
        }

        /// Section 2.3.3: index 1 to 61 is the static table, from 62 the
        /// dynamic table, newest first; 0 and anything past both is an
        /// error.
        fn lookup(&self, i: u64) -> Option<(Vec<u8>, Vec<u8>)> {
            let i = usize::try_from(i).ok()?.checked_sub(1)?;
            if let Some((n, v)) = STATIC.get(i) {
                return Some((n.to_vec(), v.to_vec()));
            }
            self.entries.get(i - STATIC.len()).cloned()
        }

        /// Section 6: one header block, its fields in order, or `None` for a
        /// decoding error. The context is left as the block leaves it; after
        /// an error the connection ends (section 2.3: "a decoding error ...
        /// MUST be treated as a connection error"), so the caller starts a
        /// new one.
        pub fn block(&mut self, mut bs: &[u8]) -> Option<Vec<Field>> {
            if bs.len() > MAX_BLOCK {
                return None;
            }
            let mut fields = Vec::new();
            let mut updates: Vec<usize> = Vec::new();
            while let Some(&b) = bs.first() {
                if b & 0xe0 == 0x20 {
                    // Section 6.3, a dynamic table size update. Section 4.2:
                    // it occurs "at the beginning of the first header block
                    // following the change", "resulting in at most two"
                    // updates, the smallest first. Section 6.3: "The new
                    // maximum size MUST be lower than or equal to the limit".
                    let (v, n) = bounded_int(5, bs)?;
                    bs = &bs[n..];
                    let v = usize::try_from(v).ok()?;
                    let ordered = match updates[..] {
                        [] => true,
                        [first] => first <= v,
                        _ => false,
                    };
                    if !fields.is_empty() || !ordered || v > self.settings {
                        return None;
                    }
                    if self.owed.is_some_and(|o| v > o) {
                        return None;
                    }
                    updates.push(v);
                    self.owed = None;
                    self.max = v;
                    self.evict(v);
                    continue;
                }
                if self.owed.is_some() {
                    return None;
                }
                if b & 0x80 != 0 {
                    // Section 6.1, an indexed field.
                    let (i, n) = bounded_int(7, bs)?;
                    bs = &bs[n..];
                    let (name, value) = self.lookup(i)?;
                    fields.push((name, value, false));
                    continue;
                }
                // Section 6.2: a literal with incremental indexing (01, a
                // 6-bit name index), never indexed (0001) or without
                // indexing (0000, both a 4-bit index). Index 0 is a name of
                // its own.
                let (incremental, never, p) = match b {
                    0x40.. => (true, false, 6),
                    0x10..=0x1f => (false, true, 4),
                    _ => (false, false, 4),
                };
                let (i, n) = bounded_int(p, bs)?;
                bs = &bs[n..];
                let name = if i == 0 {
                    let (name, n) = string(bs)?;
                    bs = &bs[n..];
                    name
                } else {
                    self.lookup(i)?.0
                };
                let (value, n) = string(bs)?;
                bs = &bs[n..];
                if incremental {
                    self.insert(name.clone(), value.clone());
                }
                fields.push((name, value, never));
            }
            if self.owed.is_some() {
                return None;
            }
            Some(fields)
        }
    }
}

/// What a decoded block kept: each field with its never-indexed mark.
fn kept(block: &Fields) -> Vec<rfc::Field> {
    block
        .iter_marked()
        .map(|(n, v, never)| (n.to_vec(), v.to_vec(), never))
        .collect()
}

/// One direction of a connection: an encoder, the decoder at the other
/// end, the reference decoder beside it, and the encoder's table maximum
/// and settings limit as its documentation says they move.
struct Pair {
    encoder: Encoder,
    decoder: Table,
    reference: rfc::Decoder,
    max: usize,
    settings: usize,
}

/// A decoder fed any bytes, and the reference decoder beside it.
struct Lone {
    decoder: Table,
    reference: rfc::Decoder,
}

/// The fields an encode step writes, built from the input.
fn fields(input: &mut Input, history: &[rfc::Field]) -> Vec<hpack::Field> {
    let mut history = history.to_vec();
    let count = input.below(5);
    let mut out = Vec::new();
    for _ in 0..count {
        let (name, value) = match input.u8() % 4 {
            0 => {
                let (n, v) = rfc::STATIC[input.below(rfc::STATIC.len())];
                (n.to_vec(), v.to_vec())
            }
            1 => {
                let (n, _) = rfc::STATIC[input.below(rfc::STATIC.len())];
                (n.to_vec(), input.bytes(40).to_vec())
            }
            2 if !history.is_empty() => {
                let (n, v, _) = history[input.below(history.len())].clone();
                if input.bool() {
                    (n, v)
                } else {
                    (n, input.bytes(40).to_vec())
                }
            }
            _ => (input.bytes(12).to_vec(), input.bytes(40).to_vec()),
        };
        let mut field = hpack::Field::new(&name, &value);
        field.never_index = input.u8() < 48;
        if history.len() == 8 {
            history.remove(0);
        }
        history.push((name, value, field.never_index));
        out.push(field);
    }
    out
}

/// Remembers the fields given, the last eight, for later blocks to repeat.
fn remember(history: &mut Vec<rfc::Field>, given: &[hpack::Field]) {
    for f in given {
        if history.len() == 8 {
            history.remove(0);
        }
        history.push((f.name.clone(), f.value.clone(), f.never_index));
    }
}

/// One encoded block, read by the reference and by the decoder.
fn encode(pair: &mut Pair, huffman: bool, given: &[hpack::Field]) -> Result<(), Why> {
    pair.encoder.set_huffman(huffman);
    let expected: Vec<rfc::Field> = given
        .iter()
        .map(|f| (f.name.clone(), f.value.clone(), f.never_index))
        .collect();
    let mut block = Vec::new();
    // Fewer than `MAX_HEADERS` fields, each short: nothing the encoder
    // documents refusing.
    // mutant: src/stdlib/protocols/hpack.rs:checked `if count > MAX_HEADERS` -> `if count > 2`
    // input: seed-1
    ensure!(
        pair.encoder.encode_block(given, &mut block).is_ok(),
        "the encoder writes any short block"
    );

    // Section 6 and Appendix A: the block, read as RFC 7541 reads it, is
    // the fields given, in order, with their never-indexed marks
    // (`block_round_trip`).
    // mutant: src/stdlib/protocols/hpack.rs:write_block `put_integer(out, 7, 0x80, index as u64)?;` -> `put_integer(out, 7, 0x80, index as u64 + 1)?;`
    // input: seed-1
    ensure_eq!(
        pair.reference.block(&block),
        Some(expected.clone()),
        "the encoder's block, read as RFC 7541 reads it"
    );

    // The same block read by the decoder at the other end.
    let mut out = Fields::new();
    let read = pair
        .decoder
        .decode_block(&block[..], &mut out, &Budget::unlimited(), MAX_DECODED);
    // mutant: src/stdlib/protocols/hpack.rs:read_block `let never = indexing == Indexing::Never;` -> `let never = false;`
    // input: seed-1
    ensure!(
        read.is_ok() && out.left_out() == 0 && kept(&out) == expected,
        "decode of encode is the fields given"
    );

    // Section 4.1: the encoder's table never holds more than its maximum.
    // mutant: src/stdlib/protocols/hpack.rs:resize `self.table.table.evict(capacity);` -> `();`
    // input: seed-3
    ensure!(
        pair.encoder.table_size() <= pair.max,
        "the encoder's table within its maximum"
    );

    // HpackSync's invariant: the encoder's table, the decoder's and the
    // RFC's are the same size, with the same number of entries.
    // mutant: src/stdlib/protocols/hpack.rs:write_block `.insert(field.name.into(), field.value.to_vec());` -> `.len();`
    // input: seed-2
    ensure!(
        pair.encoder.table_size() == pair.reference.size
            && pair.decoder.table_size() == pair.reference.size
            && pair.decoder.table_len() == pair.reference.entries.len(),
        "the tables stay in step"
    );
    Ok(())
}

/// A block of any bytes, read by the decoder and the reference.
fn decode(lone: &mut Lone, bytes: &[u8]) -> Result<(), Why> {
    let mut out = Fields::new();
    let read = lone
        .decoder
        .decode_block(bytes, &mut out, &Budget::unlimited(), MAX_DECODED);
    let expected = lone.reference.block(bytes);

    // Sections 4.1 and 4.4: whatever the bytes, the table never holds more
    // than its maximum (`decode_state`).
    // mutant: src/stdlib/protocols/hpack.rs:index `self.table.evict(self.max - size);` -> `self.table.evict(self.max);`
    // input: seed-4
    ensure!(
        lone.decoder.table_size() <= lone.decoder.table_capacity(),
        "the decoder's table within its maximum"
    );

    // The decoder accepts exactly the blocks RFC 7541 accepts.
    // mutant: src/stdlib/protocols/hpack.rs:read_block `if size > self.settings {` -> `if size > self.settings + 1 {`
    // input: seed-5
    ensure_eq!(
        read.is_ok(),
        expected.is_some(),
        "the decoder accepts what RFC 7541 accepts"
    );
    let Some(expected) = expected else {
        // A decoding error ends the connection: the next block is read on
        // a new one.
        let settings = lone.reference.settings;
        lone.decoder = Table::new(settings);
        lone.reference = rfc::Decoder::new(settings);
        return Ok(());
    };

    // The fields are the RFC's, in order; past the decoder's documented
    // limits (`MAX_HEADERS` fields, `MAX_DECODED` octets) some are counted
    // and left out.
    let octets: usize = expected.iter().map(|(n, v, _)| n.len() + v.len()).sum();
    // mutant: src/stdlib/protocols/hpack.rs:read_block `Text::Raw(entry.value.into())` -> `Text::Raw(entry.name.into())`
    // input: seed-4
    if expected.len() <= MAX_HEADERS && octets <= MAX_DECODED {
        ensure!(
            out.left_out() == 0 && kept(&out) == expected,
            "the decoder's fields are the RFC's"
        );
    } else {
        ensure_eq!(
            out.len() + out.left_out(),
            expected.len(),
            "every field kept or counted"
        );
    }

    // The table is the RFC's: the same size, entries and maximum.
    // mutant: src/stdlib/protocols/hpack.rs:index `if size > self.max {` -> `if size >= self.max {`
    // input: seed-6
    ensure!(
        lone.decoder.table_size() == lone.reference.size
            && lone.decoder.table_len() == lone.reference.entries.len()
            && lone.decoder.table_capacity() == lone.reference.max,
        "the decoder's table is the RFC's"
    );
    Ok(())
}

/// Section 5.1 on any bytes, for every prefix width.
fn integers(bytes: &[u8]) -> Result<(), Why> {
    for p in 1..=8 {
        let expected = match rfc::int(p, bytes) {
            Some(_) => rfc::bounded_int(p, bytes).ok_or(prefix_int::Error::Overflow),
            // Input that ends inside an integer is truncated if one more
            // byte could end it within the limits, and an overflow if no
            // byte could (`decode_truncated`).
            None if bytes.is_empty() => Err(prefix_int::Error::Truncated),
            None => {
                let mut more = bytes.to_vec();
                more.push(0);
                match rfc::bounded_int(p, &more) {
                    Some(_) => Err(prefix_int::Error::Truncated),
                    None => Err(prefix_int::Error::Overflow),
                }
            }
        };
        // mutant: src/stdlib/protocols/prefix_int.rs:read `if value < mask {` -> `if value <= mask {`
        // input: seed-7
        ensure_eq!(
            prefix_int::read(bytes, p),
            expected,
            "section 5.1 decoding, prefix {p}"
        );
    }
    Ok(())
}

/// Section 5.1 for one value, every prefix width and any flags above it.
fn integer(value: u64, flags: u8, tail: &[u8]) -> Result<(), Why> {
    for p in 1..=8u8 {
        let flags = flags & !(((1u16 << p) - 1) as u8);
        let expected = rfc::encode_int(p, flags, value);
        let mut out = Vec::new();
        // mutant: src/stdlib/protocols/prefix_int.rs:write `out.extend([(rest & 127) as u8 | 128]);` -> `out.extend([(rest & 127) as u8]);`
        // input: seed-8
        ensure!(
            prefix_int::write(&mut out, p, flags, value).is_ok() && out == expected,
            "section 5.1 encoding, prefix {p}"
        );
        // mutant: src/stdlib/protocols/prefix_int.rs:len `let mut n = 2;` -> `let mut n = 3;`
        // input: seed-8
        ensure_eq!(
            prefix_int::len(p, value),
            expected.len(),
            "the encoded length, prefix {p}"
        );
        // Decode of encode is the value, whatever follows (`decode_encode`).
        out.extend_from_slice(tail);
        // mutant: src/stdlib/protocols/prefix_int.rs:continuation `if byte & 0x80 == 0 {` -> `if byte & 0x80 == 0 && i > 0 {`
        // input: seed-8
        ensure_eq!(
            prefix_int::read(&out, p),
            Ok((value, expected.len())),
            "decode of encode, prefix {p}"
        );
    }
    Ok(())
}

/// Section 5.2: string literals read from any bytes, and written.
fn strings(bytes: &[u8], value: &[u8]) -> Result<(), Why> {
    let expected = rfc::string(bytes)
        .filter(|&(_, n)| n == bytes.len())
        .map(|(v, _)| v);
    // mutant: src/stdlib/protocols/hpack.rs:text `& 0x80 != 0;` -> `& 0x40 != 0;`
    // input: seed-9
    ensure_eq!(
        StringLiteral::parse(bytes).ok().map(|s| s.0),
        expected,
        "section 5.2 decoding"
    );
    let mut out = Vec::new();
    // mutant: src/stdlib/protocols/hpack.rs:put_string `put_integer(out, 7, 0x80, len as u64)?;` -> `put_integer(out, 7, 0, len as u64)?;`
    // input: seed-10
    ensure!(
        StringLiteral(value.to_vec()).write(&mut out).is_ok()
            && rfc::string(&out) == Some((value.to_vec(), out.len())),
        "a written string, read as section 5.2 reads it"
    );
    // Decode of encode is the string (`readStr_write`).
    // mutant: src/stdlib/protocols/hpack.rs:text `if len > limit {` -> `if len > limit.min(4) {`
    // input: seed-10
    ensure_eq!(
        StringLiteral::parse(&out).ok().map(|s| s.0),
        Some(value.to_vec()),
        "decode of encode is the string"
    );

    // A field on its own, in its documented form, a literal with a new
    // name (section 6.2.2, or 6.2.3 never indexed), is the field when RFC
    // 7541 reads it, and decode of encode is the field.
    let mut field = hpack::Field::new(value, bytes);
    field.never_index = bytes.len() % 2 == 1;
    let expected = (value.to_vec(), bytes.to_vec(), field.never_index);
    let mut out = Vec::new();
    // mutant: src/stdlib/protocols/hpack.rs:Field::write `out.push(if self.never_index { 0x10 } else { 0 });` -> `out.push(if self.never_index { 0x10 } else { 0x10 });`
    // input: seed-15
    ensure!(
        field.write(&mut out).is_ok()
            && rfc::Decoder::new(4096).block(&out) == Some(vec![expected]),
        "a written field, read as RFC 7541 reads it"
    );
    // mutant: src/stdlib/protocols/hpack.rs:Field::parse `never_index: first == 0x10,` -> `never_index: first == 0x11,`
    // input: seed-9
    ensure_eq!(
        hpack::Field::parse(&out),
        Ok(field),
        "decode of encode is the field"
    );
    Ok(())
}

/// Appendix B: the Huffman code, on any bytes and any string.
fn huffman_code(bytes: &[u8], value: &[u8]) -> Result<(), Why> {
    // `decode_exact`: the decoder accepts exactly the encodings of strings,
    // with fewer than eight bits of ones after them, and no EOS.
    // mutant: src/stdlib/protocols/huffman.rs:walk `if len < 8 && code` -> `if len <= 8 && code`
    // input: seed-11
    // mutant: src/stdlib/protocols/huffman.rs:walk `if sym == 256 {` -> `if sym == 255 {`
    // input: seed-12
    ensure_eq!(
        huffman::decode(bytes).ok(),
        rfc::huffman_decode(bytes, huffman::MAX_STRING),
        "Huffman decoding"
    );
    let expected = rfc::huffman_encode(value);
    let mut out = Vec::new();
    // mutant: src/stdlib/protocols/huffman.rs:encode `out.extend([((acc << pad) | ((1 << pad) - 1)) as u8]);` -> `out.extend([(acc << pad) as u8]);`
    // input: seed-13
    ensure!(
        huffman::encode(value, &mut out).is_ok() && out == expected,
        "Huffman encoding"
    );
    // mutant: src/stdlib/protocols/huffman.rs:encoded_len `Ok(bits.div_ceil(8))` -> `Ok(bits / 8)`
    // input: seed-13
    ensure_eq!(
        huffman::encoded_len(value),
        Ok(expected.len()),
        "the Huffman length"
    );
    // `decode_encode_huffman`: decode of encode is the string.
    // mutant: src/stdlib/protocols/huffman.rs:decode `if bytes.len() > MAX_ENCODED {` -> `if bytes.len() > 8 {`
    // input: seed-13
    ensure_eq!(
        huffman::decode(&out).ok(),
        Some(value.to_vec()),
        "Huffman decode of encode"
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// The specification as a transition system

/// What the environment does next: the settings limit a connection starts
/// with, then up to 64 steps.
#[derive(Clone, Debug)]
pub enum Choice {
    Start(usize),
    /// A SETTINGS_HEADER_TABLE_SIZE, applied by the encoder on arrival and
    /// by both decoders on its acknowledgment, before the next block
    /// (section 4.2).
    Settings(usize),
    /// A maximum the encoder chooses (section 6.3).
    Capacity(usize),
    /// A block the encoder writes.
    Encode {
        huffman: bool,
        fields: Vec<hpack::Field>,
    },
    /// A block of any bytes.
    Decode(Vec<u8>),
    /// Integers read from any bytes, and one value written.
    Integers {
        bytes: Vec<u8>,
        value: u64,
        flags: u8,
        tail: Vec<u8>,
    },
    /// A string literal read from any bytes, and one written.
    Strings {
        bytes: Vec<u8>,
        value: Vec<u8>,
    },
    /// The Huffman code on any bytes, and on one string.
    Huffman {
        bytes: Vec<u8>,
        value: Vec<u8>,
    },
}

/// The encoder, its peer decoder, the decoder fed any bytes, and the
/// references beside them.
pub struct State {
    started: Option<(Pair, Lone)>,
    history: Vec<rfc::Field>,
    steps: usize,
    verdict: Result<(), Why>,
}

/// The most steps a run takes.
const STEPS: usize = 64;

/// The key: the references' tables (which the checks hold the code's to),
/// the code's table sizes, and the encoder's maximum and limit.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    verdict: Result<(), Why>,
    tables: Option<(rfc::Decoder, rfc::Decoder, [usize; 7])>,
}

/// HPACK (RFC 7541).
pub struct Hpack;

impl Spec for Hpack {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        State {
            started: None,
            history: Vec::new(),
            steps: 0,
            verdict: Ok(()),
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.started.is_none() {
            out.extend([Choice::Start(4096), Choice::Start(64)]);
            return;
        }
        out.extend([
            Choice::Settings(0),
            Choice::Settings(100),
            Choice::Capacity(40),
            Choice::Capacity(4096),
        ]);
        for (huffman, name, value) in [
            (true, &b"x-a"[..], &b"1"[..]),
            (false, &b"custom-key"[..], &b"custom-value"[..]),
            (false, &b":method"[..], &b"GET"[..]),
        ] {
            let mut never = hpack::Field::new(name, value);
            never.never_index = true;
            out.push(Choice::Encode {
                huffman,
                fields: vec![hpack::Field::new(name, value)],
            });
            out.push(Choice::Encode {
                huffman,
                fields: vec![never],
            });
        }
        out.extend([
            Choice::Decode(vec![0x82]),
            Choice::Decode(vec![0x20]),
            Choice::Decode(vec![0x3f, 0xe1, 0x1f]),
            Choice::Decode(vec![0x40, 1, b'a', 1, b'b']),
            Choice::Decode(vec![0xbe]),
            Choice::Integers {
                bytes: vec![0xff, 0x80, 0x01],
                value: 1337,
                flags: 0xe0,
                tail: vec![0x80],
            },
            Choice::Strings {
                bytes: vec![0x83, 0x8c, 0x6c, 0x4f],
                value: b"www".to_vec(),
            },
            Choice::Huffman {
                bytes: vec![0xff, 0xff, 0xff, 0xff],
                value: b"no-cache".to_vec(),
            },
        ]);
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if state.started.is_none() {
            // The limit reads zeros from an input that has ended.
            return Some(Choice::Start(usize::from(input.u16())));
        }
        if state.steps >= STEPS || input.is_empty() {
            return None;
        }
        Some(match input.u8() % 7 {
            0 => {
                let l = usize::from(input.u16());
                Choice::Settings(if l >= 0xff00 { MAX_TABLE + 1 + l } else { l })
            }
            1 => Choice::Capacity(usize::from(input.u16())),
            2 => {
                let huffman = input.bool();
                Choice::Encode {
                    huffman,
                    fields: fields(input, &state.history),
                }
            }
            3 => Choice::Decode(input.bytes(512).to_vec()),
            4 => {
                let bytes = input.bytes(16).to_vec();
                let (value, flags) = (input.u64() >> (input.u8() % 64), input.u8());
                Choice::Integers {
                    bytes,
                    value,
                    flags,
                    tail: input.bytes(4).to_vec(),
                }
            }
            5 => Choice::Strings {
                bytes: input.bytes(64).to_vec(),
                value: input.bytes(64).to_vec(),
            },
            _ => Choice::Huffman {
                bytes: input.bytes(64).to_vec(),
                value: input.bytes(64).to_vec(),
            },
        })
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.verdict = step(state, choice);
    }

    fn check(&self, state: &State) -> Result<(), Why> {
        state.verdict.clone()
    }

    fn key(&self, state: &State) -> Key {
        Key {
            verdict: state.verdict.clone(),
            tables: state.started.as_ref().map(|(pair, lone)| {
                (
                    pair.reference.clone(),
                    lone.reference.clone(),
                    [
                        pair.max,
                        pair.settings,
                        pair.encoder.table_size(),
                        pair.decoder.table_size(),
                        pair.decoder.table_len(),
                        lone.decoder.table_size(),
                        lone.decoder.table_len(),
                    ],
                )
            }),
        }
    }

    /// Every choice is the environment acting, so each moves the
    /// explorer's clock: a cycle of choices is the environment repeating
    /// itself, not the code spinning. The count is not in the key.
    fn clock(&self, state: &State) -> u64 {
        state.steps as u64
    }
}

/// One step, with the checks it is followed by.
fn step(state: &mut State, choice: Choice) -> Result<(), Why> {
    let Some((pair, lone)) = &mut state.started else {
        let Choice::Start(limit) = choice else {
            fail!("{choice:?} before the start");
        };
        state.started = Some((
            Pair {
                encoder: Encoder::new(limit),
                decoder: Table::new(limit),
                reference: rfc::Decoder::new(limit),
                max: 4096.min(limit.min(MAX_TABLE)),
                settings: limit.min(MAX_TABLE),
            },
            Lone {
                decoder: Table::new(limit),
                reference: rfc::Decoder::new(limit),
            },
        ));
        return Ok(());
    };
    state.steps += 1;
    match choice {
        Choice::Start(_) => fail!("a second start"),
        Choice::Settings(l) => {
            pair.encoder.set_settings_limit(l);
            pair.decoder.set_settings_limit(l);
            pair.reference.ack(l);
            pair.settings = l.min(MAX_TABLE);
            pair.max = pair.max.min(pair.settings);
            lone.decoder.set_settings_limit(l);
            lone.reference.ack(l);
            Ok(())
        }
        Choice::Capacity(c) => {
            // Section 6.3: the encoder may choose any maximum up to the
            // settings limit, and no more.
            let allowed = c <= pair.settings;
            // mutant: src/stdlib/protocols/hpack.rs:set_capacity `if capacity > self.table.settings ||` -> `if capacity > self.table.settings + 1 ||`
            // input: seed-3
            ensure_eq!(
                pair.encoder.set_capacity(c).is_ok(),
                allowed,
                "a maximum within the settings limit, and only that"
            );
            if allowed {
                pair.max = c;
            }
            Ok(())
        }
        Choice::Encode { huffman, fields } => {
            remember(&mut state.history, &fields);
            encode(pair, huffman, &fields)
        }
        Choice::Decode(bytes) => decode(lone, &bytes),
        Choice::Integers {
            bytes,
            value,
            flags,
            tail,
        } => {
            integers(&bytes)?;
            integer(value, flags, &tail)
        }
        Choice::Strings { bytes, value } => strings(&bytes, &value),
        Choice::Huffman { bytes, value } => huffman_code(&bytes, &value),
    }
}

pub fn run(data: &[u8]) {
    spec::run(&Hpack, data);
}

/// An input for `run`, written step by step.
struct Seed(Vec<u8>);

impl Seed {
    /// A run whose encoder and decoders start with this settings limit.
    fn new(limit: u16) -> Seed {
        Seed(limit.to_be_bytes().to_vec())
    }
    fn u8(mut self, b: u8) -> Seed {
        self.0.push(b);
        self
    }
    fn u16(mut self, v: u16) -> Seed {
        self.0.extend(v.to_be_bytes());
        self
    }
    fn u64(mut self, v: u64) -> Seed {
        self.0.extend(v.to_be_bytes());
        self
    }
    /// A length-prefixed run of bytes, as `Input::bytes` reads it.
    fn bytes(self, b: &[u8]) -> Seed {
        let mut s = self.u16(b.len() as u16);
        s.0.extend_from_slice(b);
        s
    }
    fn settings(self, l: u16) -> Seed {
        self.u8(0).u16(l)
    }
    fn capacity(self, c: u16) -> Seed {
        self.u8(1).u16(c)
    }
    /// An encoded block of `count` fields, which follow.
    fn encode(self, huffman: bool, count: u16) -> Seed {
        self.u8(2).u8(u8::from(huffman)).u16(count)
    }
    /// A field: Appendix A's entry `i`, indexed.
    fn static_field(self, i: u16, never: bool) -> Seed {
        self.u8(0).u16(i).u8(if never { 0 } else { 255 })
    }
    /// A field with a name and value of its own.
    fn literal(self, name: &[u8], value: &[u8], never: bool) -> Seed {
        self.u8(3)
            .bytes(name)
            .bytes(value)
            .u8(if never { 0 } else { 255 })
    }
    /// A field given before, again.
    fn again(self, i: u16) -> Seed {
        self.u8(2).u16(i).u8(1).u8(255)
    }
    fn block(self, b: &[u8]) -> Seed {
        self.u8(3).bytes(b)
    }
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let update = |size: u64| rfc::encode_int(5, 0x20, size);
    vec![
        // 0: nothing.
        Vec::new(),
        // 1: blocks of static, new, never-indexed and repeated fields.
        Seed::new(4096)
            .encode(true, 3)
            .static_field(1, false)
            .literal(b"x-name", b"some value", true)
            .literal(b"other", b"value two", false)
            .encode(false, 3)
            .again(2)
            .literal(b"x-third", b"3", false)
            .again(0)
            .0,
        // 2: a small table that fills and evicts.
        Seed::new(4096)
            .capacity(100)
            .encode(false, 3)
            .literal(b"n0", b"0123456789", false)
            .literal(b"n1", b"0123456789", false)
            .literal(b"n2", b"0123456789", false)
            .encode(true, 2)
            .again(1)
            .literal(b"n3", b"0123456789", false)
            .0,
        // 3: a maximum above the settings limit, refused; one below the
        // table's size.
        Seed::new(4096)
            .encode(false, 1)
            .literal(b"ab", b"cd", false)
            .capacity(4097)
            .capacity(10)
            .encode(false, 0)
            .0,
        // 4: a block that inserts, indexes the new entry, and evicts it.
        Seed::new(4096)
            .block(
                &[
                    &update(64)[..],
                    &[0x40, 3, b'a', b'b', b'c', 2, b'd', b'e'], // 37 octets
                    &[0xbe],                                     // index 62
                    &[0x40, 2, b'x', b'y', 1, b'z'],             // 35, evicts
                    &[0x82, 0xbe],
                ]
                .concat(),
            )
            .0,
        // 5: a size update one above the settings limit, refused.
        Seed::new(4096)
            .block(&[&update(4097)[..], &[0x82]].concat())
            .block(&[&update(4096)[..], &[0x82]].concat())
            .0,
        // 6: an entry exactly the size of the table.
        Seed::new(4096)
            .block(&[&update(34)[..], &[0x40, 1, b'a', 1, b'b']].concat())
            .0,
        // 7: integers, short.
        Seed::new(4096)
            .u8(4)
            .bytes(&[0x1f, 0x9a, 0x0a, 0xff])
            .u64(1337)
            .u8(0)
            .u8(0x20)
            .bytes(&[1])
            .0,
        // 8: integers, long, and one continuation byte.
        Seed::new(4096)
            .u8(4)
            .bytes(&[0xff; 12])
            .u64(u64::MAX)
            .u8(0)
            .u8(0xe0)
            .bytes(&[0x80, 7])
            .u8(4)
            .bytes(&[
                0x7f, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01,
            ])
            .u64(300)
            .u8(0)
            .u8(0)
            .bytes(&[0x05])
            .0,
        // 9: a coded string read (RFC 7541 C.4.2, "no-cache").
        Seed::new(4096)
            .u8(5)
            .bytes(&[0x86, 0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf])
            .bytes(b"custom-key")
            .0,
        // 10: a string written that Huffman shortens.
        Seed::new(4096)
            .u8(5)
            .bytes(b"\x02hi")
            .bytes(b"www.example.com")
            .0,
        // 11: a Huffman string with eight bits of padding.
        Seed::new(4096).u8(6).bytes(&[0xf8, 0xff]).bytes(b"&").0,
        // 12: a Huffman string that is EOS, then two bits of padding.
        Seed::new(4096).u8(6).bytes(&[0xff; 4]).bytes(b"").0,
        // 13: the Huffman code of RFC 7541 C.4.1's "www.example.com".
        Seed::new(4096)
            .u8(6)
            .bytes(&[0xf1, 0xe3])
            .bytes(b"www.example.com")
            .0,
        // 14: settings that shrink the table, then blocks.
        Seed::new(4096)
            .encode(false, 2)
            .literal(b"k", b"v", false)
            .static_field(7, false)
            .settings(40)
            .settings(60)
            .encode(true, 1)
            .literal(b"k", b"v", false)
            .settings(0xffff)
            .block(&[0x3f, 0xe1, 0x1f, 0x82])
            .0,
        // 15: a raw string read, and a field that is not never indexed.
        Seed::new(4096).u8(5).bytes(b"\x01a").bytes(b"x-key").0,
    ]
}

//! WebSocket frames and messages (RFC 6455) from a peer that sends any
//! bytes, and the frames Fictionet writes.
//!
//! The code under test is `stdlib::protocols::websocket`: the `Messages`
//! decoder an endpoint reads its peer with, and `Message::to_frames` and
//! `Frame`'s `Wire::write`, which make the frames it sends. The module has
//! no session: answering a Close and closing the TCP connection belong to
//! world code, so the receive half of the closing handshake is what is
//! checked here.
//!
//! The specification is `rfc`, below, written from RFC 6455 and RFC 3629
//! and nothing taken from the code: the frame layout of section 5.2, read
//! octet by octet, masking (5.3), the message rules of 5.4, control frames
//! (5.5), the Close body (5.5.1, 7.4) and UTF-8 (8.1). It also states the
//! properties of the deleted `verification/websocket/tla/Rfc6455.tla` as
//! `MessagesRfc.tla` mapped the decoder onto it: a frame is delivered
//! only when it is valid and no Close came before it (`FragmentOrder`,
//! `ControlFrames`, `CloseBody`), control frames inside a message leave it
//! as it was (`ControlInsideMessage`), a valid control frame is never a
//! reason to fail (`ValidControlAccepted`), and every frame after a Close
//! is discarded (`DiscardAfterClose`); and of `Assembly.tla`, that the
//! message in progress is held within the decoder's limit and that `held`
//! reports its allocation (`RetainedWithinLimit`, `HeldTracks`).
//!
//! A receiver's duties fall in three kinds:
//!
//! * **Must fail.** Where RFC 6455 tells the receiver to fail or close:
//!   a reserved bit (5.2), an unknown opcode (5.2), a frame masked the
//!   wrong way for its direction (5.1), and text that is not UTF-8 (8.1).
//!   The same for a frame that breaks a rule the sender MUST follow and
//!   that has no meaning as sent: a length not in its shortest form or
//!   with its top bit set (5.2), a continuation with no message or a new
//!   message inside one (5.4), a fragmented or long control frame (5.5),
//!   a Close body of one octet or with a reason that is not UTF-8
//!   (5.5.1), and a status code that MUST NOT be set or is in the unused
//!   range 0 to 999 (7.4.1, 7.4.2). "Incoming data MUST always be
//!   validated" (10.7), and `Rfc6455.tla` delivers only valid frames.
//!   The decoder must fail by the time the frame is whole, or, for a
//!   fault in the header, by the time the header is.
//! * **May fail.** A data frame or message longer than the endpoint's
//!   limit (10.4), and a status code reserved for future use or past the
//!   ranges 7.4.2 defines, which an endpoint "does not understand"
//!   (10.7). Where the decoder does not fail, it delivers the frame.
//! * **Must not fail.** Anything else. Every failure names its cause, and
//!   the cause must be one of the frame's own; its close code is the one
//!   section 7.4.1 gives for it.
//!
//! The decoder sees the peer's bytes as the input shows them, in any
//! pieces, and the end of the stream. Every frame it gives is compared
//! with the reference's reading of the same bytes, payloads unmasked by
//! the rule of 5.3.

use fictionet::stdlib::codec::{AssembleError, Decode, Side, Step, Wire};
use fictionet::stdlib::protocols::websocket::{
    Close, Error, Frame, MAX_MESSAGE, MAX_PAYLOAD, Message, Messages, Opcode,
};

use crate::input::Input;
use crate::seed::Seed;
use crate::spec::Spec;

/// RFC 6455 and RFC 3629, as a receiver and a sender read them.
pub mod rfc {
    /// RFC 3629 section 4: whether `b` is UTF-8, and, when it is not,
    /// whether some octets after it could make it so: an incomplete last
    /// character, every octet before it valid.
    pub enum Utf8 {
        Valid,
        Incomplete,
        Invalid,
    }

    /// `UTF8-tail = %x80-BF`.
    fn tail(b: u8) -> bool {
        (0x80..=0xbf).contains(&b)
    }

    /// RFC 3629 section 4's ABNF, character by character.
    pub fn utf8(b: &[u8]) -> Utf8 {
        let mut i = 0;
        while i < b.len() {
            let c = b[i];
            // The second octet's range, and how many tail octets follow it.
            let (second, rest): ((u8, u8), usize) = match c {
                0x00..=0x7f => {
                    i += 1;
                    continue;
                }
                // UTF8-2 = %xC2-DF UTF8-tail
                0xc2..=0xdf => ((0x80, 0xbf), 0),
                // UTF8-3 = %xE0 %xA0-BF UTF8-tail / %xE1-EC 2( UTF8-tail ) /
                //          %xED %x80-9F UTF8-tail / %xEE-EF 2( UTF8-tail )
                0xe0 => ((0xa0, 0xbf), 1),
                0xe1..=0xec | 0xee..=0xef => ((0x80, 0xbf), 1),
                0xed => ((0x80, 0x9f), 1),
                // UTF8-4 = %xF0 %x90-BF 2( UTF8-tail ) / %xF1-F3 3( UTF8-tail ) /
                //          %xF4 %x80-8F 2( UTF8-tail )
                0xf0 => ((0x90, 0xbf), 2),
                0xf1..=0xf3 => ((0x80, 0xbf), 2),
                0xf4 => ((0x80, 0x8f), 2),
                _ => return Utf8::Invalid,
            };
            let Some(&s) = b.get(i + 1) else {
                return Utf8::Incomplete;
            };
            if !(second.0..=second.1).contains(&s) {
                return Utf8::Invalid;
            }
            for k in 0..rest {
                match b.get(i + 2 + k) {
                    None => return Utf8::Incomplete,
                    Some(&t) if !tail(t) => return Utf8::Invalid,
                    Some(_) => {}
                }
            }
            i += 2 + rest;
        }
        Utf8::Valid
    }

    pub fn is_utf8(b: &[u8]) -> bool {
        matches!(utf8(b), Utf8::Valid)
    }

    /// Section 5.2's opcodes: %x0 continuation, %x1 text, %x2 binary,
    /// %x8 close, %x9 ping, %xA pong; the rest are reserved.
    pub fn known(op: u8) -> bool {
        matches!(op, 0x0 | 0x1 | 0x2 | 0x8 | 0x9 | 0xa)
    }

    /// Section 5.5: opcodes with the most significant bit set are control
    /// frames.
    pub fn control(op: u8) -> bool {
        op & 0x8 != 0
    }

    /// What a Close status code is, by section 7.4 and the IANA registry
    /// section 11.7 created.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Code {
        /// Defined in 7.4.1, registered with IANA (1012 to 1014), or in the
        /// ranges 7.4.2 leaves to libraries and applications (3000 to
        /// 4999): an endpoint may send it.
        Sendable,
        /// 1005, 1006 and 1015 "MUST NOT be set" (7.4.1); 0 to 999 "are
        /// not used" (7.4.2).
        Forbidden,
        /// 1004 and the rest of 1000 to 2999, reserved for this protocol's
        /// future revisions (7.4.1, 7.4.2), and codes past the ranges
        /// 7.4.2 defines: an endpoint may not send it, and a receiver
        /// does not understand it.
        Unknown,
    }

    pub fn code(c: u16) -> Code {
        match c {
            1000..=1003 | 1007..=1011 | 1012..=1014 | 3000..=4999 => Code::Sendable,
            0..=999 | 1005 | 1006 | 1015 => Code::Forbidden,
            _ => Code::Unknown,
        }
    }

    /// Section 5.3: octet i of the payload is XORed with octet i MOD 4 of
    /// the masking key, the same way in both directions.
    pub fn unmask(data: &[u8], key: [u8; 4]) -> Vec<u8> {
        data.iter()
            .enumerate()
            .map(|(i, b)| b ^ key[i % 4])
            .collect()
    }

    /// One frame's header, as far as the octets go (section 5.2).
    #[derive(Clone, Debug, Default)]
    pub struct Head {
        /// The first octet: FIN, RSV1 to RSV3 and the opcode.
        pub b0: Option<u8>,
        /// The second octet: MASK and the 7-bit length.
        pub b1: Option<u8>,
        /// The payload length, once its extended form is read, with the
        /// form it came in: 7, 16 or 64 bits.
        pub len: Option<(u64, u8)>,
        /// The masking key, when MASK is set and its octets are here.
        pub key: Option<[u8; 4]>,
        /// The header's length, once all of it is here.
        pub size: Option<usize>,
    }

    impl Head {
        pub fn fin(&self) -> Option<bool> {
            self.b0.map(|b| b & 0x80 != 0)
        }
        pub fn rsv(&self) -> Option<u8> {
            self.b0.map(|b| (b >> 4) & 0x7)
        }
        pub fn opcode(&self) -> Option<u8> {
            self.b0.map(|b| b & 0xf)
        }
        pub fn masked(&self) -> Option<bool> {
            self.b1.map(|b| b & 0x80 != 0)
        }
    }

    /// Reads a header from `b`: "Payload length: 7 bits, 7+16 bits, or
    /// 7+64 bits" in network byte order, then the 0 or 4 octet masking
    /// key.
    pub fn head(b: &[u8]) -> Head {
        let mut h = Head {
            b0: b.first().copied(),
            b1: b.get(1).copied(),
            ..Head::default()
        };
        let Some(b1) = h.b1 else { return h };
        let (len, at) = match b1 & 0x7f {
            126 => match b.get(2..4) {
                Some(x) => ((u64::from(x[0]) << 8 | u64::from(x[1]), 16), 4),
                None => return h,
            },
            127 => match b.get(2..10) {
                Some(x) => ((x.iter().fold(0u64, |n, &o| n << 8 | u64::from(o)), 64), 10),
                None => return h,
            },
            n => ((u64::from(n), 7), 2),
        };
        h.len = Some(len);
        if b1 & 0x80 != 0 {
            match b.get(at..at + 4) {
                Some(k) => {
                    h.key = Some([k[0], k[1], k[2], k[3]]);
                    h.size = Some(at + 4);
                }
                None => return h,
            }
        } else {
            h.size = Some(at);
        }
        h
    }

    /// The octets section 5.2 gives a frame, with the shortest length: the
    /// reference writer, for the peer's frames.
    pub fn frame(b0: u8, key: Option<[u8; 4]>, len_form: u8, payload: &[u8]) -> Vec<u8> {
        let n = payload.len() as u64;
        let mask = if key.is_some() { 0x80 } else { 0 };
        let mut out = vec![b0];
        // 0: the shortest form; 1: 16 bits, 2: 64 bits, whatever the
        // length; 3: 64 bits with the most significant bit set.
        match len_form {
            1 if n <= 0xffff => {
                out.push(mask | 126);
                out.extend_from_slice(&(n as u16).to_be_bytes());
            }
            2 => {
                out.push(mask | 127);
                out.extend_from_slice(&n.to_be_bytes());
            }
            3 => {
                out.push(mask | 127);
                out.extend_from_slice(&(n | 1 << 63).to_be_bytes());
            }
            _ if n < 126 => out.push(mask | n as u8),
            _ if n <= 0xffff => {
                out.push(mask | 126);
                out.extend_from_slice(&(n as u16).to_be_bytes());
            }
            _ => {
                out.push(mask | 127);
                out.extend_from_slice(&n.to_be_bytes());
            }
        }
        match key {
            Some(k) => {
                out.extend_from_slice(&k);
                out.extend_from_slice(&unmask(payload, k));
            }
            None => out.extend_from_slice(payload),
        }
        out
    }
}

/// Why a frame may or must be refused, each from the rule it breaks.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Reason {
    /// 5.2: "MUST be 0 unless an extension is negotiated".
    ReservedBits,
    /// 5.2: "If an unknown opcode is received, the receiving endpoint MUST
    /// _Fail the WebSocket Connection_."
    ReservedOpcode,
    /// 5.5: "Control frames MUST NOT be fragmented."
    FragmentedControl,
    /// 5.5: "All control frames MUST have a payload length of 125 bytes or
    /// less."
    ControlTooLong,
    /// 5.2: "the minimal number of bytes MUST be used to encode the
    /// length".
    NonMinimal,
    /// 5.2: "the most significant bit MUST be 0".
    HighBit,
    /// 5.1: "The server MUST close the connection upon receiving a frame
    /// that is not masked."
    Unmasked,
    /// 5.1: "A client MUST close a connection if it detects a masked
    /// frame."
    Masked,
    /// 5.4: a continuation with no message in progress.
    UnexpectedContinuation,
    /// 5.4: "fragments of one message MUST NOT be interleaved" by another
    /// data message.
    ExpectedContinuation,
    /// 5.5.1: a body of one octet, which cannot hold the 2-byte code.
    CloseShort,
    /// 7.4: a status code an endpoint may not send.
    CloseCode,
    /// 5.5.1: "the data ... is UTF-8-encoded".
    CloseUtf8,
    /// 8.1: text that is not UTF-8.
    InvalidUtf8,
    /// 10.4: a frame or message over the endpoint's limit.
    TooBig,
}

impl Reason {
    /// The status code section 7.4.1 gives for failing on it: 1007 for
    /// data not consistent with its type, such as non-UTF-8 text, 1009
    /// for a message too big, and 1002 for a protocol error.
    pub fn codes(self) -> &'static [u16] {
        match self {
            Reason::InvalidUtf8 => &[1007],
            // A Close reason that is not UTF-8 is both a protocol error
            // and data inconsistent with its type.
            Reason::CloseUtf8 => &[1002, 1007],
            Reason::TooBig => &[1009],
            _ => &[1002],
        }
    }

    /// The reason an error of the code under test claims. An error no
    /// frame gives is a fault in itself.
    fn of(e: Error) -> Option<Reason> {
        Some(match e {
            Error::ReservedBits(_) => Reason::ReservedBits,
            Error::ReservedOpcode(_) => Reason::ReservedOpcode,
            Error::FragmentedControl => Reason::FragmentedControl,
            Error::ControlTooLong | Error::CloseTooLong => Reason::ControlTooLong,
            Error::NonMinimalLength => Reason::NonMinimal,
            Error::LengthHighBit => Reason::HighBit,
            Error::PayloadTooLarge(_) | Error::TooBig => Reason::TooBig,
            Error::CloseShort => Reason::CloseShort,
            Error::CloseCode(_) => Reason::CloseCode,
            Error::CloseUtf8 => Reason::CloseUtf8,
            Error::Unmasked => Reason::Unmasked,
            Error::Masked => Reason::Masked,
            Error::UnexpectedContinuation => Reason::UnexpectedContinuation,
            Error::ExpectedContinuation => Reason::ExpectedContinuation,
            Error::InvalidUtf8 => Reason::InvalidUtf8,
            _ => return None,
        })
    }
}

/// What the reference makes of the octets at the decoder's position.
struct Reading {
    /// The causes these octets already give, each with whether failing on
    /// it is required (true) or allowed (false). A required one with
    /// `due` set must have failed by now.
    reasons: Vec<(Reason, bool)>,
    /// The header is whole (so its own faults are due), or the frame is.
    due: bool,
    /// The whole frame and its length in octets, when it is all here.
    frame: Option<(RefFrame, usize)>,
}

#[derive(Clone, Debug)]
struct RefFrame {
    fin: bool,
    opcode: u8,
    /// The payload, unmasked.
    payload: Vec<u8>,
}

impl Reading {
    fn must(&self) -> bool {
        self.reasons.iter().any(|&(_, must)| must)
    }
    fn allows(&self, r: Reason) -> bool {
        self.reasons.iter().any(|&(x, _)| x == r)
    }
}

/// The reference receiver's state: the message in progress (5.4) and
/// whether a Close came (1.4).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Reference {
    /// The opcode that started the message in progress, and its data.
    message: Option<(u8, Vec<u8>)>,
    closed: bool,
}

impl Reference {
    /// Reads the octets `b` at the start of a frame, for `receiver` and a
    /// message limit `limit`.
    fn read(&self, b: &[u8], receiver: Side, limit: usize) -> Reading {
        let h = rfc::head(b);
        let mut reasons = Vec::new();
        let mut push = |r: Reason, must: bool| reasons.push((r, must));
        if let Some(rsv) = h.rsv()
            && rsv != 0
        {
            push(Reason::ReservedBits, true);
        }
        let op = h.opcode();
        let known = op.is_some_and(rfc::known);
        if op.is_some() && !known {
            push(Reason::ReservedOpcode, true);
        }
        let control = known && op.is_some_and(rfc::control);
        let data = known && !control;
        if control && h.fin() == Some(false) {
            push(Reason::FragmentedControl, true);
        }
        if known {
            match (op, &self.message) {
                (Some(0), None) => push(Reason::UnexpectedContinuation, true),
                (Some(1 | 2), Some(_)) => push(Reason::ExpectedContinuation, true),
                _ => {}
            }
        }
        if let Some(b1) = h.b1 {
            if control && b1 & 0x7f > 125 {
                push(Reason::ControlTooLong, true);
            }
            match (receiver, b1 & 0x80 != 0) {
                (Side::Server, false) => push(Reason::Unmasked, true),
                (Side::Client, true) => push(Reason::Masked, true),
                _ => {}
            }
        }
        if let Some((len, form)) = h.len {
            if (form == 16 && len < 126) || (form == 64 && len <= 0xffff) {
                push(Reason::NonMinimal, true);
            }
            if form == 64 && len >> 63 != 0 {
                push(Reason::HighBit, true);
            }
            let held = self.message.as_ref().map_or(0, |(_, d)| d.len() as u64);
            if data && (held.saturating_add(len) > limit as u64 || len > MAX_PAYLOAD as u64) {
                push(Reason::TooBig, false);
            }
        }
        let mut frame = None;
        if let (Some(size), Some((len, _))) = (h.size, h.len)
            && let Some(body) = usize::try_from(len)
                .ok()
                .and_then(|len| b.get(size..size.checked_add(len)?))
        {
            let payload = match h.key {
                Some(k) => rfc::unmask(body, k),
                None => body.to_vec(),
            };
            let op = op.unwrap_or(0);
            let fin = h.fin().unwrap_or(false);
            if op == 0x8 {
                match payload.len() {
                    0 => {}
                    1 => push(Reason::CloseShort, true),
                    _ => {
                        match rfc::code(u16::from_be_bytes([payload[0], payload[1]])) {
                            rfc::Code::Sendable => {}
                            rfc::Code::Forbidden => push(Reason::CloseCode, true),
                            rfc::Code::Unknown => push(Reason::CloseCode, false),
                        }
                        if !rfc::is_utf8(&payload[2..]) {
                            push(Reason::CloseUtf8, true);
                        }
                    }
                }
            }
            let text = match (op, &self.message) {
                (1, _) => Some(payload.clone()),
                (0, Some((1, held))) => Some([held.as_slice(), &payload].concat()),
                _ => None,
            };
            if let Some(text) = text {
                match rfc::utf8(&text) {
                    rfc::Utf8::Valid => {}
                    rfc::Utf8::Incomplete => {
                        if fin {
                            push(Reason::InvalidUtf8, true);
                        }
                    }
                    rfc::Utf8::Invalid => push(Reason::InvalidUtf8, fin),
                }
            }
            frame = Some((
                RefFrame {
                    fin,
                    opcode: op,
                    payload,
                },
                size + len as usize,
            ));
        }
        Reading {
            due: h.size.is_some(),
            reasons,
            frame,
        }
    }

    /// Takes a frame the decoder accepted, and says what it delivers: a
    /// message, or nothing for a fragment that does not end one.
    fn take(&mut self, f: RefFrame) -> Option<Message> {
        match f.opcode {
            0x8 => {
                // The message in progress ends unfinished; nothing after
                // the Close is read (1.4).
                self.message = None;
                self.closed = true;
                let close = (f.payload.len() >= 2).then(|| Close {
                    code: u16::from_be_bytes([f.payload[0], f.payload[1]]),
                    reason: String::from_utf8_lossy(&f.payload[2..]).into_owned(),
                });
                Some(Message::Close(close))
            }
            // 5.4: control frames may come inside a message, which goes on.
            0x9 => Some(Message::Ping(f.payload)),
            0xa => Some(Message::Pong(f.payload)),
            op => {
                let (start, mut data) = match (op, self.message.take()) {
                    (0, Some((start, held))) => (start, held),
                    (start, _) => (start, Vec::new()),
                };
                data.extend_from_slice(&f.payload);
                if !f.fin {
                    self.message = Some((start, data));
                    return None;
                }
                Some(if start == 1 {
                    Message::Text(String::from_utf8_lossy(&data).into_owned())
                } else {
                    Message::Binary(data)
                })
            }
        }
    }
}

/// One thing the peer or the endpoint does.
#[derive(Clone, Debug)]
pub enum Choice {
    /// The connection starts: which side reads, and its message limit.
    Begin { server: bool, limit: usize },
    /// The peer sends a frame: the first octet as it is, a masking key or
    /// none, the length's form (`rfc::frame`), and the payload, `pad`
    /// octets of `a` after `payload`.
    Frame {
        b0: u8,
        key: Option<[u8; 4]>,
        form: u8,
        payload: Vec<u8>,
        pad: u32,
    },
    /// The peer sends octets as they are.
    Raw(Vec<u8>),
    /// The next `n` octets the peer sent reach the decoder.
    Show(u16),
    /// Every octet the peer sent reaches the decoder, and the stream ends.
    Eof,
    /// The endpoint writes a message: 0 text, 1 binary, 2 ping, 3 pong,
    /// 4 a Close with no body, 5 a Close with `code` and `payload` as its
    /// reason; in fragments of `fragment` octets, masked when the endpoint
    /// is a client.
    Write {
        kind: u8,
        code: u16,
        payload: Vec<u8>,
        fragment: u16,
        key: Option<[u8; 4]>,
    },
    /// The endpoint writes one frame as it is.
    WriteFrame {
        fin: bool,
        opcode: u8,
        key: Option<[u8; 4]>,
        payload: Vec<u8>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Run {
    Reading,
    /// The decoder failed; 7.1.7: nothing more is processed.
    Failed,
}

pub struct State {
    decoder: Option<Messages>,
    receiver: Side,
    limit: usize,
    /// Every octet the peer sent, how many reached the decoder, and how
    /// many it took.
    wire: Vec<u8>,
    shown: usize,
    used: usize,
    eof: bool,
    run: Run,
    reference: Reference,
    broken: Option<String>,
}

/// The key the explorer merges states by.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    begun: Option<(Side, usize)>,
    decoder: Option<fictionet::stdlib::protocols::websocket::MessagesSnapshot>,
    unread: Vec<u8>,
    shown: usize,
    eof: bool,
    run: Run,
    reference: Reference,
    broken: Option<String>,
}

/// The specification of `stdlib::protocols::websocket`.
pub struct WebSocket;

const MAX_FRAME_PAYLOAD: usize = 300;
const MAX_PAD: u32 = 70_000;

fn key(input: &mut Input<'_>) -> Option<[u8; 4]> {
    input
        .bool()
        .then(|| [input.u8(), input.u8(), input.u8(), input.u8()])
}

fn spell_key(s: &mut Seed, key: Option<[u8; 4]>) {
    s.bool(key.is_some());
    if let Some(k) = key {
        s.raw(&k);
    }
}

/// Writes `choices` as the input [`WebSocket`] decodes them from.
pub fn spell(choices: &[Choice]) -> Vec<u8> {
    let mut s = Seed::new();
    for c in choices {
        match c {
            Choice::Begin { server, limit } => {
                s.bool(*server);
                s.u16(if *limit >= MAX_MESSAGE {
                    0xffff
                } else {
                    *limit as u16
                });
            }
            Choice::Frame {
                b0,
                key,
                form,
                payload,
                pad,
            } => {
                s.u8(0).u8(*b0);
                spell_key(&mut s, *key);
                s.u8(*form).bytes(payload).u32(*pad);
            }
            Choice::Raw(b) => {
                s.u8(1).bytes(b);
            }
            Choice::Show(n) => {
                s.u8(2).u16(*n);
            }
            Choice::Eof => {
                s.u8(3);
            }
            Choice::Write {
                kind,
                code,
                payload,
                fragment,
                key,
            } => {
                s.u8(4).u8(*kind).u16(*code).bytes(payload).u16(*fragment);
                spell_key(&mut s, *key);
            }
            Choice::WriteFrame {
                fin,
                opcode,
                key,
                payload,
            } => {
                s.u8(5).bool(*fin).u8(*opcode);
                spell_key(&mut s, *key);
                s.bytes(payload);
            }
        }
    }
    s.take()
}

impl WebSocket {
    /// Feeds the decoder what the peer's octets show it, frame by frame,
    /// comparing each step with the reference.
    fn pump(&self, s: &mut State) {
        let Some(decoder) = s.decoder.as_mut() else {
            return;
        };
        // Each turn takes a frame, ends, or waits: at most one turn per
        // octet, and one more.
        for _ in 0..=s.shown - s.used + 1 {
            if s.run != Run::Reading || s.broken.is_some() {
                return;
            }
            let input = &s.wire[s.used..s.shown];
            let eof = s.eof && s.shown == s.wire.len();
            let step = decoder.decode(input, eof);
            let reading = s.reference.read(input, s.receiver, s.limit);
            let fault = |why: String| Some(format!("{why}; octets {:02x?}", input));
            if s.reference.closed {
                // DiscardAfterClose (1.4): after a Close, nothing.
                // mutant: src/stdlib/protocols/websocket.rs:1095 `return Ok(Step::End);` -> `return Ok(Step::Need);`
                // input: seed-1
                if !matches!(step, Ok(Step::End)) {
                    s.broken = fault(format!("a step after the Close: {step:?}"));
                }
                return;
            }
            match step {
                Err(AssembleError::Inner(e)) => {
                    // Every failure has a cause the frame gives, and the
                    // close code 7.4.1 gives that cause
                    // (`ValidControlAccepted`, 5.4, 5.5).
                    // mutant: src/stdlib/protocols/websocket.rs:902 `if !h.opcode.is_control() && h.len > self.limit {` -> `if h.len > self.limit {`
                    // input: seed-3
                    // mutant: src/stdlib/protocols/websocket.rs:302 `Error::InvalidUtf8 | Error::CloseUtf8 => close_code::INVALID_DATA,` -> `Error::InvalidUtf8 | Error::CloseUtf8 => close_code::PROTOCOL_ERROR,`
                    // input: seed-9
                    match Reason::of(e) {
                        Some(r) if reading.allows(r) && r.codes().contains(&e.close_code()) => {}
                        _ => {
                            s.broken = fault(format!(
                                "failed with {e:?} (close code {}), which these octets do not give: {:?}",
                                e.close_code(),
                                reading.reasons
                            ));
                        }
                    }
                    s.run = Run::Failed;
                    return;
                }
                Err(AssembleError::Incomplete { .. }) => {
                    // The stream ended inside a message, between frames.
                    if !(eof && input.is_empty() && s.reference.message.is_some()) {
                        s.broken = fault(format!(
                            "said the stream ended inside a message, eof {eof}, message {:?}",
                            s.reference.message
                        ));
                    }
                    s.run = Run::Failed;
                    return;
                }
                Err(e) => {
                    s.broken = fault(format!("an error no frame gives: {e:?}"));
                    return;
                }
                Ok(Step::Need) => {
                    // A frame the RFC refuses is refused by the time its
                    // header, or the frame, is whole.
                    // mutant: src/stdlib/protocols/websocket.rs:391 `if rsv != 0 {` -> `if rsv == 9 {`
                    // input: seed-4
                    // mutant: src/stdlib/protocols/websocket.rs:898 `(Side::Server, false) => return Err(Error::Unmasked),` -> `(Side::Server, false) => {}`
                    // input: seed-7
                    // mutant: src/stdlib/protocols/websocket.rs:1129 `if p.opcode == Opcode::Text {` -> `if p.opcode == Opcode::Binary {`
                    // input: seed-1
                    if reading.due && reading.must() {
                        s.broken = fault(format!(
                            "waited for more on a frame it must refuse: {:?}",
                            reading.reasons
                        ));
                    } else if reading.frame.is_some() {
                        s.broken = fault("waited for more with a whole frame".to_string());
                    } else if eof && input.is_empty() && s.reference.message.is_some() {
                        s.broken =
                            fault("did not say the stream ended inside a message".to_string());
                    }
                    return;
                }
                Ok(Step::End) => {
                    s.broken = fault("ended with no Close".to_string());
                    return;
                }
                Ok(Step::Item(_, used) | Step::Skip(used)) => {
                    let delivered = match step {
                        Ok(Step::Item(m, _)) => Some(m),
                        _ => None,
                    };
                    // `FragmentOrder`, `ControlFrames`, `CloseBody`: only a
                    // whole frame the RFC lets stand is taken, and it
                    // brings what the reference reads from it, payload
                    // unmasked (5.3), with control frames inside a message
                    // leaving it as it was (`ControlInsideMessage`).
                    // mutant: src/stdlib/protocols/websocket.rs:396 `if opcode.is_control() && !fin {` -> `if opcode.is_control() && !fin && false {`
                    // input: seed-6
                    // mutant: src/stdlib/protocols/websocket.rs:520 `*byte ^= key[offset.wrapping_add(i) % 4];` -> `*byte ^= key[offset.wrapping_add(i) % 3];`
                    // input: seed-1
                    // mutant: src/stdlib/protocols/websocket.rs:1059 `(Some(_), Opcode::Text | Opcode::Binary) => {` -> `(Some(_), Opcode::Binary) => {`
                    // input: seed-16
                    // mutant: src/stdlib/protocols/websocket.rs:1108 `Opcode::Ping => return Ok(Step::Item(Message::Ping(frame.payload), used)),` -> `Opcode::Ping => { self.partial = None; return Ok(Step::Item(Message::Ping(frame.payload), used)); }`
                    // input: seed-1
                    let Some((frame, len)) = reading.frame.clone() else {
                        s.broken = fault(format!("took {used} octets of no whole frame"));
                        return;
                    };
                    if reading.must() {
                        s.broken = fault(format!(
                            "took a frame it must refuse: {:?} {:?}",
                            reading.reasons, delivered
                        ));
                        return;
                    }
                    if used != len {
                        s.broken = fault(format!("took {used} octets of a {len}-octet frame"));
                        return;
                    }
                    let expected = s.reference.take(frame);
                    if delivered != expected {
                        s.broken = fault(format!(
                            "gave {delivered:?} where the RFC gives {expected:?}"
                        ));
                        return;
                    }
                    s.used += used;
                }
            }
        }
        s.broken = Some("the decoder made no progress".to_string());
    }

    /// Checks frames the endpoint wrote: each is a frame of section 5.2
    /// with the shortest length, masked when `masked`, and together they
    /// are `message`, once, in order (5.4), control frames whole (5.5).
    fn written(
        frames: &[Frame],
        message: &Message,
        masked: bool,
        fragment: usize,
    ) -> Result<(), String> {
        let receiver = if masked { Side::Server } else { Side::Client };
        let mut reference = Reference::default();
        let mut got = Vec::new();
        for f in frames {
            let bytes =
                Wire::to_bytes(f).map_err(|e| format!("a frame it made does not write: {e:?}"))?;
            let reading = reference.read(&bytes, receiver, MAX_MESSAGE);
            let Some((frame, len)) = reading.frame.clone() else {
                return Err(format!("wrote {bytes:02x?}, not one whole frame"));
            };
            if len != bytes.len() || !reading.reasons.is_empty() {
                return Err(format!("wrote {bytes:02x?}: {:?}", reading.reasons));
            }
            if !rfc::control(frame.opcode) && frame.payload.len() > fragment.clamp(1, MAX_PAYLOAD) {
                return Err(format!("a fragment of {} octets", frame.payload.len()));
            }
            got.extend(reference.take(frame));
        }
        if got != [message.clone()] || reference.message.is_some() {
            return Err(format!("wrote {got:?} for {message:?}"));
        }
        Ok(())
    }
}

impl Spec for WebSocket {
    type State = State;
    type Choice = Choice;
    type Key = Key;

    fn start(&self) -> State {
        State {
            decoder: None,
            receiver: Side::Server,
            limit: 0,
            wire: Vec::new(),
            shown: 0,
            used: 0,
            eof: false,
            run: Run::Reading,
            reference: Reference::default(),
            broken: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        // Small limits keep the message in progress, and so the graph,
        // finite; no choice leaves the state as it was.
        if state.decoder.is_none() {
            out.push(Choice::Begin {
                server: true,
                limit: 3,
            });
            out.push(Choice::Begin {
                server: false,
                limit: 2,
            });
            return;
        }
        // After a failure, the end of the stream or a Close, nothing the
        // peer sends is read: the fuzz target sends it all the same.
        if state.run == Run::Failed || state.eof || state.reference.closed {
            return;
        }
        let unshown = state.wire.len() - state.shown;
        if unshown > 0 {
            out.push(Choice::Show(1));
        }
        if unshown > 1 {
            out.push(Choice::Show(u16::MAX));
        }
        out.push(Choice::Eof);
        // One frame in flight at a time keeps the graph small; the fuzz
        // target sends any number.
        if unshown > 0 {
            return;
        }
        let key = (state.receiver == Side::Server).then_some([1, 2, 3, 4]);
        let frame = |b0: u8, payload: &[u8]| Choice::Frame {
            b0,
            key,
            form: 0,
            payload: payload.to_vec(),
            pad: 0,
        };
        out.extend([
            frame(0x81, b"a"),
            frame(0x01, &[0xc3]),
            frame(0x80, &[0xa9]),
            frame(0x00, b"b"),
            frame(0x89, b"p"),
            frame(0x88, &[0x03, 0xe8]),
            frame(0x88, &[0x03, 0xed]),
            frame(0x82, b"wxyz"),
            Choice::Frame {
                b0: 0x81,
                key: if key.is_some() {
                    None
                } else {
                    Some([1, 2, 3, 4])
                },
                form: 0,
                payload: b"a".to_vec(),
                pad: 0,
            },
        ]);
    }

    /// The octets the peer has sent: the explorer's check that every cycle
    /// moves reads it, since a peer that sends nothing more and a decoder
    /// that takes nothing more stop.
    fn clock(&self, state: &State) -> u64 {
        state.wire.len() as u64
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        if input.is_empty() {
            return None;
        }
        if state.decoder.is_none() {
            let server = input.bool();
            let limit = match input.u16() {
                0xffff => MAX_MESSAGE,
                n => usize::from(n) % 1024,
            };
            return Some(Choice::Begin { server, limit });
        }
        Some(match input.u8() % 6 {
            0 => Choice::Frame {
                b0: input.u8(),
                key: key(input),
                form: input.u8() % 4,
                payload: input.bytes(MAX_FRAME_PAYLOAD).to_vec(),
                pad: input.u32() % (MAX_PAD + 1),
            },
            1 => Choice::Raw(input.bytes(16).to_vec()),
            2 => Choice::Show(input.u16()),
            3 => Choice::Eof,
            4 => Choice::Write {
                kind: input.u8() % 6,
                code: input.u16(),
                payload: input.bytes(MAX_FRAME_PAYLOAD).to_vec(),
                fragment: input.u16(),
                key: key(input),
            },
            _ => Choice::WriteFrame {
                fin: input.bool(),
                opcode: input.u8(),
                key: key(input),
                payload: input.bytes(200).to_vec(),
            },
        })
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        match choice {
            Choice::Begin { server, limit } => {
                if s.decoder.is_none() {
                    s.receiver = if server { Side::Server } else { Side::Client };
                    s.limit = limit.min(MAX_MESSAGE);
                    s.decoder = Some(Messages::for_receiver(s.receiver).with_limit(limit));
                }
            }
            Choice::Frame {
                b0,
                key,
                form,
                mut payload,
                pad,
            } => {
                if !s.eof {
                    payload.resize(payload.len() + pad as usize, b'a');
                    s.wire.extend(rfc::frame(b0, key, form, &payload));
                }
            }
            Choice::Raw(b) => {
                if !s.eof {
                    s.wire.extend(b);
                }
            }
            Choice::Show(n) => {
                s.shown = (s.shown + usize::from(n)).min(s.wire.len());
                self.pump(s);
            }
            Choice::Eof => {
                s.shown = s.wire.len();
                s.eof = true;
                self.pump(s);
            }
            Choice::Write {
                kind,
                code,
                payload,
                fragment,
                key,
            } => {
                let text = || String::from_utf8_lossy(&payload).into_owned();
                let message = match kind {
                    0 => Message::Text(text()),
                    1 => Message::Binary(payload.clone()),
                    2 => Message::Ping(payload.clone()),
                    3 => Message::Pong(payload.clone()),
                    4 => Message::Close(None),
                    _ => Message::Close(Some(Close {
                        code,
                        reason: text(),
                    })),
                };
                // 5.5: a control frame's payload is at most 125 octets, so
                // a Close reason at most 123; 7.4: only a code an
                // endpoint may send.
                let body = match &message {
                    Message::Close(Some(c)) => {
                        if rfc::code(c.code) == rfc::Code::Sendable {
                            Some(2 + c.reason.len())
                        } else {
                            None
                        }
                    }
                    Message::Close(None) => Some(0),
                    Message::Ping(p) | Message::Pong(p) => Some(p.len()),
                    _ => Some(0),
                };
                let allowed = body.is_some_and(|n| n <= 125);
                let fragment = usize::from(fragment);
                let made = match key {
                    Some(k) => message.to_masked_frames(fragment, || k),
                    None => message.to_frames(fragment, None),
                };
                // The endpoint sends only frames the RFC allows, and every
                // message it may send it can.
                // mutant: src/stdlib/protocols/websocket.rs:152 `matches!(code, 1000..=1003 | 1007..=1014 | 3000..=4999)` -> `matches!(code, 1000..=1003 | 1005..=1014 | 3000..=4999)`
                // input: seed-2
                // mutant: src/stdlib/protocols/websocket.rs:809 `n if n < 126 => out.push(masked | n as u8),` -> `n if n < 125 => out.push(masked | n as u8),`
                // input: seed-2
                // mutant: src/stdlib/protocols/websocket.rs:684 `opcode: if i == 0 {` -> `opcode: if i < 2 {`
                // input: seed-2
                match (made, allowed) {
                    (Ok(frames), true) => {
                        if let Err(why) = Self::written(&frames, &message, key.is_some(), fragment)
                        {
                            s.broken = Some(why);
                        }
                    }
                    (Err(_), false) => {}
                    (made, _) => {
                        s.broken = Some(format!(
                            "writing {message:?}: {made:?}, where the RFC {}",
                            if allowed { "allows it" } else { "forbids it" }
                        ));
                    }
                }
            }
            Choice::WriteFrame {
                fin,
                opcode,
                key,
                payload,
            } => {
                let op = match opcode % 6 {
                    0 => Opcode::Continuation,
                    1 => Opcode::Text,
                    2 => Opcode::Binary,
                    3 => Opcode::Close,
                    4 => Opcode::Ping,
                    _ => Opcode::Pong,
                };
                let frame = Frame {
                    fin,
                    opcode: op,
                    mask: key,
                    payload: payload.clone(),
                };
                let n = op.to_u8();
                let close_ok = match payload.len() {
                    0 => true,
                    1 => false,
                    _ => {
                        rfc::code(u16::from_be_bytes([payload[0], payload[1]]))
                            == rfc::Code::Sendable
                            && rfc::is_utf8(&payload[2..])
                    }
                };
                let allowed =
                    !rfc::control(n) || (fin && payload.len() <= 125 && (n != 0x8 || close_ok));
                // A frame the endpoint writes is section 5.2's layout of
                // its fields, with the shortest length (5.2) and the
                // payload masked by 5.3; a control frame it may not send
                // (5.5, 5.5.1) it refuses.
                // mutant: src/stdlib/protocols/websocket.rs:785 `|| opcode.is_control() && (!fin || payload.len() > MAX_CONTROL_PAYLOAD)` -> `|| opcode.is_control() && payload.len() > MAX_CONTROL_PAYLOAD`
                // input: seed-2
                // mutant: src/stdlib/protocols/websocket.rs:806 `out.push(if fin { 0x80 } else { 0 } | opcode.to_u8());` -> `out.push(if fin { 0x80 } else { 0 } | opcode.to_u8() | 0x40);`
                // input: seed-2
                match (Wire::to_bytes(&frame), allowed) {
                    (Ok(bytes), true) => {
                        let h = rfc::head(&bytes);
                        let minimal = match h.len {
                            Some((n, 7)) => n < 126,
                            Some((n, 16)) => n >= 126,
                            Some((n, 64)) => n > 0xffff && n >> 63 == 0,
                            _ => false,
                        };
                        let body = h.size.and_then(|at| bytes.get(at..));
                        let payload_seen = match (body, h.key) {
                            (Some(b), Some(k)) => Some(rfc::unmask(b, k)),
                            (Some(b), None) => Some(b.to_vec()),
                            _ => None,
                        };
                        if h.fin() != Some(fin)
                            || h.rsv() != Some(0)
                            || h.opcode() != Some(n)
                            || h.key != key
                            || h.masked() != Some(key.is_some())
                            || !minimal
                            || h.len.map(|(n, _)| n) != Some(payload.len() as u64)
                            || payload_seen.as_deref() != Some(payload.as_slice())
                        {
                            s.broken = Some(format!("wrote {frame:?} as {bytes:02x?}"));
                        }
                    }
                    (Err(_), false) => {}
                    (made, _) => {
                        s.broken = Some(format!(
                            "writing {frame:?}: {made:?}, where the RFC {}",
                            if allowed { "allows it" } else { "forbids it" }
                        ));
                    }
                }
            }
        }
    }

    fn check(&self, s: &State) -> Result<(), String> {
        if let Some(why) = &s.broken {
            return Err(why.clone());
        }
        let Some(decoder) = &s.decoder else {
            return Ok(());
        };
        if s.run == Run::Failed {
            return Ok(());
        }
        // `Assembly.tla`'s `RetainedWithinLimit` and `HeldTracks`: the
        // message in progress is the reference's, held within the limit,
        // and `held` is its allocation.
        // mutant: src/stdlib/protocols/websocket.rs:730 `let to = self.data.capacity().saturating_mul(2).min(limit).max(want);` -> `let to = self.data.capacity().saturating_mul(2).max(want);`
        // input: seed-3
        // mutant: src/stdlib/protocols/websocket.rs:1089 `self.partial.as_ref().map_or(0, |p| p.data.capacity())` -> `self.partial.as_ref().map_or(0, |p| p.data.len())`
        // input: seed-3
        let snap = decoder.snapshot();
        let held = decoder.held();
        let partial = snap.partial.as_ref();
        if held > decoder.limit()
            || partial.map_or(0, |p| p.capacity) != held
            || partial.is_some_and(|p| p.capacity > s.limit)
        {
            return Err(format!(
                "holds {held} octets ({:?} allocated) under a limit of {}",
                partial.map(|p| p.capacity),
                s.limit
            ));
        }
        let mine = s.reference.message.as_ref();
        if partial.map(|p| (p.opcode.to_u8(), &p.data)) != mine.map(|(op, d)| (*op, d))
            || snap.closed != s.reference.closed
        {
            return Err(format!(
                "holds {partial:?}, closed {}, where the RFC has {mine:?}, closed {}",
                snap.closed, s.reference.closed
            ));
        }
        Ok(())
    }

    fn key(&self, s: &State) -> Key {
        Key {
            begun: s.decoder.as_ref().map(|_| (s.receiver, s.limit)),
            decoder: s.decoder.as_ref().map(Messages::snapshot),
            unread: s.wire[s.used..].to_vec(),
            shown: s.shown - s.used,
            eof: s.eof,
            run: s.run,
            reference: s.reference.clone(),
            broken: s.broken.clone(),
        }
    }
}

pub fn run(data: &[u8]) {
    crate::spec::run(&WebSocket, data);
}

/// Inputs that reach every check.
pub fn seeds() -> Vec<Vec<u8>> {
    let k = Some([0x37, 0xfa, 0x21, 0x3d]);
    let frame = |b0: u8, key: Option<[u8; 4]>, payload: &[u8]| Choice::Frame {
        b0,
        key,
        form: 0,
        payload: payload.to_vec(),
        pad: 0,
    };
    let server = Choice::Begin {
        server: true,
        limit: MAX_MESSAGE,
    };
    let all = Choice::Show(u16::MAX);
    let mut seeds = vec![Vec::new()];
    // seed-1: a server reads section 5.7's masked "Hello", binary that is
    // not UTF-8, a ping inside a fragmented text message, its end, a Close
    // with a reason, and a frame after the Close.
    seeds.push(spell(&[
        server.clone(),
        frame(0x81, k, b"Hello"),
        frame(0x82, k, &[0xff, 0xfe]),
        frame(0x01, k, b"Hel"),
        frame(0x89, k, b"ping"),
        frame(0x80, k, b"lo"),
        frame(0x88, k, &[0x03, 0xe8, b'o', b'k']),
        frame(0x81, k, b"after"),
        all.clone(),
    ]));
    // seed-2: the endpoint writes messages and frames, allowed and not.
    let write = |kind: u8, code: u16, payload: &[u8], fragment: u16, key| Choice::Write {
        kind,
        code,
        payload: payload.to_vec(),
        fragment,
        key,
    };
    let write_frame = |fin: bool, opcode: u8, key, payload: &[u8]| Choice::WriteFrame {
        fin,
        opcode,
        key,
        payload: payload.to_vec(),
    };
    seeds.push(spell(&[
        server.clone(),
        write(0, 0, &[b'x'; 300], 7, k),
        write(1, 0, &[1; 130], 0, None),
        write(1, 0, &[2; 125], 1000, None),
        write(5, 1005, b"no", 0, None),
        write(5, 1000, b"bye", 0, k),
        write(5, 4999, &[b'r'; 124], 0, None),
        write(2, 0, &[0; 126], 0, None),
        write(3, 0, b"pong", 0, k),
        write(4, 0, b"", 0, None),
        write_frame(false, 4, None, b"x"),
        write_frame(true, 2, k, &[9; 200]),
        write_frame(true, 1, None, &[9; 125]),
        write_frame(true, 3, None, &[0x03, 0xed]),
        write_frame(false, 0, k, b"more"),
    ]));
    // seed-3: a client with a limit of 12 reads a binary message of 4, 1,
    // 4 and 3 octets with an 11-octet ping inside it, one octet at a time,
    // and the stream ends before the message does.
    let mut steps = vec![
        Choice::Begin {
            server: false,
            limit: 12,
        },
        frame(0x02, None, b"abcd"),
        frame(0x00, None, b"e"),
        frame(0x89, None, &[b'p'; 11]),
        frame(0x00, None, b"fghi"),
        frame(0x00, None, b"jkl"),
    ];
    steps.extend(std::iter::repeat_n(Choice::Show(1), 42));
    steps.push(Choice::Eof);
    seeds.push(spell(&steps));
    // seed-4 to seed-20: a server reads one frame each, most of which it
    // must refuse.
    let form = |b0: u8, form: u8, payload: &[u8], pad: u32| Choice::Frame {
        b0,
        key: k,
        form,
        payload: payload.to_vec(),
        pad,
    };
    let one: Vec<Vec<Choice>> = vec![
        // 4: a reserved bit; 5: a reserved opcode; 6: a fragmented ping;
        // 7: an unmasked frame; 8: a continuation with no message.
        vec![frame(0xc1, k, b"rsv")],
        vec![frame(0x83, k, b"op")],
        vec![frame(0x09, k, b"frag ping")],
        vec![frame(0x81, None, b"unmasked")],
        vec![frame(0x80, k, b"lonely")],
        // 9: text that is not UTF-8; 10: a one-octet Close body; 11: a
        // Close with 1005; 12: a Close reason that is not UTF-8.
        vec![frame(0x81, k, &[0xce, 0xba, 0xcf, 0x83, 0xff])],
        vec![frame(0x88, k, &[0x03])],
        vec![frame(0x88, k, &[0x03, 0xed])],
        vec![frame(0x88, k, &[0x03, 0xe8, 0xff])],
        // 13: a 16-bit length under 126; 14: a 64-bit length with its top
        // bit set; 15: a ping of 126 octets; 16: a new text message
        // inside one.
        vec![form(0x82, 1, b"short", 0)],
        vec![form(0x82, 3, b"top", 0)],
        vec![form(0x89, 0, b"", 126)],
        vec![frame(0x01, k, b"a"), frame(0x81, k, b"b")],
        // 17: text split inside a character, then a character that cannot
        // follow; 18: a client reads a masked frame; 19: a Close with a
        // reserved code; 20: a Close with a registered one, and a binary
        // frame of 65,600 octets before it.
        vec![
            frame(0x01, k, &[0xe2, 0x82]),
            frame(0x80, k, &[0x41]),
            Choice::Show(1),
        ],
        vec![frame(0x81, k, b"x")],
        vec![frame(0x88, k, &[0x07, 0xd0])],
        vec![form(0x82, 0, b"big", 65_597), frame(0x88, k, &[0x03, 0xf4])],
    ];
    for (i, mut steps) in one.into_iter().enumerate() {
        let begin = if i == 14 {
            Choice::Begin {
                server: false,
                limit: MAX_MESSAGE,
            }
        } else {
            server.clone()
        };
        steps.insert(0, begin);
        steps.push(all.clone());
        seeds.push(spell(&steps));
    }
    seeds
}

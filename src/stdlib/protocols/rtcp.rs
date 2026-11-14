//! RTCP: reading and writing RTP control packets, with no I/O.
//!
//! Packet and compound-datagram types implement `Wire`, and
//! `codec::Frames<Frame>` decodes RFC 4571 stream envelopes. There is no media
//! session, report scheduler, server layer, live transport, or SRTCP cryptography.
//!
//! RTCP travels beside RTP media and says how the media is doing. Senders
//! and receivers send reports on loss and jitter, name themselves in source
//! descriptions (SDES), say goodbye (BYE), and ask for lost packets, new
//! pictures or lower bitrates in feedback messages. It runs over UDP, on
//! the RTP port plus one, or on the RTP port itself when the two ends agree
//! to mux them. This module follows RFC 3550 (RTP and RTCP), RFC 4585 (the
//! feedback messages), RFC 5104 (FIR, TMMBR and TMMBN), RFC 3611 (extended
//! reports), RFC 5761 and RFC 7983 (telling packets apart on one port),
//! RFC 4571 (RTP and RTCP over a byte stream), and
//! draft-alvestrand-rmcat-remb (REMB).
//!
//! An RTCP datagram holds one or more packets back to back, each behind a
//! 4-byte common header: the version, a padding flag, a 5-bit count, the
//! packet type and the length in 32-bit words, less one. RFC 3550 calls
//! such a datagram a compound packet and sets rules for it. It starts with
//! a sender or receiver report, an SDES CNAME comes right after the
//! reports, and only its last packet may carry padding. RFC 4585 adds that
//! feedback comes after the reports and SDES. [`Datagram`] holds the
//! packets. [`Compound`] also
//! checks those rules. [`check_compound`] checks packets before sending.
//! This module also reads TMMBR, TMMBN, FIR, REMB and extended reports.
//!
//! Nothing here reads a socket. A world that plays a media server takes
//! each UDP datagram it receives, tells RTP from RTCP and from STUN or DTLS
//! with [`classify`], reads the RTCP with [`Compound::parse`], and sends the
//! bytes of what it answers. Over TCP, [`Stream<codec::Frames<Frame>>`](fictionet::stdlib::codec::Stream)
//! splits the stream into datagrams. [`Frame`] supplies the length prefix
//! when writing. Report contents and responses to NACK or PLI belong to
//! world code. SRTCP encryption is not handled here.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. Writers return an [`Error`] rather than write
//! bytes a reader would refuse or read back as something else.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::rtcp::{
//!     Body, Demux, Nack, Packet, PayloadFeedback, PayloadMessage, ReceiverReport, SdesChunk, SdesItem,
//!     TransportFeedback, TransportMessage, classify, sdes, Compound,
//! };
//!
//! // A receiver with nothing to report yet names itself and asks for a
//! // new picture.
//! let packets: Vec<Packet> = vec![
//!     Body::ReceiverReport(ReceiverReport { ssrc: 0xaaaa_aaaa, reports: vec![], extension: vec![] }).into(),
//!     Body::SourceDescription(vec![SdesChunk {
//!         ssrc: 0xaaaa_aaaa,
//!         items: vec![SdesItem { kind: sdes::CNAME, text: b"agent".to_vec() }],
//!     }])
//!     .into(),
//!     Body::PayloadFeedback(PayloadFeedback {
//!         sender_ssrc: 0xaaaa_aaaa,
//!         media_ssrc: 0x1234_5678,
//!         message: PayloadMessage::Pli,
//!     })
//!     .into(),
//! ];
//! let bytes = Compound(packets.clone()).to_bytes().unwrap();
//! // An 8-byte receiver report, a 16-byte SDES packet, then a 12-byte PLI.
//! assert_eq!(bytes.len(), 36);
//! assert_eq!(&bytes[..4], &[0x80, 201, 0, 1]);
//! assert_eq!(&bytes[24..28], &[0x81, 206, 0, 2]);
//! assert_eq!(classify(&bytes), Demux::Rtcp);
//! assert_eq!(Compound::parse(&bytes), Ok(Compound(packets)));
//!
//! // A NACK for sequence 100, and 102 from its bitmask.
//! let nack = Nack { pid: 100, blp: 0b10 };
//! assert_eq!(nack.lost(), vec![100, 102]);
//! let feedback = TransportFeedback { sender_ssrc: 1, media_ssrc: 2, message: TransportMessage::Nack(vec![nack]) };
//! let bytes = Packet::from(Body::TransportFeedback(feedback)).to_bytes().unwrap();
//! assert_eq!(bytes, [0x81, 205, 0, 3, 0, 0, 0, 1, 0, 0, 0, 2, 0, 100, 0, 2]);
//! ```

/// The RTP version every packet carries, in its top two bits.
pub const VERSION: u8 = 2;
/// The length of the common header in front of every RTCP packet.
pub const HEADER_LEN: usize = 4;
/// The longest datagram [`Datagram::parse`] reads and [`Datagram::write`]
/// writes: the most a UDP datagram holds.
pub const MAX_DATAGRAM: usize = 65535;
/// The longest single packet, header included: the longest whole number of
/// 32-bit words a datagram holds.
pub const MAX_PACKET: usize = 65532;
/// The most report blocks, SDES chunks, BYE sources, or the highest
/// subtype or feedback message type, the 5-bit count field holds.
pub const MAX_COUNT: usize = 31;
/// The length of one report block in a sender or receiver report.
pub const REPORT_BLOCK_LEN: usize = 24;
/// The longest SDES item text or BYE reason, in bytes.
pub const MAX_TEXT: usize = 255;
/// The most SSRCs one REMB message may list.
pub const MAX_REMB_SSRCS: usize = 255;
/// The lowest cumulative loss a report block holds, in 24 signed bits.
pub const MIN_CUMULATIVE_LOST: i32 = -(1 << 23);
/// The highest cumulative loss a report block holds.
pub const MAX_CUMULATIVE_LOST: i32 = (1 << 23) - 1;
/// The longest datagram an RFC 4571 frame carries: its length field is 16
/// bits.
pub const MAX_FRAME: usize = 65535;

/// RTCP packet types.
pub mod packet_type {
    /// Sender report (RFC 3550).
    pub const SR: u8 = 200;
    /// Receiver report (RFC 3550).
    pub const RR: u8 = 201;
    /// Source description (RFC 3550).
    pub const SDES: u8 = 202;
    /// Goodbye (RFC 3550).
    pub const BYE: u8 = 203;
    /// Application-defined (RFC 3550).
    pub const APP: u8 = 204;
    /// Transport-layer feedback (RFC 4585).
    pub const RTPFB: u8 = 205;
    /// Payload-specific feedback (RFC 4585).
    pub const PSFB: u8 = 206;
    /// Extended report (RFC 3611).
    pub const XR: u8 = 207;
}

/// SDES item types from RFC 3550. Other numbers are kept by number.
pub mod sdes {
    /// Ends a chunk's items. Never an item's own type.
    pub const END: u8 = 0;
    /// Canonical name, such as `user@host`. Every compound packet carries
    /// one.
    pub const CNAME: u8 = 1;
    /// The user's name.
    pub const NAME: u8 = 2;
    /// An email address.
    pub const EMAIL: u8 = 3;
    /// A phone number.
    pub const PHONE: u8 = 4;
    /// Where the user is.
    pub const LOC: u8 = 5;
    /// The application or tool's name and version.
    pub const TOOL: u8 = 6;
    /// A notice or status.
    pub const NOTE: u8 = 7;
    /// A private extension: a prefix length, the prefix, then a value.
    pub const PRIV: u8 = 8;
}

/// Transport-layer feedback message types (the FMT field of a
/// [`packet_type::RTPFB`] packet) this module reads by name.
pub mod rtpfb {
    /// Generic NACK (RFC 4585).
    pub const NACK: u8 = 1;
    /// Temporary maximum media stream bitrate request (RFC 5104).
    pub const TMMBR: u8 = 3;
    /// Temporary maximum media stream bitrate notification (RFC 5104).
    pub const TMMBN: u8 = 4;
}

/// Payload-specific feedback message types (the FMT field of a
/// [`packet_type::PSFB`] packet) this module reads by name.
pub mod psfb {
    /// Picture loss indication (RFC 4585).
    pub const PLI: u8 = 1;
    /// Slice loss indication (RFC 4585).
    pub const SLI: u8 = 2;
    /// Reference picture selection indication (RFC 4585).
    pub const RPSI: u8 = 3;
    /// Full intra request (RFC 5104).
    pub const FIR: u8 = 4;
    /// Application layer feedback (RFC 4585), which carries REMB.
    pub const AFB: u8 = 15;
}

/// Extended report block types from RFC 3611.
pub mod xr {
    /// Loss run-length encoding.
    pub const LOSS_RLE: u8 = 1;
    /// Duplicate run-length encoding.
    pub const DUPLICATE_RLE: u8 = 2;
    /// Packet receipt times.
    pub const PACKET_RECEIPT_TIMES: u8 = 3;
    /// Receiver reference time: a receiver's NTP timestamp.
    pub const RECEIVER_REFERENCE_TIME: u8 = 4;
    /// Delay since last receiver report: the answer to a reference time.
    pub const DLRR: u8 = 5;
    /// Statistics summary.
    pub const STATISTICS_SUMMARY: u8 = 6;
    /// VoIP metrics.
    pub const VOIP_METRICS: u8 = 7;
}

use fictionet::stdlib::codec::Frames;
use fictionet::stdlib::codec::{Decode, Step, Wire, be16, be32};

/// One RTCP packet: what it carries, and how many bytes of padding follow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The packet's type and contents.
    pub body: Body,
    /// Bytes of padding after the contents, the last of which holds their
    /// number. 0 means no padding and a clear padding flag. It is a
    /// multiple of 4 (RFC 3550 section 6.4.1), and the contents fill whole
    /// 32-bit words. A REMB never carries padding.
    pub padding: u8,
}

impl From<Body> for Packet {
    fn from(body: Body) -> Packet {
        Packet { body, padding: 0 }
    }
}

/// What an RTCP packet carries, by packet type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// Type 200: a sender's report.
    SenderReport(SenderReport),
    /// Type 201: a receiver's report.
    ReceiverReport(ReceiverReport),
    /// Type 202: source descriptions, at most [`MAX_COUNT`] chunks.
    SourceDescription(Vec<SdesChunk>),
    /// Type 203: sources leaving the session.
    Bye(Bye),
    /// Type 204: an application-defined packet.
    App(App),
    /// Type 205: transport-layer feedback.
    TransportFeedback(TransportFeedback),
    /// Type 206: payload-specific feedback.
    PayloadFeedback(PayloadFeedback),
    /// Type 207: an extended report.
    ExtendedReport(ExtendedReport),
    /// Any other packet type, with its count field and contents unread.
    Other {
        /// The packet type: any but 200 to 207.
        packet_type: u8,
        /// The 5-bit count field.
        count: u8,
        /// The contents after the header, padding left out: whole 32-bit
        /// words.
        data: Vec<u8>,
    },
}

/// A sender report: what a source has sent, and how it hears others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SenderReport {
    /// The sender's SSRC.
    pub ssrc: u32,
    /// The wall-clock time the report was sent, as a 64-bit NTP timestamp.
    pub ntp_timestamp: u64,
    /// The same time in the RTP timestamp's units.
    pub rtp_timestamp: u32,
    /// RTP packets sent so far.
    pub packet_count: u32,
    /// Payload bytes sent so far.
    pub octet_count: u32,
    /// Reports on sources heard, at most [`MAX_COUNT`].
    pub reports: Vec<ReportBlock>,
    /// A profile-specific extension: whole 32-bit words.
    pub extension: Vec<u8>,
}

/// A receiver report: how a source that does not send hears others.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiverReport {
    /// The reporter's SSRC.
    pub ssrc: u32,
    /// Reports on sources heard, at most [`MAX_COUNT`].
    pub reports: Vec<ReportBlock>,
    /// A profile-specific extension: whole 32-bit words.
    pub extension: Vec<u8>,
}

/// One report block: how the reporter hears one source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportBlock {
    /// The source reported on.
    pub ssrc: u32,
    /// The share of packets lost since the last report, in 256ths.
    pub fraction_lost: u8,
    /// Packets lost in all, from [`MIN_CUMULATIVE_LOST`] to
    /// [`MAX_CUMULATIVE_LOST`]. Duplicates can make it negative.
    pub cumulative_lost: i32,
    /// The highest sequence number received, with the count of wraps in
    /// the top 16 bits.
    pub highest_sequence: u32,
    /// Interarrival jitter, in RTP timestamp units.
    pub jitter: u32,
    /// The middle 32 bits of the last sender report's NTP timestamp.
    pub last_sr: u32,
    /// The time since that sender report, in 65536ths of a second.
    pub delay_since_last_sr: u32,
}

/// One SDES chunk: items that describe one source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SdesChunk {
    /// The source described.
    pub ssrc: u32,
    /// Its items, in order.
    pub items: Vec<SdesItem>,
}

/// One SDES item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SdesItem {
    /// The item type, from [`sdes`] or any other number but 0.
    pub kind: u8,
    /// The item's text, at most [`MAX_TEXT`] bytes. RFC 3550 says UTF-8,
    /// but any bytes are kept. A [`sdes::PRIV`] item's text is a prefix
    /// length, the prefix and the value, and the prefix must fit.
    pub text: Vec<u8>,
}

impl SdesItem {
    /// Whether the item's text fits its type: a [`sdes::PRIV`] item needs
    /// a prefix length that fits. Any text fits other types.
    fn layout_ok(&self) -> bool {
        self.kind != sdes::PRIV || self.priv_parts().is_some()
    }

    /// A [`sdes::PRIV`] item's prefix and value. `None` for any other
    /// type, or when the prefix length runs past the text.
    pub fn priv_parts(&self) -> Option<(&[u8], &[u8])> {
        if self.kind != sdes::PRIV {
            return None;
        }
        let (&n, rest) = self.text.split_first()?;
        let n = usize::from(n);
        if n > rest.len() {
            return None;
        }
        Some(rest.split_at(n))
    }
}

/// A BYE: sources leaving the session, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bye {
    /// The sources leaving, at most [`MAX_COUNT`].
    pub sources: Vec<u32>,
    /// The reason, at most [`MAX_TEXT`] bytes. `None` leaves the field out,
    /// which is not the same packet as an empty reason.
    pub reason: Option<Vec<u8>>,
}

/// An application-defined packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct App {
    /// The subtype, 0 to 31, in the count field.
    pub subtype: u8,
    /// The sender's SSRC.
    pub ssrc: u32,
    /// The four-character name of the application.
    pub name: [u8; 4],
    /// Application data: whole 32-bit words.
    pub data: Vec<u8>,
}

/// A transport-layer feedback message (RFC 4585, type 205).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransportFeedback {
    /// The SSRC of the source sending the feedback.
    pub sender_ssrc: u32,
    /// The SSRC of the media source it is about. TMMBR and TMMBN do not
    /// use it: they name sources in their entries, writers refuse any
    /// value but 0, and readers read it as 0 (RFC 5104 sections 4.2.1.2
    /// and 4.2.2.2).
    pub media_ssrc: u32,
    /// The message.
    pub message: TransportMessage,
}

/// A transport-layer feedback message, by its FMT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransportMessage {
    /// FMT 1: packets the receiver asks to be sent again. At least one.
    Nack(Vec<Nack>),
    /// FMT 3: bitrate limits a receiver asks for. At least one.
    Tmmbr(Vec<Tmmb>),
    /// FMT 4: bitrate limits a sender has accepted. May be empty.
    Tmmbn(Vec<Tmmb>),
    /// Any other FMT, with its feedback control information unread.
    Other {
        /// The FMT: 0 to 31, but not 1, 3 or 4.
        fmt: u8,
        /// The feedback control information: whole 32-bit words.
        fci: Vec<u8>,
    },
}

/// One generic NACK entry: a lost packet and a mask of 16 more.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Nack {
    /// The sequence number of a lost packet.
    pub pid: u16,
    /// Bit `i` set means packet `pid + i + 1` was lost too.
    pub blp: u16,
}

impl Nack {
    /// Every sequence number this entry says was lost, in order. Sequence
    /// numbers wrap at 65536.
    pub fn lost(&self) -> Vec<u16> {
        let mut out = vec![self.pid];
        for i in 0..16u16 {
            if self.blp >> i & 1 == 1 {
                out.push(self.pid.wrapping_add(i + 1));
            }
        }
        out
    }

    /// Entries that ask for every sequence number in `lost`, at most one
    /// entry per number. A number from 1 to 16 past the current entry's
    /// `pid` goes in its mask. Any other starts a new entry. Sorted input,
    /// with wraps at 65536 in order, gives the fewest entries.
    pub fn from_lost(lost: &[u16]) -> Vec<Nack> {
        let mut out: Vec<Nack> = Vec::new();
        for &seq in lost {
            match out.last_mut() {
                Some(n) if (1..=16).contains(&seq.wrapping_sub(n.pid)) => {
                    n.blp |= 1 << (seq.wrapping_sub(n.pid) - 1);
                }
                _ => out.push(Nack { pid: seq, blp: 0 }),
            }
        }
        out
    }
}

/// One TMMBR or TMMBN entry: a bitrate limit. The bitrate is
/// `mantissa * 2^exponent` bits per second.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tmmb {
    /// In a TMMBR, the media sender the limit is for. In a TMMBN, the
    /// limit's owner: the participant that asked for it, usually a
    /// receiver (RFC 5104 sections 4.2.1.1 and 4.2.2.1).
    pub ssrc: u32,
    /// The bitrate's exponent, 0 to 63.
    pub exponent: u8,
    /// The bitrate's mantissa, below 2^17.
    pub mantissa: u32,
    /// The measured per-packet overhead in bytes, below 512.
    pub overhead: u16,
}

impl Tmmb {
    /// The bitrate limit in bits per second, at most `u64::MAX`.
    pub fn bitrate(&self) -> u64 {
        bitrate(self.mantissa, self.exponent)
    }

    /// An entry with `ssrc` and a limit of `bps`, rounded down to what 17
    /// bits of mantissa hold. For a TMMBR, `ssrc` is the media sender to
    /// limit. For a TMMBN, it is the limit's owner.
    pub fn with_bitrate(ssrc: u32, bps: u64, overhead: u16) -> Tmmb {
        let (exponent, mantissa) = split_bitrate(bps, 17);
        Tmmb {
            ssrc,
            exponent,
            mantissa,
            overhead,
        }
    }
}

/// A payload-specific feedback message (RFC 4585, type 206).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadFeedback {
    /// The SSRC of the source sending the feedback.
    pub sender_ssrc: u32,
    /// The SSRC of the media source it is about. FIR and REMB do not use
    /// it: writers refuse any value but 0, and readers read it as 0 (RFC
    /// 5104 section 4.3.1.2, draft-alvestrand-rmcat-remb section 2.2).
    pub media_ssrc: u32,
    /// The message.
    pub message: PayloadMessage,
}

/// A payload-specific feedback message, by its FMT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PayloadMessage {
    /// FMT 1: the receiver lost a picture and wants a new one.
    Pli,
    /// FMT 2: macroblocks lost. At least one entry.
    Sli(Vec<Sli>),
    /// FMT 3: the reference picture the receiver has.
    Rpsi(Rpsi),
    /// FMT 4: a request for a full intra picture. At least one entry.
    Fir(Vec<Fir>),
    /// FMT 15 with `REMB` first: a receiver's estimated maximum bitrate.
    /// FMT 15 that starts with `REMB` but does not fit one is malformed.
    Remb(Remb),
    /// FMT 15 with anything else: application layer feedback, unread.
    /// Whole 32-bit words that do not start with `REMB`.
    Afb(Vec<u8>),
    /// Any other FMT, with its feedback control information unread.
    Other {
        /// The FMT: 0 to 31, but not 1, 2, 3, 4 or 15.
        fmt: u8,
        /// The feedback control information: whole 32-bit words.
        fci: Vec<u8>,
    },
}

/// One slice loss entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sli {
    /// The first lost macroblock, below 8192.
    pub first: u16,
    /// How many macroblocks were lost, below 8192.
    pub number: u16,
    /// The low 6 bits of the picture's ID, below 64.
    pub picture_id: u8,
}

/// A reference picture selection indication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rpsi {
    /// The RTP payload type the bit string is for, below 128.
    pub payload_type: u8,
    /// How many bits at the end of `data` are padding, not part of the
    /// bit string: below 32, at most `8 * data.len()`, and all zero (RFC
    /// 4585 section 6.3.3.2).
    pub padding_bits: u8,
    /// The codec's bit string and its padding. With the 2 bytes before
    /// it, whole 32-bit words.
    pub data: Vec<u8>,
}

/// One full intra request entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fir {
    /// The media source asked for a new picture.
    pub ssrc: u32,
    /// A sequence number the requester raises with each new request, so a
    /// repeat can be told from a new one.
    pub sequence: u8,
}

/// A receiver estimated maximum bitrate message. The bitrate is
/// `mantissa * 2^exponent` bits per second.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Remb {
    /// The bitrate's exponent, 0 to 63.
    pub exponent: u8,
    /// The bitrate's mantissa, below 2^18.
    pub mantissa: u32,
    /// The sources the estimate is for: at least one, at most
    /// [`MAX_REMB_SSRCS`].
    pub ssrcs: Vec<u32>,
}

impl Remb {
    /// The estimated bitrate in bits per second, at most `u64::MAX`.
    pub fn bitrate(&self) -> u64 {
        bitrate(self.mantissa, self.exponent)
    }

    /// An estimate of `bps` for `ssrcs`, rounded down to what 18 bits of
    /// mantissa hold.
    pub fn with_bitrate(bps: u64, ssrcs: Vec<u32>) -> Remb {
        let (exponent, mantissa) = split_bitrate(bps, 18);
        Remb {
            exponent,
            mantissa,
            ssrcs,
        }
    }
}

/// An extended report (RFC 3611): blocks typed by number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtendedReport {
    /// The reporter's SSRC.
    pub ssrc: u32,
    /// The report blocks, in order.
    pub blocks: Vec<XrBlock>,
}

/// One extended report block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XrBlock {
    /// The block type, from [`xr`] or any other number.
    pub block_type: u8,
    /// The byte after the type, whose meaning depends on it. It is
    /// reserved in receiver reference time, DLRR and VoIP metrics blocks:
    /// writers refuse any value but 0, and readers read it as 0.
    pub type_specific: u8,
    /// The block's contents after its 4-byte header: whole 32-bit words.
    /// RFC 3611 sets the length of the types in [`xr`]: at least 8 bytes
    /// for types 1 to 3, 8 for a receiver reference time, a multiple of
    /// 12 for a DLRR, 36 for a statistics summary and 32 for VoIP
    /// metrics. Other types may hold any number of words.
    pub data: Vec<u8>,
}

/// One DLRR sub-block: the answer to one receiver's reference time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DlrrItem {
    /// The receiver that sent the reference time.
    pub ssrc: u32,
    /// The middle 32 bits of its NTP timestamp.
    pub last_rr: u32,
    /// The time since it came, in 65536ths of a second.
    pub delay_since_last_rr: u32,
}

impl XrBlock {
    /// A receiver reference time block holding `ntp_timestamp`.
    pub fn receiver_reference_time(ntp_timestamp: u64) -> XrBlock {
        XrBlock {
            block_type: xr::RECEIVER_REFERENCE_TIME,
            type_specific: 0,
            data: ntp_timestamp.to_be_bytes().to_vec(),
        }
    }

    /// A receiver reference time block's NTP timestamp. `None` for any
    /// other block, or one of the wrong length.
    pub fn ntp_timestamp(&self) -> Option<u64> {
        if self.block_type != xr::RECEIVER_REFERENCE_TIME {
            return None;
        }
        let b: [u8; 8] = self.data.as_slice().try_into().ok()?;
        Some(u64::from_be_bytes(b))
    }

    /// A DLRR block holding `items`. Refuses a block that cannot fit in a packet.
    pub fn dlrr(items: &[DlrrItem]) -> Result<XrBlock, Error> {
        let len = items.len().checked_mul(12).ok_or(Error::Unwritable)?;
        // Include the RTCP header, SSRC, and block header.
        let packet_len = len.checked_add(12).ok_or(Error::Unwritable)?;
        if packet_len > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        let mut data = Vec::new();
        data.try_reserve_exact(len).map_err(|_| Error::Unwritable)?;
        for i in items {
            data.extend_from_slice(&i.ssrc.to_be_bytes());
            data.extend_from_slice(&i.last_rr.to_be_bytes());
            data.extend_from_slice(&i.delay_since_last_rr.to_be_bytes());
        }
        Ok(XrBlock {
            block_type: xr::DLRR,
            type_specific: 0,
            data,
        })
    }

    /// A DLRR block's items. `None` for any other block, or one whose
    /// length is not a whole number of items.
    pub fn dlrr_items(&self) -> Option<Vec<DlrrItem>> {
        if self.block_type != xr::DLRR || !self.data.len().is_multiple_of(12) {
            return None;
        }
        self.data
            .as_chunks::<12>()
            .0
            .iter()
            .map(|c| {
                Some(DlrrItem {
                    ssrc: be32(c, 0)?,
                    last_rr: be32(c, 4)?,
                    delay_since_last_rr: be32(c, 8)?,
                })
            })
            .collect()
    }
}

/// Why bytes are not RTCP packets this module can read, why packets break
/// a rule for compound packets, or why a value cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The datagram held no bytes.
    Empty,
    /// The datagram was longer than [`MAX_DATAGRAM`], or a header gave a
    /// packet longer than [`MAX_PACKET`]. Holds that length.
    TooLong(usize),
    /// A header, or the length it gives, ran past the end of the datagram,
    /// or the input ended before a complete RFC 4571 envelope.
    Truncated,
    /// The version was not 2; holds what it was.
    Version(u8),
    /// The padding flag was set, but the last byte said 0 bytes of
    /// padding, a number that is not a multiple of 4, or more than the
    /// packet holds.
    Padding,
    /// A packet's contents do not fit its type; holds the packet type.
    PacketContents(u8),
    /// A compound packet has no packets.
    NoPackets,
    /// The first packet of a compound packet is not a sender or receiver
    /// report; holds its packet type.
    FirstNotReport(u8),
    /// No SDES chunk right after the reports of a compound packet carries
    /// a CNAME item.
    NoCname,
    /// A packet other than the last of a compound packet carries padding.
    EarlyPadding,
    /// A feedback packet (RTPFB or PSFB) comes before a sender report,
    /// receiver report or SDES packet. RFC 4585 puts feedback after them.
    FeedbackOrder,
    /// Bytes follow the first packet or RFC 4571 envelope.
    Trailing,
    /// An RFC 4571 length prefix exceeds the configured payload limit.
    OverLimit {
        /// The declared payload length.
        length: usize,
        /// The maximum accepted payload length.
        limit: usize,
    },
    /// The value cannot be written without changing it.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Empty => f.write_str("an empty RTCP datagram"),
    Error::TooLong(n) => write!(f, "a {n}-byte datagram or packet, longer than UDP holds"),
    Error::Truncated => f.write_str("an RTCP packet runs past the end of the datagram"),
    Error::Version(v) => write!(f, "RTP version {v}, not 2"),
    Error::Padding => f.write_str("a padding count of 0 or more than the packet holds"),
    Error::PacketContents(t) => write!(f, "contents that do not fit RTCP packet type {t}"),
    Error::NoPackets => f.write_str("not a valid compound packet: no packets"),
    Error::FirstNotReport(t) => {
        write!(
            f,
            "not a valid compound packet: the first packet is type {t}, not SR or RR"
        )
    }
    Error::NoCname => f.write_str("not a valid compound packet: no SDES CNAME item"),
    Error::EarlyPadding => {
        f.write_str("not a valid compound packet: padding on a packet other than the last")
    }
    Error::FeedbackOrder => f.write_str(
        "not a valid compound packet: a feedback packet before a report or SDES packet",
    ),
    Error::Trailing => f.write_str("bytes follow the RTCP packet or RFC 4571 envelope"),
    Error::OverLimit { length, limit } => {
        write!(f, "RFC 4571 payload of {length} bytes, over {limit}")
    }
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

impl Body {
    /// The packet type this body is written with.
    pub fn packet_type(&self) -> u8 {
        match self {
            Body::SenderReport(_) => packet_type::SR,
            Body::ReceiverReport(_) => packet_type::RR,
            Body::SourceDescription(_) => packet_type::SDES,
            Body::Bye(_) => packet_type::BYE,
            Body::App(_) => packet_type::APP,
            Body::TransportFeedback(_) => packet_type::RTPFB,
            Body::PayloadFeedback(_) => packet_type::PSFB,
            Body::ExtendedReport(_) => packet_type::XR,
            Body::Other { packet_type, .. } => *packet_type,
        }
    }

    /// Whether this is a REMB, which never carries padding.
    fn is_remb(&self) -> bool {
        matches!(
            self,
            Body::PayloadFeedback(PayloadFeedback {
                message: PayloadMessage::Remb(_),
                ..
            })
        )
    }

    /// Reads contents `c`, padding left out, of a packet of type `pt` with
    /// count field `count`.
    fn parse(pt: u8, count: u8, c: &[u8]) -> Result<Body, Error> {
        let bad = Error::PacketContents(pt);
        let typed = (packet_type::SR..=packet_type::XR).contains(&pt);
        if typed && !c.len().is_multiple_of(4) {
            return Err(bad);
        }
        let n = usize::from(count);
        Ok(match pt {
            packet_type::SR => {
                if c.len() < 24 + n * REPORT_BLOCK_LEN {
                    return Err(bad);
                }
                Body::SenderReport(SenderReport {
                    ssrc: be32(c, 0).ok_or(bad)?,
                    ntp_timestamp: u64::from(be32(c, 4).ok_or(bad)?) << 32
                        | u64::from(be32(c, 8).ok_or(bad)?),
                    rtp_timestamp: be32(c, 12).ok_or(bad)?,
                    packet_count: be32(c, 16).ok_or(bad)?,
                    octet_count: be32(c, 20).ok_or(bad)?,
                    reports: report_blocks(&c[24..], n)?,
                    extension: c[24 + n * REPORT_BLOCK_LEN..].to_vec(),
                })
            }
            packet_type::RR => {
                if c.len() < 4 + n * REPORT_BLOCK_LEN {
                    return Err(bad);
                }
                Body::ReceiverReport(ReceiverReport {
                    ssrc: be32(c, 0).ok_or(bad)?,
                    reports: report_blocks(&c[4..], n)?,
                    extension: c[4 + n * REPORT_BLOCK_LEN..].to_vec(),
                })
            }
            packet_type::SDES => Body::SourceDescription(parse_sdes(c, n).ok_or(bad)?),
            packet_type::BYE => {
                if c.len() < 4 * n {
                    return Err(bad);
                }
                let sources = (0..n)
                    .map(|i| be32(c, 4 * i).ok_or(bad))
                    .collect::<Result<_, _>>()?;
                let rest = &c[4 * n..];
                let reason = match rest.split_first() {
                    None => None,
                    Some((&len, rest)) => {
                        let len = usize::from(len);
                        if len > rest.len() {
                            return Err(bad);
                        }
                        let (text, tail) = rest.split_at(len);
                        if tail.len() >= 4 || tail.iter().any(|&b| b != 0) {
                            return Err(bad);
                        }
                        Some(text.to_vec())
                    }
                };
                Body::Bye(Bye { sources, reason })
            }
            packet_type::APP => {
                if c.len() < 8 {
                    return Err(bad);
                }
                Body::App(App {
                    subtype: count,
                    ssrc: be32(c, 0).ok_or(bad)?,
                    name: [c[4], c[5], c[6], c[7]],
                    data: c[8..].to_vec(),
                })
            }
            packet_type::RTPFB => {
                if c.len() < 8 {
                    return Err(bad);
                }
                let fci = &c[8..];
                let mut media_ssrc = be32(c, 4).ok_or(bad)?;
                let message = match count {
                    rtpfb::NACK => {
                        if fci.is_empty() {
                            return Err(bad);
                        }
                        TransportMessage::Nack(
                            fci.as_chunks::<4>()
                                .0
                                .iter()
                                .map(|e| {
                                    Ok(Nack {
                                        pid: be16(e, 0).ok_or(bad)?,
                                        blp: be16(e, 2).ok_or(bad)?,
                                    })
                                })
                                .collect::<Result<_, Error>>()?,
                        )
                    }
                    rtpfb::TMMBR | rtpfb::TMMBN => {
                        if !fci.len().is_multiple_of(8) || (count == rtpfb::TMMBR && fci.is_empty())
                        {
                            return Err(bad);
                        }
                        let items = fci
                            .as_chunks::<8>()
                            .0
                            .iter()
                            .map(|e| {
                                let v = be32(e, 4).ok_or(bad)?;
                                Ok(Tmmb {
                                    ssrc: be32(e, 0).ok_or(bad)?,
                                    exponent: (v >> 26) as u8,
                                    mantissa: v >> 9 & 0x1_ffff,
                                    overhead: (v & 0x1ff) as u16,
                                })
                            })
                            .collect::<Result<_, Error>>()?;
                        // The media SSRC is unused, and ignored on reading.
                        media_ssrc = 0;
                        if count == rtpfb::TMMBR {
                            TransportMessage::Tmmbr(items)
                        } else {
                            TransportMessage::Tmmbn(items)
                        }
                    }
                    fmt => TransportMessage::Other {
                        fmt,
                        fci: fci.to_vec(),
                    },
                };
                Body::TransportFeedback(TransportFeedback {
                    sender_ssrc: be32(c, 0).ok_or(bad)?,
                    media_ssrc,
                    message,
                })
            }
            packet_type::PSFB => {
                if c.len() < 8 {
                    return Err(bad);
                }
                let fci = &c[8..];
                let mut media_ssrc = be32(c, 4).ok_or(bad)?;
                let message = match count {
                    psfb::PLI => {
                        if !fci.is_empty() {
                            return Err(bad);
                        }
                        PayloadMessage::Pli
                    }
                    psfb::SLI => {
                        if fci.is_empty() {
                            return Err(bad);
                        }
                        PayloadMessage::Sli(
                            fci.as_chunks::<4>()
                                .0
                                .iter()
                                .map(|e| {
                                    let v = be32(e, 0).ok_or(bad)?;
                                    Ok(Sli {
                                        first: (v >> 19) as u16,
                                        number: (v >> 6 & 0x1fff) as u16,
                                        picture_id: (v & 0x3f) as u8,
                                    })
                                })
                                .collect::<Result<_, Error>>()?,
                        )
                    }
                    psfb::RPSI => {
                        let [pb, pt, data @ ..] = fci else {
                            return Err(bad);
                        };
                        if !rpsi_padding_ok(*pb, data) {
                            return Err(bad);
                        }
                        // The bit above the payload type is ignored on reading.
                        PayloadMessage::Rpsi(Rpsi {
                            payload_type: pt & 0x7f,
                            padding_bits: *pb,
                            data: data.to_vec(),
                        })
                    }
                    psfb::FIR => {
                        if fci.is_empty() || !fci.len().is_multiple_of(8) {
                            return Err(bad);
                        }
                        // The media SSRC is unused, and ignored on reading.
                        media_ssrc = 0;
                        PayloadMessage::Fir(
                            fci.as_chunks::<8>()
                                .0
                                .iter()
                                .map(|e| {
                                    Ok(Fir {
                                        ssrc: be32(e, 0).ok_or(bad)?,
                                        sequence: e[4],
                                    })
                                })
                                .collect::<Result<_, Error>>()?,
                        )
                    }
                    psfb::AFB if fci.starts_with(REMB_ID) => {
                        // The media SSRC is unused, and ignored on reading.
                        media_ssrc = 0;
                        PayloadMessage::Remb(parse_remb(fci).ok_or(bad)?)
                    }
                    psfb::AFB => PayloadMessage::Afb(fci.to_vec()),
                    fmt => PayloadMessage::Other {
                        fmt,
                        fci: fci.to_vec(),
                    },
                };
                Body::PayloadFeedback(PayloadFeedback {
                    sender_ssrc: be32(c, 0).ok_or(bad)?,
                    media_ssrc,
                    message,
                })
            }
            packet_type::XR => {
                if c.len() < 4 {
                    return Err(bad);
                }
                let mut blocks = Vec::new();
                let mut pos = 4;
                while pos < c.len() {
                    // The header and the length it gives must fit.
                    let header = c.get(pos..pos + 4).ok_or(bad)?;
                    let len = 4 * (usize::from(be16(header, 2).ok_or(bad)?) + 1);
                    let block = c.get(pos..pos + len).ok_or(bad)?;
                    let (block_type, data) = (header[0], &block[4..]);
                    if !xr_layout_ok(block_type, data.len()) {
                        return Err(bad);
                    }
                    // A reserved byte after the type is ignored on reading.
                    let type_specific = if xr_reserved(block_type) {
                        0
                    } else {
                        header[1]
                    };
                    blocks.push(XrBlock {
                        block_type,
                        type_specific,
                        data: data.to_vec(),
                    });
                    pos += len;
                }
                Body::ExtendedReport(ExtendedReport {
                    ssrc: be32(c, 0).ok_or(bad)?,
                    blocks,
                })
            }
            _ => Body::Other {
                packet_type: pt,
                count,
                data: c.to_vec(),
            },
        })
    }

    /// The count field and contents this body is written with.
    fn encode(&self) -> Result<(u8, Vec<u8>), Error> {
        let mut out = Vec::new();
        let count = match self {
            Body::SenderReport(sr) => {
                out.extend_from_slice(&sr.ssrc.to_be_bytes());
                out.extend_from_slice(&sr.ntp_timestamp.to_be_bytes());
                out.extend_from_slice(&sr.rtp_timestamp.to_be_bytes());
                out.extend_from_slice(&sr.packet_count.to_be_bytes());
                out.extend_from_slice(&sr.octet_count.to_be_bytes());
                write_reports(&mut out, &sr.reports, &sr.extension)?
            }
            Body::ReceiverReport(rr) => {
                out.extend_from_slice(&rr.ssrc.to_be_bytes());
                write_reports(&mut out, &rr.reports, &rr.extension)?
            }
            Body::SourceDescription(chunks) => {
                if chunks.len() > MAX_COUNT {
                    return Err(Error::Unwritable);
                }
                for chunk in chunks {
                    out.extend_from_slice(&chunk.ssrc.to_be_bytes());
                    for item in &chunk.items {
                        if item.kind == sdes::END {
                            return Err(Error::Unwritable);
                        }
                        if item.text.len() > MAX_TEXT {
                            return Err(Error::Unwritable);
                        }
                        if !item.layout_ok() {
                            return Err(Error::Unwritable);
                        }
                        check_size(out.len() + 2 + item.text.len())?;
                        out.push(item.kind);
                        out.push(item.text.len() as u8);
                        out.extend_from_slice(&item.text);
                    }
                    out.push(sdes::END);
                    pad_words(&mut out);
                }
                chunks.len() as u8
            }
            Body::Bye(bye) => {
                if bye.sources.len() > MAX_COUNT {
                    return Err(Error::Unwritable);
                }
                for s in &bye.sources {
                    out.extend_from_slice(&s.to_be_bytes());
                }
                if let Some(reason) = &bye.reason {
                    if reason.len() > MAX_TEXT {
                        return Err(Error::Unwritable);
                    }
                    out.push(reason.len() as u8);
                    out.extend_from_slice(reason);
                    pad_words(&mut out);
                }
                bye.sources.len() as u8
            }
            Body::App(app) => {
                if usize::from(app.subtype) > MAX_COUNT {
                    return Err(Error::Unwritable);
                }
                words(&app.data)?;
                check_size(8usize.saturating_add(app.data.len()))?;
                out.extend_from_slice(&app.ssrc.to_be_bytes());
                out.extend_from_slice(&app.name);
                out.extend_from_slice(&app.data);
                app.subtype
            }
            Body::TransportFeedback(fb) => {
                out.extend_from_slice(&fb.sender_ssrc.to_be_bytes());
                out.extend_from_slice(&fb.media_ssrc.to_be_bytes());
                match &fb.message {
                    TransportMessage::Nack(entries) => {
                        nonempty(entries)?;
                        check_size(out.len().saturating_add(entries.len().saturating_mul(4)))?;
                        for e in entries {
                            out.extend_from_slice(&e.pid.to_be_bytes());
                            out.extend_from_slice(&e.blp.to_be_bytes());
                        }
                        rtpfb::NACK
                    }
                    TransportMessage::Tmmbr(items) | TransportMessage::Tmmbn(items) => {
                        unused_media_ssrc(fb.media_ssrc)?;
                        let request = matches!(fb.message, TransportMessage::Tmmbr(_));
                        if request {
                            nonempty(items)?;
                        }
                        check_size(out.len().saturating_add(items.len().saturating_mul(8)))?;
                        for i in items {
                            if i.exponent > 63 || i.mantissa >= 1 << 17 || i.overhead >= 1 << 9 {
                                return Err(Error::Unwritable);
                            }
                            out.extend_from_slice(&i.ssrc.to_be_bytes());
                            let v = u32::from(i.exponent) << 26
                                | i.mantissa << 9
                                | u32::from(i.overhead);
                            out.extend_from_slice(&v.to_be_bytes());
                        }
                        if request { rtpfb::TMMBR } else { rtpfb::TMMBN }
                    }
                    TransportMessage::Other { fmt, fci } => {
                        if usize::from(*fmt) > MAX_COUNT {
                            return Err(Error::Unwritable);
                        }
                        if matches!(*fmt, rtpfb::NACK | rtpfb::TMMBR | rtpfb::TMMBN) {
                            return Err(Error::Unwritable);
                        }
                        words(fci)?;
                        check_size(out.len().saturating_add(fci.len()))?;
                        out.extend_from_slice(fci);
                        *fmt
                    }
                }
            }
            Body::PayloadFeedback(fb) => {
                out.extend_from_slice(&fb.sender_ssrc.to_be_bytes());
                out.extend_from_slice(&fb.media_ssrc.to_be_bytes());
                match &fb.message {
                    PayloadMessage::Pli => psfb::PLI,
                    PayloadMessage::Sli(entries) => {
                        nonempty(entries)?;
                        check_size(out.len().saturating_add(entries.len().saturating_mul(4)))?;
                        for e in entries {
                            if e.first >= 1 << 13 || e.number >= 1 << 13 || e.picture_id >= 1 << 6 {
                                return Err(Error::Unwritable);
                            }
                            let v = u32::from(e.first) << 19
                                | u32::from(e.number) << 6
                                | u32::from(e.picture_id);
                            out.extend_from_slice(&v.to_be_bytes());
                        }
                        psfb::SLI
                    }
                    PayloadMessage::Rpsi(r) => {
                        check_size(out.len().saturating_add(2).saturating_add(r.data.len()))?;
                        if r.payload_type > 127 || !rpsi_padding_ok(r.padding_bits, &r.data) {
                            return Err(Error::Unwritable);
                        }
                        if (2 + r.data.len()) % 4 != 0 {
                            return Err(Error::Unwritable);
                        }
                        out.push(r.padding_bits);
                        out.push(r.payload_type);
                        out.extend_from_slice(&r.data);
                        psfb::RPSI
                    }
                    PayloadMessage::Fir(entries) => {
                        unused_media_ssrc(fb.media_ssrc)?;
                        nonempty(entries)?;
                        check_size(out.len().saturating_add(entries.len().saturating_mul(8)))?;
                        for e in entries {
                            out.extend_from_slice(&e.ssrc.to_be_bytes());
                            out.extend_from_slice(&[e.sequence, 0, 0, 0]);
                        }
                        psfb::FIR
                    }
                    PayloadMessage::Remb(remb) => {
                        unused_media_ssrc(fb.media_ssrc)?;
                        nonempty(&remb.ssrcs)?;
                        if remb.ssrcs.len() > MAX_REMB_SSRCS {
                            return Err(Error::Unwritable);
                        }
                        if remb.exponent > 63 || remb.mantissa >= 1 << 18 {
                            return Err(Error::Unwritable);
                        }
                        out.extend_from_slice(REMB_ID);
                        let v = (remb.ssrcs.len() as u32) << 24
                            | u32::from(remb.exponent) << 18
                            | remb.mantissa;
                        out.extend_from_slice(&v.to_be_bytes());
                        for s in &remb.ssrcs {
                            out.extend_from_slice(&s.to_be_bytes());
                        }
                        psfb::AFB
                    }
                    PayloadMessage::Afb(data) => {
                        words(data)?;
                        if data.starts_with(REMB_ID) {
                            return Err(Error::Unwritable);
                        }
                        check_size(out.len().saturating_add(data.len()))?;
                        out.extend_from_slice(data);
                        psfb::AFB
                    }
                    PayloadMessage::Other { fmt, fci } => {
                        if usize::from(*fmt) > MAX_COUNT {
                            return Err(Error::Unwritable);
                        }
                        if matches!(
                            *fmt,
                            psfb::PLI | psfb::SLI | psfb::RPSI | psfb::FIR | psfb::AFB
                        ) {
                            return Err(Error::Unwritable);
                        }
                        words(fci)?;
                        check_size(out.len().saturating_add(fci.len()))?;
                        out.extend_from_slice(fci);
                        *fmt
                    }
                }
            }
            Body::ExtendedReport(report) => {
                out.extend_from_slice(&report.ssrc.to_be_bytes());
                for b in &report.blocks {
                    words(&b.data)?;
                    if !xr_layout_ok(b.block_type, b.data.len())
                        || (xr_reserved(b.block_type) && b.type_specific != 0)
                    {
                        return Err(Error::Unwritable);
                    }
                    let n = u16::try_from(b.data.len() / 4).map_err(|_| Error::Unwritable)?;
                    check_size(out.len().saturating_add(4).saturating_add(b.data.len()))?;
                    out.extend_from_slice(&[b.block_type, b.type_specific]);
                    out.extend_from_slice(&n.to_be_bytes());
                    out.extend_from_slice(&b.data);
                }
                0
            }
            Body::Other {
                packet_type,
                count,
                data,
            } => {
                if (packet_type::SR..=packet_type::XR).contains(packet_type) {
                    return Err(Error::Unwritable);
                }
                if usize::from(*count) > MAX_COUNT {
                    return Err(Error::Unwritable);
                }
                words(data)?;
                check_size(data.len())?;
                out.extend_from_slice(data);
                *count
            }
        };
        Ok((count, out))
    }
}

impl Packet {
    /// Reads the packet at the start of `b`, and returns it and how many
    /// bytes of `b` it took. A packet longer than [`MAX_PACKET`] is an
    /// error, as no datagram holds one.
    fn parse_prefix(b: &[u8]) -> Result<(Packet, usize), Error> {
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        let version = b[0] >> 6;
        if version != VERSION {
            return Err(Error::Version(version));
        }
        let padded = b[0] & 0x20 != 0;
        let count = b[0] & 0x1f;
        let pt = b[1];
        let len = 4 * (usize::from(be16(b, 2).ok_or(Error::Truncated)?) + 1);
        if len > MAX_PACKET {
            return Err(Error::TooLong(len));
        }
        let body = b.get(HEADER_LEN..len).ok_or(Error::Truncated)?;
        let padding = if padded {
            match body.last() {
                Some(&n) if n != 0 && n % 4 == 0 && usize::from(n) <= body.len() => n,
                _ => return Err(Error::Padding),
            }
        } else {
            0
        };
        let content = &body[..body.len() - usize::from(padding)];
        let body = Body::parse(pt, count, content)?;
        if padding != 0 && body.is_remb() {
            return Err(Error::PacketContents(pt));
        }
        Ok((Packet { body, padding }, len))
    }

    /// The packet's bytes. A packet [`Packet::parse`] would refuse, or read
    /// back as another packet, is an error.
    fn encode(&self) -> Result<Vec<u8>, Error> {
        let (count, content) = self.body.encode()?;
        let pad = usize::from(self.padding);
        if !pad.is_multiple_of(4) || !content.len().is_multiple_of(4) {
            return Err(Error::Unwritable);
        }
        if pad > 0 && self.body.is_remb() {
            return Err(Error::Unwritable);
        }
        let total = HEADER_LEN + content.len() + pad;
        if total > MAX_PACKET {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::with_capacity(total);
        let flag = if pad > 0 { 0x20 } else { 0 };
        out.push(VERSION << 6 | flag | count);
        out.push(self.body.packet_type());
        out.extend_from_slice(&((total / 4 - 1) as u16).to_be_bytes());
        out.extend_from_slice(&content);
        if pad > 0 {
            out.resize(total - 1, 0);
            out.push(self.padding);
        }
        Ok(out)
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one packet. Refuses invalid headers, bodies, padding,
    /// oversized packets, incomplete packets, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (packet, used) = Packet::parse_prefix(bytes)?;
        if used != bytes.len() {
            return Err(Error::Trailing);
        }
        Ok(packet)
    }

    /// Appends the packet. Refuses out-of-range fields, variant aliases,
    /// invalid alignment or padding, empty required lists, and oversize values.
    /// Leaves `out` unchanged on refusal.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.encode()?;
        out.try_reserve(bytes.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

/// Reads every packet in an RTCP datagram, in order. It checks each
/// packet's header, length, padding and contents, and that the lengths add
/// up to the datagram's, but not the rules for compound packets; see
/// [`Compound::parse`].
fn parse_datagram(b: &[u8]) -> Result<Vec<Packet>, Error> {
    if b.is_empty() {
        return Err(Error::Empty);
    }
    if b.len() > MAX_DATAGRAM {
        return Err(Error::TooLong(b.len()));
    }
    let mut packets = Vec::new();
    let mut rest = b;
    while !rest.is_empty() {
        let (packet, used) = Packet::parse_prefix(rest)?;
        packets.push(packet);
        rest = &rest[used..];
    }
    Ok(packets)
}

/// Whether padding appears before the last packet in a slice.
/// Returns false for an empty slice or a single packet. This checks only
/// padding placement, not whether each packet's padding is valid.
pub fn has_early_padding(packets: &[Packet]) -> bool {
    packets
        .split_last()
        .is_some_and(|(_, earlier)| earlier.iter().any(|packet| packet.padding != 0))
}

/// Checks the rules of RFC 3550 for a compound packet: there is at least
/// one packet, the first is a sender or receiver report, the reports are
/// followed straight away by SDES packets of which one chunk carries a
/// CNAME item (RFC 3550 section 6.1), only the last packet has padding, and no
/// feedback packet comes before a report or SDES packet (RFC 4585
/// section 3.1). RFC 5506
/// lets two ends agree to send packets without these rules; such a world
/// uses [`Datagram::parse`] and [`Datagram::write`] instead.
pub fn check_compound(packets: &[Packet]) -> Result<(), Error> {
    let first = packets.first().ok_or(Error::NoPackets)?;
    if !matches!(first.body, Body::SenderReport(_) | Body::ReceiverReport(_)) {
        return Err(Error::FirstNotReport(first.body.packet_type()));
    }
    if has_early_padding(packets) {
        return Err(Error::EarlyPadding);
    }
    let feedback = packets.iter().position(|p| {
        matches!(
            p.body,
            Body::TransportFeedback(_) | Body::PayloadFeedback(_)
        )
    });
    if let Some(at) = feedback {
        let after = &packets[at..];
        if after.iter().any(|p| {
            matches!(
                p.body,
                Body::SenderReport(_) | Body::ReceiverReport(_) | Body::SourceDescription(_)
            )
        }) {
            return Err(Error::FeedbackOrder);
        }
    }
    let cname = packets
        .iter()
        .skip_while(|p| matches!(p.body, Body::SenderReport(_) | Body::ReceiverReport(_)))
        .map_while(|p| match &p.body {
            Body::SourceDescription(chunks) => Some(chunks),
            _ => None,
        })
        .any(|chunks| {
            chunks
                .iter()
                .any(|c| c.items.iter().any(|i| i.kind == sdes::CNAME))
        });
    if !cname {
        return Err(Error::NoCname);
    }
    Ok(())
}

/// An RTCP datagram containing one or more packets, without compound rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Datagram(
    /// Packets in wire order, bounded together by [`MAX_DATAGRAM`].
    pub Vec<Packet>,
);

/// An RTCP datagram that follows the compound packet rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compound(
    /// Packets in wire order. See [`check_compound`].
    pub Vec<Packet>,
);

fn write_datagram(packets: &[Packet], out: &mut Vec<u8>) -> Result<(), Error> {
    nonempty(packets)?;
    let mut bytes = Vec::new();
    for packet in packets {
        let encoded = packet.to_bytes()?;
        if encoded.len() > MAX_DATAGRAM.saturating_sub(bytes.len()) {
            return Err(Error::Unwritable);
        }
        bytes
            .try_reserve(encoded.len())
            .map_err(|_| Error::Unwritable)?;
        bytes.extend_from_slice(&encoded);
    }
    out.try_reserve(bytes.len())
        .map_err(|_| Error::Unwritable)?;
    out.extend_from_slice(&bytes);
    Ok(())
}

impl Wire for Datagram {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete datagram. Refuses empty or oversized input and
    /// packets with invalid headers, bodies, lengths, or padding.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        parse_datagram(bytes).map(Self)
    }

    /// Appends every packet. Refuses an empty or oversized datagram and
    /// any packet its writer refuses. Leaves `out` unchanged on failure.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write_datagram(&self.0, out)
    }
}

impl Wire for Compound {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete compound datagram. Refuses invalid packets and
    /// violations of the report, CNAME, feedback order, or padding rules.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let Datagram(packets) = Datagram::parse(bytes)?;
        check_compound(&packets)?;
        Ok(Self(packets))
    }

    /// Appends the compound datagram. Refuses invalid packets, size excess,
    /// or compound rule violations without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        check_compound(&self.0).map_err(|_| Error::Unwritable)?;
        // The datagram writer owns the shared size and transaction checks.
        write_datagram(&self.0, out)
    }
}

/// What a datagram on a port shared by several protocols is, by the rules
/// of RFC 7983 and RFC 5761.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Demux {
    /// STUN: first byte 0 to 3.
    Stun,
    /// ZRTP: first byte 16 to 19.
    Zrtp,
    /// DTLS: first byte 20 to 63.
    Dtls,
    /// A TURN channel message: first byte 64 to 79.
    TurnChannel,
    /// RTP: first byte 128 to 191, and a second byte outside 192 to 223.
    Rtp,
    /// RTCP: first byte 128 to 191, and a second byte of 192 to 223, which
    /// RFC 5761 keeps for RTCP packet types.
    Rtcp,
    /// Anything else, or a datagram too short to tell.
    Unknown,
}

/// Whether a second byte selects RTCP on a port shared with RTP.
/// RFC 5761 reserves 192 to 223 for RTCP packet types. This checks only
/// that byte, not the version or the rest of the packet.
pub fn is_mux_packet_type(byte: u8) -> bool {
    matches!(byte, 192..=223)
}

/// Tells what a datagram is from its first two bytes. It looks at nothing
/// else, so an RTP or RTCP answer still needs its own parser to check it.
pub fn classify(b: &[u8]) -> Demux {
    match b {
        [0..=3, ..] => Demux::Stun,
        [16..=19, ..] => Demux::Zrtp,
        [20..=63, ..] => Demux::Dtls,
        [64..=79, ..] => Demux::TurnChannel,
        [128..=191, second, ..] if is_mux_packet_type(*second) => Demux::Rtcp,
        [128..=191, _, ..] => Demux::Rtp,
        _ => Demux::Unknown,
    }
}

/// One RFC 4571 envelope, with its two-byte length prefix omitted.
///
/// [`Wire`] includes the prefix. Payloads are opaque and bounded by
/// [`MAX_FRAME`]. An empty payload is a null frame. For RTCP, map nonempty
/// payloads through [`Datagram::parse`] or [`Compound::parse`]. For RTP, use
/// [`fictionet::stdlib::protocols::rtp::Packet::parse`]. A payload parse error
/// leaves framing intact.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Frame(
    /// Datagram bytes, or an empty vector for a null frame.
    pub Vec<u8>,
);

impl Frame {
    /// Places a packet in an RFC 4571 envelope. Refuses values its writer
    /// refuses and payloads longer than [`MAX_FRAME`].
    pub fn from_packet<P: Wire>(packet: &P) -> Result<Self, Error> {
        let bytes = packet.to_bytes().map_err(|_| Error::Unwritable)?;
        if bytes.len() > MAX_FRAME {
            return Err(Error::Unwritable);
        }
        Ok(Self(bytes))
    }
}

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one RFC 4571 frame. Refuses truncated frames and
    /// trailing bytes. An empty payload is a valid null frame.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match Frames::<Frame>::new().decode(bytes, true)? {
            Step::Item(frame, used) if used == bytes.len() => Ok(frame),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Truncated),
        }
    }

    /// Appends the length and exact payload. Refuses payloads longer than
    /// [`MAX_FRAME`] and allocation failure without changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let length = u16::try_from(self.0.len()).map_err(|_| Error::Unwritable)?;
        out.try_reserve(2 + self.0.len())
            .map_err(|_| Error::Unwritable)?;
        out.extend_from_slice(&length.to_be_bytes());
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Reads RFC 4571 envelopes for RTP or RTCP without retaining input.
    ///
    /// Each item is one opaque datagram, including empty null frames. Capacity
    /// is two bytes plus the payload limit. A length over that limit is refused
    /// from the prefix. Partial frames return [`Step::Need`], including at EOF,
    /// so [`fictionet::stdlib::codec::Stream`] reports truncation. RTCP body errors belong
    /// in a mapping through [`Datagram::parse`], where they do not end framing.
    Frame => (Frame, Error, usize);
    name = "RTP/RTCP RFC 4571";
    default { MAX_FRAME }
    normalize(limit) { limit.min(MAX_FRAME) }
    capacity(limit) { let limit = *limit;
        2usize.saturating_add(limit) }

    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        let Some(&[hi, lo]) = input.get(..2) else {
            return Ok(None);
        };
        let length = usize::from(u16::from_be_bytes([hi, lo]));
        if length > limit {
            return Err(Error::OverLimit { length, limit });
        }
        let used = 2usize.saturating_add(length);
        Ok(input
            .get(2..used)
            .map(|bytes| (Frame(bytes.to_vec()), used)))
    }
}

/// Reads `n` report blocks from the start of `b`, which holds them all.
fn report_blocks(b: &[u8], n: usize) -> Result<Vec<ReportBlock>, Error> {
    b.as_chunks::<REPORT_BLOCK_LEN>()
        .0
        .iter()
        .take(n)
        .map(|r| {
            let raw = be32(r, 4).ok_or(Error::Truncated)? & 0xff_ffff;
            // Sign-extend the 24-bit loss.
            let lost = if raw & 0x80_0000 != 0 {
                raw as i32 - (1 << 24)
            } else {
                raw as i32
            };
            Ok(ReportBlock {
                ssrc: be32(r, 0).ok_or(Error::Truncated)?,
                fraction_lost: r[4],
                cumulative_lost: lost,
                highest_sequence: be32(r, 8).ok_or(Error::Truncated)?,
                jitter: be32(r, 12).ok_or(Error::Truncated)?,
                last_sr: be32(r, 16).ok_or(Error::Truncated)?,
                delay_since_last_sr: be32(r, 20).ok_or(Error::Truncated)?,
            })
        })
        .collect()
}

/// Writes report blocks and an extension, and returns the count field.
fn write_reports(
    out: &mut Vec<u8>,
    reports: &[ReportBlock],
    extension: &[u8],
) -> Result<u8, Error> {
    if reports.len() > MAX_COUNT {
        return Err(Error::Unwritable);
    }
    words(extension)?;
    check_size(
        out.len()
            .saturating_add(REPORT_BLOCK_LEN * reports.len())
            .saturating_add(extension.len()),
    )?;
    for r in reports {
        if !(MIN_CUMULATIVE_LOST..=MAX_CUMULATIVE_LOST).contains(&r.cumulative_lost) {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(&r.ssrc.to_be_bytes());
        let lost = (r.cumulative_lost as u32) & 0xff_ffff;
        out.extend_from_slice(&(u32::from(r.fraction_lost) << 24 | lost).to_be_bytes());
        out.extend_from_slice(&r.highest_sequence.to_be_bytes());
        out.extend_from_slice(&r.jitter.to_be_bytes());
        out.extend_from_slice(&r.last_sr.to_be_bytes());
        out.extend_from_slice(&r.delay_since_last_sr.to_be_bytes());
    }
    out.extend_from_slice(extension);
    Ok(reports.len() as u8)
}

/// Reads `n` SDES chunks that fill `c` exactly. Each chunk's items end
/// with a zero byte, and zeros pad it to a whole word.
fn parse_sdes(c: &[u8], n: usize) -> Option<Vec<SdesChunk>> {
    let mut chunks = Vec::new();
    let mut pos = 0usize;
    for _ in 0..n {
        let ssrc = be32(c.get(pos..pos + 4)?, 0)?;
        pos += 4;
        let mut items = Vec::new();
        loop {
            let kind = *c.get(pos)?;
            if kind == sdes::END {
                let end = (pos + 1).div_ceil(4) * 4;
                if c.get(pos..end)?.iter().any(|&b| b != 0) {
                    return None;
                }
                pos = end;
                break;
            }
            let len = usize::from(*c.get(pos + 1)?);
            let text = c.get(pos + 2..pos + 2 + len)?;
            let item = SdesItem {
                kind,
                text: text.to_vec(),
            };
            if !item.layout_ok() {
                return None;
            }
            items.push(item);
            pos += 2 + len;
        }
        chunks.push(SdesChunk { ssrc, items });
    }
    if pos != c.len() {
        return None;
    }
    Some(chunks)
}

/// The four bytes that start a REMB's feedback control information.
const REMB_ID: &[u8] = b"REMB";

/// Reads a REMB from application layer feedback that starts with
/// [`REMB_ID`]: the number of SSRCs, at least one, the bitrate, then
/// exactly that many SSRCs. `None` if it does not fit.
fn parse_remb(fci: &[u8]) -> Option<Remb> {
    let (head, rest) = (fci.get(..8)?, fci.get(8..)?);
    if !head.starts_with(REMB_ID) {
        return None;
    }
    let v = be32(head, 4)?;
    let n = (v >> 24) as usize;
    if n == 0 || rest.len() != 4 * n {
        return None;
    }
    Some(Remb {
        exponent: (v >> 18 & 0x3f) as u8,
        mantissa: v & 0x3_ffff,
        ssrcs: rest
            .as_chunks::<4>()
            .0
            .iter()
            .map(|s| be32(s, 0))
            .collect::<Option<_>>()?,
    })
}

/// `mantissa * 2^exponent`, at most `u64::MAX`.
fn bitrate(mantissa: u32, exponent: u8) -> u64 {
    let v = u128::from(mantissa) << exponent.min(63);
    u64::try_from(v).unwrap_or(u64::MAX)
}

/// The exponent and a mantissa of at most `bits` bits whose product is
/// `bps`, rounded down.
fn split_bitrate(bps: u64, bits: u32) -> (u8, u32) {
    let mut m = bps;
    let mut e = 0u8;
    while m >> bits != 0 {
        m >>= 1;
        e += 1;
    }
    (e, m as u32)
}

/// Checks the media SSRC of a message that does not use it, which RFC
/// 5104 and the REMB draft set to 0.
fn unused_media_ssrc(ssrc: u32) -> Result<(), Error> {
    if ssrc == 0 {
        Ok(())
    } else {
        Err(Error::Unwritable)
    }
}

/// Whether `pb` padding bits fit RFC 4585 section 6.3.3.2: fewer than 32,
/// within `data`, and all zero.
fn rpsi_padding_ok(pb: u8, data: &[u8]) -> bool {
    if pb >= 32 || usize::from(pb).div_ceil(8) > data.len() {
        return false;
    }
    let mut bits = u32::from(pb);
    for &b in data.iter().rev() {
        if bits == 0 {
            break;
        }
        let k = bits.min(8);
        let mask = ((1u16 << k) - 1) as u8;
        if b & mask != 0 {
            return false;
        }
        bits -= k;
    }
    true
}

/// Whether an XR block of type `block_type` may hold `len` bytes after its
/// header (RFC 3611 sections 4.1 to 4.7). Other types may hold any length.
fn xr_layout_ok(block_type: u8, len: usize) -> bool {
    match block_type {
        // The source's SSRC and the first and last sequence numbers.
        xr::LOSS_RLE | xr::DUPLICATE_RLE | xr::PACKET_RECEIPT_TIMES => len >= 8,
        xr::RECEIVER_REFERENCE_TIME => len == 8,
        xr::DLRR => len.is_multiple_of(12),
        xr::STATISTICS_SUMMARY => len == 36,
        xr::VOIP_METRICS => len == 32,
        _ => true,
    }
}

/// Whether the byte after an XR block's type is reserved: written as 0
/// and ignored on reading (RFC 3611 sections 4.4, 4.5 and 4.7).
fn xr_reserved(block_type: u8) -> bool {
    matches!(
        block_type,
        xr::RECEIVER_REFERENCE_TIME | xr::DLRR | xr::VOIP_METRICS
    )
}

/// Pads `out` with zeros to a whole number of 32-bit words.
fn pad_words(out: &mut Vec<u8>) {
    while !out.len().is_multiple_of(4) {
        out.push(0);
    }
}

/// Checks that `b` is whole 32-bit words.
fn words(b: &[u8]) -> Result<(), Error> {
    if b.len().is_multiple_of(4) {
        Ok(())
    } else {
        Err(Error::Unwritable)
    }
}

/// Checks that a list that may not be empty is not.
fn nonempty<T>(v: &[T]) -> Result<(), Error> {
    if v.is_empty() {
        Err(Error::Unwritable)
    } else {
        Ok(())
    }
}

/// Checks that contents of `n` bytes fit in one packet, before writing
/// them.
fn check_size(n: usize) -> Result<(), Error> {
    if n > MAX_PACKET - HEADER_LEN {
        Err(Error::Unwritable)
    } else {
        Ok(())
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Compound, Datagram, Packet, check_compound, classify};

    use fictionet::stdlib::codec::Wire;
    use fictionet::stdlib::test_support::assert_write;

    /// Reads `data` every way there is, and checks what reads writes back
    /// and reads the same.
    pub fn datagram(data: &[u8]) {
        let _ = classify(data);
        if let Ok(packets) = Datagram::parse(data).map(|p| p.0) {
            let bytes = Datagram(packets.to_vec()).to_bytes().unwrap();
            assert_eq!(bytes.len(), data.len());
            assert_eq!(Datagram::parse(&bytes).map(|p| p.0), Ok(packets.clone()));
            assert_eq!(
                Compound::parse(data).map(|p| p.0).is_ok(),
                check_compound(&packets).is_ok()
            );
        }
        if let Ok(value) = Packet::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Datagram::parse(data) {
            assert_write(&value).unwrap();
        }
        if let Ok(value) = Compound::parse(data) {
            assert_write(&value).unwrap();
        }
    }
}


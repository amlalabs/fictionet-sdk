use byteorder::{ByteOrder, NetworkEndian};
use core::{cmp, ops};

use super::{Error, Result};
use crate::wire::ip::checksum;
use crate::wire::{IpAddress, IpProtocol};

/// A TCP sequence number.
///
/// A sequence number is a monotonically advancing integer modulo 2<sup>32</sup>.
/// Sequence numbers do not have a discontiguity when compared pairwise across a signed overflow.
/// Pairwise ordering is defined within a half-space; numbers exactly 2^31
/// apart are unordered. Addition and subtraction of lengths require a length
/// smaller than that half-space.
#[derive(Debug, PartialEq, Eq, Clone, Copy, Default, Hash)]
pub struct SeqNumber(pub(crate) i32);

impl SeqNumber {
    /// Reads the unsigned bits of a sequence number from a TCP header.
    #[must_use]
    pub const fn new(bits: u32) -> Self {
        Self(bits.cast_signed())
    }

    /// The unsigned bits to write to a TCP header.
    #[must_use]
    pub const fn to_bits(self) -> u32 {
        self.0.cast_unsigned()
    }

    /// The modulo-2^32 offset from an origin, such as the subflow's SYN.
    /// This is a wire offset, not a serial-number ordering comparison.
    #[must_use]
    pub const fn relative_to(self, origin: Self) -> u32 {
        self.0.wrapping_sub(origin.0).cast_unsigned()
    }

    /// Resolves a modulo-2^32 wire offset from this origin. Unlike advancing
    /// within a receive window, a subflow offset may span the whole space.
    #[must_use]
    pub const fn at_offset(self, offset: u32) -> Self {
        Self(self.0.wrapping_add(offset.cast_signed()))
    }

    pub(crate) fn max(self, rhs: Self) -> Self {
        if self > rhs { self } else { rhs }
    }

    pub(crate) fn min(self, rhs: Self) -> Self {
        if self < rhs { self } else { rhs }
    }
}

impl ops::Add<usize> for SeqNumber {
    type Output = Self;

    fn add(self, rhs: usize) -> Self {
        let Ok(rhs) = i32::try_from(rhs) else {
            panic!("attempt to add to sequence number with unsigned overflow");
        };
        Self(self.0.wrapping_add(rhs))
    }
}

impl ops::Sub<usize> for SeqNumber {
    type Output = Self;

    fn sub(self, rhs: usize) -> Self {
        let Ok(rhs) = i32::try_from(rhs) else {
            panic!("attempt to subtract to sequence number with unsigned overflow");
        };
        Self(self.0.wrapping_sub(rhs))
    }
}

impl ops::AddAssign<usize> for SeqNumber {
    fn add_assign(&mut self, rhs: usize) {
        *self = *self + rhs;
    }
}

impl ops::Sub for SeqNumber {
    type Output = usize;

    fn sub(self, rhs: Self) -> usize {
        let Ok(result) = usize::try_from(self.0.wrapping_sub(rhs.0)) else {
            panic!("attempt to subtract sequence numbers with underflow");
        };
        result
    }
}

impl PartialOrd for SeqNumber {
    fn partial_cmp(&self, other: &Self) -> Option<cmp::Ordering> {
        let distance = self.0.wrapping_sub(other.0);
        (distance != i32::MIN).then(|| distance.cmp(&0))
    }
}

/// A read/write wrapper around a Transmission Control Protocol packet buffer.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Packet<T: AsRef<[u8]>> {
    buffer: T,
}

mod field {
    #![allow(non_snake_case)]

    use crate::wire::field::Field;

    pub(super) const SRC_PORT: Field = 0..2;
    pub(super) const DST_PORT: Field = 2..4;
    pub(super) const SEQ_NUM: Field = 4..8;
    pub(super) const ACK_NUM: Field = 8..12;
    pub(super) const FLAGS: Field = 12..14;
    pub(super) const WIN_SIZE: Field = 14..16;
    pub(super) const CHECKSUM: Field = 16..18;
    pub(super) const URGENT: Field = 18..20;

    pub const fn OPTIONS(length: u8) -> Field {
        URGENT.end..(length as usize)
    }

    pub(super) const FLG_FIN: u16 = 0x001;
    pub(super) const FLG_SYN: u16 = 0x002;
    pub(super) const FLG_RST: u16 = 0x004;
    pub(super) const FLG_PSH: u16 = 0x008;
    pub(super) const FLG_ACK: u16 = 0x010;
    pub(super) const FLG_ECE: u16 = 0x040;
    pub(super) const FLG_CWR: u16 = 0x080;
    pub(super) const FLG_NS: u16 = 0x100;

    pub(super) const OPT_END: u8 = 0x00;
    pub(super) const OPT_NOP: u8 = 0x01;
    pub(super) const OPT_MSS: u8 = 0x02;
    pub(super) const OPT_WS: u8 = 0x03;
    pub(super) const OPT_SACKPERM: u8 = 0x04;
    pub(super) const OPT_SACKRNG: u8 = 0x05;
    pub(super) const OPT_TSTAMP: u8 = 0x08;
}

pub const HEADER_LEN: usize = field::URGENT.end;

/// The most option bytes a header holds. The data offset counts 32-bit
/// words in four bits, so a header is at most 60 bytes (RFC 9293 section
/// 3.1), and the fixed part takes 20 of them.
pub const OPTIONS_MAX_LEN: usize = 40;

impl<T: AsRef<[u8]>> Packet<T> {
    /// Imbue a raw octet buffer with TCP packet structure.
    pub const fn new_unchecked(buffer: T) -> Self {
        Self { buffer }
    }

    /// Shorthand for a combination of [`new_unchecked`] and [`check_len`].
    ///
    /// [new_unchecked]: #method.new_unchecked
    /// [check_len]: #method.check_len
    ///
    /// # Errors
    ///
    /// Fails if the buffer is shorter than the fixed header or the header
    /// length field says, or that field is under 20.
    pub fn new_checked(buffer: T) -> Result<Self> {
        let packet = Self::new_unchecked(buffer);
        packet.check_len()?;
        Ok(packet)
    }

    /// Ensure that no accessor method will panic if called.
    /// Returns `Err(Error)` if the buffer is too short.
    /// Returns `Err(Error)` if the header length field has a value smaller
    /// than the minimal header length.
    ///
    /// The result of this check is invalidated by calling [`set_header_len`].
    ///
    /// [set_header_len]: #method.set_header_len
    pub(crate) fn check_len(&self) -> Result<()> {
        let len = self.buffer.as_ref().len();
        if len < field::URGENT.end {
            Err(Error)
        } else {
            let header_len = self.header_len() as usize;
            if len < header_len || header_len < field::URGENT.end {
                Err(Error)
            } else {
                Ok(())
            }
        }
    }

    /// Return the source port field.
    #[inline]
    pub(crate) fn src_port(&self) -> u16 {
        let data = self.buffer.as_ref();
        NetworkEndian::read_u16(&data[field::SRC_PORT])
    }

    /// Return the destination port field.
    #[inline]
    pub(crate) fn dst_port(&self) -> u16 {
        let data = self.buffer.as_ref();
        NetworkEndian::read_u16(&data[field::DST_PORT])
    }

    /// Return the sequence number field.
    #[inline]
    pub(crate) fn seq_number(&self) -> SeqNumber {
        let data = self.buffer.as_ref();
        SeqNumber(NetworkEndian::read_i32(&data[field::SEQ_NUM]))
    }

    /// Return the acknowledgement number field.
    #[inline]
    pub(crate) fn ack_number(&self) -> SeqNumber {
        let data = self.buffer.as_ref();
        SeqNumber(NetworkEndian::read_i32(&data[field::ACK_NUM]))
    }

    /// Return the FIN flag.
    #[inline]
    pub(crate) fn fin(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_FIN != 0
    }

    /// Return the SYN flag.
    #[inline]
    pub(crate) fn syn(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_SYN != 0
    }

    /// Return the RST flag.
    #[inline]
    pub(crate) fn rst(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_RST != 0
    }

    /// Return the PSH flag.
    #[inline]
    pub(crate) fn psh(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_PSH != 0
    }

    /// Return the ACK flag.
    #[inline]
    pub(crate) fn ack(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_ACK != 0
    }

    /// Return the ECE flag.
    #[inline]
    pub fn ece(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_ECE != 0
    }

    /// Return the CWR flag.
    #[inline]
    pub fn cwr(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_CWR != 0
    }

    /// Return the NS flag.
    #[inline]
    pub fn ns(&self) -> bool {
        let data = self.buffer.as_ref();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        raw & field::FLG_NS != 0
    }

    /// Return the header length, in octets.
    #[inline]
    pub fn header_len(&self) -> u8 {
        let data = self.buffer.as_ref();
        // The data offset: the high four bits, in 32-bit words.
        (data[field::FLAGS.start] >> 4) * 4
    }

    /// Return the window size field.
    #[inline]
    pub(crate) fn window_len(&self) -> u16 {
        let data = self.buffer.as_ref();
        NetworkEndian::read_u16(&data[field::WIN_SIZE])
    }

    /// Parse and summarize all TCP options in a single pass.
    ///
    /// # Errors
    ///
    /// Fails if an option's length is missing, under two, or past the end of
    /// the options.
    pub fn options_summary(&self) -> Result<TcpOptionSummary> {
        let data = self.buffer.as_ref();
        let mut options = &data[field::OPTIONS(self.header_len())];
        let mut summary = TcpOptionSummary::default();
        while !options.is_empty() {
            let (next_options, option) = TcpOption::parse(options)?;
            match option {
                TcpOption::EndOfList => break,
                TcpOption::MaxSegmentSize(mss) => summary.max_segment_size = Some(mss),
                TcpOption::WindowScale(ws) => summary.window_scale = Some(ws),
                TcpOption::SackPermitted => summary.sack_permitted = true,
                TcpOption::SackRange([first, second, third, _]) => {
                    summary.sack_ranges = [first, second, third];
                }
                TcpOption::TimeStamp { tsval, tsecr } => summary.timestamp = Some((tsval, tsecr)),
                TcpOption::NoOperation | TcpOption::Unknown { .. } => {}
            }
            options = next_options;
        }
        Ok(summary)
    }

    /// Validate the packet checksum.
    ///
    /// # Panics
    /// This function panics unless `src_addr` and `dst_addr` belong to the same family,
    /// and that family is IPv4 or IPv6.
    pub(crate) fn verify_checksum(&self, src_addr: &IpAddress, dst_addr: &IpAddress) -> bool {
        let data = self.buffer.as_ref();
        checksum::combine(&[
            checksum::pseudo_header(src_addr, dst_addr, IpProtocol::Tcp, data.len()),
            checksum::data(data),
        ]) == !0
    }
}

impl<'a, T: AsRef<[u8]> + ?Sized> Packet<&'a T> {
    /// Return a pointer to the options.
    #[inline]
    #[must_use]
    pub fn options(&self) -> &'a [u8] {
        let header_len = self.header_len();
        let data = self.buffer.as_ref();
        &data[field::OPTIONS(header_len)]
    }

    /// Return the options, in the order they appear, unknown kinds
    /// included.
    ///
    /// # Errors
    ///
    /// Fails if the buffer is shorter than the fixed header or the header
    /// length field says, or that field is under 20.
    pub fn options_iter(&self) -> Result<TcpOptions<'a>> {
        self.check_len()?;
        Ok(TcpOptions::new(self.options()))
    }

    /// Return a pointer to the payload.
    #[inline]
    pub(crate) fn payload(&self) -> &'a [u8] {
        let header_len = self.header_len() as usize;
        let data = self.buffer.as_ref();
        &data[header_len..]
    }
}

impl<T: AsRef<[u8]> + AsMut<[u8]>> Packet<T> {
    /// Set the source port field.
    #[inline]
    pub(crate) fn set_src_port(&mut self, value: u16) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_u16(&mut data[field::SRC_PORT], value);
    }

    /// Set the destination port field.
    #[inline]
    pub(crate) fn set_dst_port(&mut self, value: u16) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_u16(&mut data[field::DST_PORT], value);
    }

    /// Set the sequence number field.
    #[inline]
    pub(crate) fn set_seq_number(&mut self, value: SeqNumber) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_i32(&mut data[field::SEQ_NUM], value.0);
    }

    /// Set the acknowledgement number field.
    #[inline]
    pub(crate) fn set_ack_number(&mut self, value: SeqNumber) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_i32(&mut data[field::ACK_NUM], value.0);
    }

    /// Clear the entire flags field.
    #[inline]
    pub(crate) fn clear_flags(&mut self) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = raw & !0x0fff;
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the FIN flag.
    #[inline]
    pub(crate) fn set_fin(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_FIN
        } else {
            raw & !field::FLG_FIN
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the SYN flag.
    #[inline]
    pub(crate) fn set_syn(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_SYN
        } else {
            raw & !field::FLG_SYN
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the RST flag.
    #[inline]
    pub(crate) fn set_rst(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_RST
        } else {
            raw & !field::FLG_RST
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the PSH flag.
    #[inline]
    pub(crate) fn set_psh(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_PSH
        } else {
            raw & !field::FLG_PSH
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the ACK flag.
    #[inline]
    pub(crate) fn set_ack(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_ACK
        } else {
            raw & !field::FLG_ACK
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the ECE flag.
    #[inline]
    pub fn set_ece(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_ECE
        } else {
            raw & !field::FLG_ECE
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the CWR flag.
    #[inline]
    pub fn set_cwr(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_CWR
        } else {
            raw & !field::FLG_CWR
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the NS flag.
    #[inline]
    pub fn set_ns(&mut self, value: bool) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = if value {
            raw | field::FLG_NS
        } else {
            raw & !field::FLG_NS
        };
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the header length, in octets.
    #[inline]
    pub(crate) fn set_header_len(&mut self, value: u8) {
        let data = self.buffer.as_mut();
        let raw = NetworkEndian::read_u16(&data[field::FLAGS]);
        let raw = (raw & !0xf000) | (u16::from(value) / 4) << 12;
        NetworkEndian::write_u16(&mut data[field::FLAGS], raw);
    }

    /// Set the window size field.
    #[inline]
    pub(crate) fn set_window_len(&mut self, value: u16) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_u16(&mut data[field::WIN_SIZE], value);
    }

    /// Set the checksum field.
    #[inline]
    pub(crate) fn set_checksum(&mut self, value: u16) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_u16(&mut data[field::CHECKSUM], value);
    }

    /// Set the urgent pointer field.
    #[inline]
    pub(crate) fn set_urgent_at(&mut self, value: u16) {
        let data = self.buffer.as_mut();
        NetworkEndian::write_u16(&mut data[field::URGENT], value);
    }

    /// Compute and fill in the header checksum.
    ///
    /// # Panics
    /// This function panics unless `src_addr` and `dst_addr` belong to the same family,
    /// and that family is IPv4 or IPv6.
    pub(crate) fn fill_checksum(&mut self, src_addr: &IpAddress, dst_addr: &IpAddress) {
        self.set_checksum(0);
        let checksum = {
            let data = self.buffer.as_ref();
            !checksum::combine(&[
                checksum::pseudo_header(src_addr, dst_addr, IpProtocol::Tcp, data.len()),
                checksum::data(data),
            ])
        };
        self.set_checksum(checksum);
    }

    /// Return a pointer to the options.
    #[inline]
    pub(crate) fn options_mut(&mut self) -> &mut [u8] {
        let header_len = self.header_len();
        let data = self.buffer.as_mut();
        &mut data[field::OPTIONS(header_len)]
    }

    /// Return a mutable pointer to the payload data.
    #[inline]
    pub(crate) fn payload_mut(&mut self) -> &mut [u8] {
        let header_len = self.header_len() as usize;
        let data = self.buffer.as_mut();
        &mut data[header_len..]
    }
}

impl<T: AsRef<[u8]>> AsRef<[u8]> for Packet<T> {
    fn as_ref(&self) -> &[u8] {
        self.buffer.as_ref()
    }
}

/// A summary of all standard options contained in a TCP header.
#[non_exhaustive]
#[derive(Debug, Default, PartialEq, Eq, Clone, Copy)]
pub struct TcpOptionSummary {
    pub max_segment_size: Option<u16>,
    pub window_scale: Option<u8>,
    pub sack_permitted: bool,
    pub sack_ranges: [Option<(u32, u32)>; 3],
    pub timestamp: Option<(u32, u32)>,
}

/// A representation of a single TCP option.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum TcpOption<'a> {
    /// End of Option List: kind 0, one byte.
    EndOfList,
    /// No-Operation: kind 1, one byte.
    NoOperation,
    /// Maximum Segment Size: kind 2 (RFC 9293).
    MaxSegmentSize(u16),
    /// Window Scale: kind 3 (RFC 7323).
    WindowScale(u8),
    /// SACK-Permitted: kind 4 (RFC 2018).
    SackPermitted,
    /// SACK: kind 5 (RFC 2018). The 40 option bytes hold at most four blocks.
    SackRange([Option<(u32, u32)>; 4]),
    /// Timestamps: kind 8 (RFC 7323).
    TimeStamp {
        /// The sender's timestamp value.
        tsval: u32,
        /// The timestamp echo reply: the last timestamp value received.
        tsecr: u32,
    },
    /// Any other kind, or a known kind with a Length its RFC does not
    /// define: the bytes after Kind and Length. Linux ignores those
    /// (`tcp_parse_options`), and so does [`Repr::parse`].
    Unknown {
        /// The Kind byte.
        kind: u8,
        /// The bytes after Kind and Length.
        data: &'a [u8],
    },
}

impl<'a> TcpOption<'a> {
    /// Reads the first option, returning the remaining bytes and its value.
    /// End of Option List consumes one byte; the remainder is padding.
    ///
    /// # Errors
    ///
    /// Fails if the option's length is missing, under two, or exceeds the buffer.
    pub fn parse(buffer: &'a [u8]) -> Result<(&'a [u8], Self)> {
        let (length, option);
        match *buffer.first().ok_or(Error)? {
            field::OPT_END => {
                length = 1;
                option = TcpOption::EndOfList;
            }
            field::OPT_NOP => {
                length = 1;
                option = TcpOption::NoOperation;
            }
            kind => {
                length = *buffer.get(1).ok_or(Error)? as usize;
                let data = buffer.get(2..length).ok_or(Error)?;
                match (kind, length) {
                    (field::OPT_END | field::OPT_NOP, _) => unreachable!(),
                    (field::OPT_MSS, 4) => {
                        option = TcpOption::MaxSegmentSize(NetworkEndian::read_u16(data));
                    }
                    (field::OPT_WS, 3) => option = TcpOption::WindowScale(data[0]),
                    (field::OPT_SACKPERM, 2) => option = TcpOption::SackPermitted,
                    (field::OPT_SACKRNG, n) if n >= 10 && (n - 2) % 8 == 0 => {
                        // Four blocks fill the option space; Repr keeps the first three.
                        let mut sack_ranges: [Option<(u32, u32)>; 4] = [None; 4];

                        sack_ranges.iter_mut().enumerate().for_each(|(i, nmut)| {
                            let left = i * 8;
                            *nmut = if left < data.len() {
                                let mid = left + 4;
                                let right = mid + 4;
                                let range_left = NetworkEndian::read_u32(&data[left..mid]);
                                let range_right = NetworkEndian::read_u32(&data[mid..right]);
                                Some((range_left, range_right))
                            } else {
                                None
                            };
                        });
                        option = TcpOption::SackRange(sack_ranges);
                    }
                    (field::OPT_TSTAMP, 10) => {
                        let tsval = NetworkEndian::read_u32(&data[0..4]);
                        let tsecr = NetworkEndian::read_u32(&data[4..8]);
                        option = TcpOption::TimeStamp { tsval, tsecr };
                    }
                    (_, _) => option = TcpOption::Unknown { kind, data },
                }
            }
        }
        Ok((&buffer[length..], option))
    }

    pub(crate) fn buffer_len(&self) -> usize {
        match *self {
            TcpOption::EndOfList | TcpOption::NoOperation => 1,
            TcpOption::MaxSegmentSize(_) => 4,
            TcpOption::WindowScale(_) => 3,
            TcpOption::SackPermitted => 2,
            TcpOption::SackRange(s) => s.iter().filter(|s| s.is_some()).count() * 8 + 2,
            TcpOption::TimeStamp { tsval: _, tsecr: _ } => 10,
            TcpOption::Unknown { data, .. } => 2 + data.len(),
        }
    }

    pub(crate) fn emit<'b>(&self, buffer: &'b mut [u8]) -> &'b mut [u8] {
        let length;
        match *self {
            TcpOption::EndOfList => {
                length = 1;
                // There may be padding space which also should be initialized.
                for p in buffer.iter_mut() {
                    *p = field::OPT_END;
                }
            }
            TcpOption::NoOperation => {
                length = 1;
                buffer[0] = field::OPT_NOP;
            }
            _ => {
                length = self.buffer_len();
                buffer[1] = u8::try_from(length).expect("an option fits its length octet");
                match self {
                    &TcpOption::EndOfList | &TcpOption::NoOperation => unreachable!(),
                    &TcpOption::MaxSegmentSize(value) => {
                        buffer[0] = field::OPT_MSS;
                        NetworkEndian::write_u16(&mut buffer[2..], value);
                    }
                    &TcpOption::WindowScale(value) => {
                        buffer[0] = field::OPT_WS;
                        buffer[2] = value;
                    }
                    &TcpOption::SackPermitted => {
                        buffer[0] = field::OPT_SACKPERM;
                    }
                    &TcpOption::SackRange(slice) => {
                        buffer[0] = field::OPT_SACKRNG;
                        slice
                            .iter()
                            .filter(|s| s.is_some())
                            .enumerate()
                            .for_each(|(i, s)| {
                                let (first, second) = *s.as_ref().unwrap();
                                let pos = i * 8 + 2;
                                NetworkEndian::write_u32(&mut buffer[pos..], first);
                                NetworkEndian::write_u32(&mut buffer[pos + 4..], second);
                            });
                    }
                    &TcpOption::TimeStamp { tsval, tsecr } => {
                        buffer[0] = field::OPT_TSTAMP;
                        NetworkEndian::write_u32(&mut buffer[2..], tsval);
                        NetworkEndian::write_u32(&mut buffer[6..], tsecr);
                    }
                    &TcpOption::Unknown {
                        kind,
                        data: provided,
                    } => {
                        buffer[0] = kind;
                        buffer[2..length].copy_from_slice(provided);
                    }
                }
            }
        }
        &mut buffer[length..]
    }
}

/// The options of one header, in order. Ends at End of Option List or at
/// the end of the option space, and after the first malformed option,
/// which it returns as an error.
#[derive(Debug, Clone)]
pub struct TcpOptions<'a> {
    rest: &'a [u8],
}

impl<'a> TcpOptions<'a> {
    /// The options in `area`, a TCP header's option space.
    #[must_use]
    pub const fn new(area: &'a [u8]) -> Self {
        TcpOptions { rest: area }
    }
}

impl<'a> Iterator for TcpOptions<'a> {
    type Item = Result<TcpOption<'a>>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }
        match TcpOption::parse(self.rest) {
            Ok((_, TcpOption::EndOfList)) => {
                self.rest = &[];
                None
            }
            Ok((rest, option)) => {
                self.rest = rest;
                Some(Ok(option))
            }
            Err(e) => {
                self.rest = &[];
                Some(Err(e))
            }
        }
    }
}

/// The possible control flags of a Transmission Control Protocol packet.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Control {
    None,
    Psh,
    Syn,
    Fin,
    Rst,
}

#[allow(clippy::len_without_is_empty)]
impl Control {
    /// Return the length of a control flag, in terms of sequence space.
    pub(crate) const fn len(self) -> usize {
        match self {
            Self::Syn | Self::Fin => 1,
            _ => 0,
        }
    }

    /// Turn the PSH flag into no flag, and keep the rest as-is.
    pub(crate) const fn quash_psh(self) -> Self {
        match self {
            Self::Psh => Self::None,
            _ => self,
        }
    }
}

/// Ordering of the standard TCP options.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OptionOrder {
    /// MSS, Window Scale, SACK, Timestamps.
    #[default]
    WindowBeforeSack,
    /// MSS, SACK, Timestamps, Window Scale.
    WindowAfterTimestamp,
}

/// Placement and padding of TCP options.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct OptionLayout {
    /// Ordering of the standard options.
    pub order: OptionOrder,
    /// Align option groups to four bytes with leading No-Operations.
    pub align: bool,
}

/// Whether [`Repr::parse_with`] checks a segment's checksum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sum {
    /// Check it, as for every segment from outside the process.
    Check,
    /// A stack in this process computed or checked it, and nothing has
    /// changed a byte since: the packet says so, and only the stack can.
    Verified,
}

/// A high-level representation of a Transmission Control Protocol packet.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct Repr<'a> {
    pub(crate) src_port: u16,
    pub(crate) dst_port: u16,
    pub(crate) control: Control,
    pub(crate) seq_number: SeqNumber,
    pub(crate) ack_number: Option<SeqNumber>,
    pub(crate) window_len: u16,
    pub(crate) window_scale: Option<u8>,
    pub(crate) max_seg_size: Option<u16>,
    pub(crate) sack_permitted: bool,
    pub(crate) sack_ranges: [Option<(u32, u32)>; 3],
    pub(crate) timestamp: Option<TcpTimestampRepr>,
    /// Options emitted after the ones above, already encoded: whole
    /// options, with no End of Option List. [`Repr::parse`] leaves this
    /// empty; [`Packet::options_iter`] reads every option of a segment.
    pub(crate) extra: &'a [u8],
    pub(crate) layout: OptionLayout,
    /// The segment's data.
    pub payload: &'a [u8],
}

/// Produces a TCP timestamp from the stack clock.
pub type TcpTimestampGenerator = fn(crate::time::Instant) -> u32;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub struct TcpTimestampRepr {
    pub(crate) tsval: u32,
    pub(crate) tsecr: u32,
}

impl TcpTimestampRepr {
    pub(crate) const fn new(tsval: u32, tsecr: u32) -> Self {
        Self { tsval, tsecr }
    }

    pub(crate) fn generate_reply_with_tsval(
        generator: Option<TcpTimestampGenerator>,
        tsval: u32,
        now: crate::time::Instant,
    ) -> Option<Self> {
        Some(Self::new(generator?(now), tsval))
    }
}

impl<'a> Repr<'a> {
    /// Whether the segment is a reset.
    #[must_use]
    pub fn is_reset(&self) -> bool {
        self.control == Control::Rst
    }

    /// Forgets the window scale option, the SACK-permitted option and SACK
    /// blocks where a stack does not implement them, as a host ignores an
    /// option it does not know (RFC 9293 section 3.1).
    pub const fn ignore_extensions(&mut self, window_scale: bool, sack: bool) {
        if !window_scale {
            self.window_scale = None;
        }
        if !sack {
            self.sack_permitted = false;
            self.sack_ranges = [None; 3];
        }
    }

    /// This segment with `extra` options and `payload` in place of its own,
    /// borrowing nothing of it.
    #[must_use]
    pub const fn with_parts<'b>(&self, extra: &'b [u8], payload: &'b [u8]) -> Repr<'b> {
        Repr {
            src_port: self.src_port,
            dst_port: self.dst_port,
            control: self.control,
            seq_number: self.seq_number,
            ack_number: self.ack_number,
            window_len: self.window_len,
            window_scale: self.window_scale,
            max_seg_size: self.max_seg_size,
            sack_permitted: self.sack_permitted,
            sack_ranges: self.sack_ranges,
            timestamp: self.timestamp,
            extra,
            layout: self.layout,
            payload,
        }
    }

    /// Parse a Transmission Control Protocol packet and return a high-level representation.
    ///
    /// # Errors
    ///
    /// As [`parse_with`](Self::parse_with) fails.
    pub fn parse<T>(
        packet: &Packet<&'a T>,
        src_addr: &IpAddress,
        dst_addr: &IpAddress,
    ) -> Result<Self>
    where
        T: AsRef<[u8]> + ?Sized,
    {
        Self::parse_with(packet, src_addr, dst_addr, false, Sum::Check)
    }

    /// Parses a segment, optionally keeping the valid prefix of a malformed
    /// list. Its checksum is checked unless `sum` says a stack in this
    /// process verified it and nothing changed the bytes since.
    ///
    /// # Errors
    ///
    /// Fails if the buffer is shorter than the header, the header length field
    /// is under 20 or past the buffer, the checksum is checked and wrong, the
    /// flags combine SYN and FIN without RST, or an option is malformed and
    /// `ignore_malformed` is false.
    pub fn parse_with<T>(
        packet: &Packet<&'a T>,
        src_addr: &IpAddress,
        dst_addr: &IpAddress,
        ignore_malformed: bool,
        sum: Sum,
    ) -> Result<Self>
    where
        T: AsRef<[u8]> + ?Sized,
    {
        packet.check_len()?;

        // Valid checksum is expected.
        if sum == Sum::Check && !packet.verify_checksum(src_addr, dst_addr) {
            return Err(Error);
        }

        // RFC 9293 processes RST before SYN or FIN.
        let control = match (packet.syn(), packet.fin(), packet.rst(), packet.psh()) {
            (false, false, false, false) => Control::None,
            (false, false, false, true) => Control::Psh,
            (true, false, false, _) => Control::Syn,
            (false, true, false, _) => Control::Fin,
            (_, _, true, _) => Control::Rst,
            _ => return Err(Error),
        };
        let ack_number = if packet.ack() {
            Some(packet.ack_number())
        } else {
            None
        };
        // Urgent data stays in the byte stream.

        let mut max_seg_size = None;
        let mut window_scale = None;
        let mut options = packet.options();
        let mut sack_permitted = false;
        let mut sack_ranges = [None, None, None];
        let mut timestamp = None;
        while !options.is_empty() {
            let (next_options, option) = match TcpOption::parse(options) {
                Ok(parsed) => parsed,
                Err(_) if ignore_malformed => break,
                Err(error) => return Err(error),
            };
            match option {
                TcpOption::EndOfList => break,
                TcpOption::MaxSegmentSize(value) => max_seg_size = Some(value),
                TcpOption::WindowScale(value) => {
                    // RFC 7323 limits the window scale to 14.
                    window_scale = Some(value.min(14));
                }
                TcpOption::SackPermitted => sack_permitted = true,
                TcpOption::SackRange([first, second, third, _]) => {
                    sack_ranges = [first, second, third];
                }
                TcpOption::TimeStamp { tsval, tsecr } => {
                    timestamp = Some(TcpTimestampRepr::new(tsval, tsecr));
                }
                // The socket has no use for unknown options; `Packet::options_iter` has them.
                TcpOption::NoOperation | TcpOption::Unknown { .. } => (),
            }
            options = next_options;
        }

        Ok(Repr {
            src_port: packet.src_port(),
            dst_port: packet.dst_port(),
            control,
            seq_number: packet.seq_number(),
            ack_number,
            window_len: packet.window_len(),
            window_scale,
            max_seg_size,
            sack_permitted,
            sack_ranges,
            timestamp,
            extra: &[],
            layout: OptionLayout {
                order: OptionOrder::WindowBeforeSack,
                align: false,
            },
            payload: packet.payload(),
        })
    }

    /// How many SACK blocks `emit` writes: those of an ACK whose segment
    /// does not offer SACK-Permitted.
    fn sack_blocks(&self) -> usize {
        if self.sack_permitted || self.ack_number.is_none() {
            return 0;
        }
        self.sack_ranges.iter().flatten().count()
    }

    /// Return the length of a header that will be emitted from this high-level representation.
    ///
    /// This should be used for buffer space calculations.
    /// The TCP header length is a multiple of 4.
    pub(crate) fn header_len(&self) -> usize {
        let mut bytes = [0; OPTIONS_MAX_LEN];
        HEADER_LEN + self.emit_options(&mut bytes)
    }

    fn emit_options(&self, bytes: &mut [u8; OPTIONS_MAX_LEN]) -> usize {
        let mut rest = &mut bytes[..];
        let mut put = |option: TcpOption<'_>, align: bool| {
            if align {
                for _ in 0..(4 - option.buffer_len() % 4) % 4 {
                    let tmp = core::mem::take(&mut rest);
                    rest = TcpOption::NoOperation.emit(tmp);
                }
            }
            let tmp = core::mem::take(&mut rest);
            rest = option.emit(tmp);
        };
        if let Some(mss) = self.max_seg_size {
            put(TcpOption::MaxSegmentSize(mss), false);
        }
        if self.layout.order == OptionOrder::WindowBeforeSack
            && let Some(scale) = self.window_scale
        {
            put(TcpOption::WindowScale(scale), self.layout.align);
        }
        if self.sack_permitted {
            put(
                TcpOption::SackPermitted,
                self.layout.align && self.timestamp.is_none(),
            );
        }
        if let Some(ts) = self.timestamp {
            put(
                TcpOption::TimeStamp {
                    tsval: ts.tsval,
                    tsecr: ts.tsecr,
                },
                self.layout.align && !self.sack_permitted,
            );
        }
        if self.layout.order == OptionOrder::WindowAfterTimestamp
            && let Some(scale) = self.window_scale
        {
            put(TcpOption::WindowScale(scale), self.layout.align);
        }
        if self.sack_blocks() > 0 {
            let [a, b, c] = self.sack_ranges;
            put(TcpOption::SackRange([a, b, c, None]), self.layout.align);
        }
        let (extra, tail) = rest.split_at_mut(self.extra.len());
        extra.copy_from_slice(self.extra);
        let length = OPTIONS_MAX_LEN - tail.len();
        let padded = (length + 3) & !3;
        tail[..padded - length].fill(0);
        padded
    }

    /// Return the length of a packet that will be emitted from this high-level representation.
    pub(crate) fn buffer_len(&self) -> usize {
        self.header_len() + self.payload.len()
    }

    /// Emit a high-level representation into a Transmission Control Protocol packet.
    ///
    /// # Panics
    ///
    /// Panics if `packet` is shorter than the header and payload. The header
    /// is at most 60 bytes, so its length always fits the data offset field.
    pub fn emit<T>(&self, packet: &mut Packet<&mut T>, src_addr: &IpAddress, dst_addr: &IpAddress)
    where
        T: AsRef<[u8]> + AsMut<[u8]> + ?Sized,
    {
        packet.set_src_port(self.src_port);
        packet.set_dst_port(self.dst_port);
        packet.set_seq_number(self.seq_number);
        packet.set_ack_number(self.ack_number.unwrap_or(SeqNumber(0)));
        packet.set_window_len(self.window_len);
        // The data offset holds no more; sockets keep their options within it.
        debug_assert!(self.header_len() <= HEADER_LEN + OPTIONS_MAX_LEN);
        packet.set_header_len(u8::try_from(self.header_len()).expect("at most 60 header bytes"));
        packet.clear_flags();
        match self.control {
            Control::None => (),
            Control::Psh => packet.set_psh(true),
            Control::Syn => packet.set_syn(true),
            Control::Fin => packet.set_fin(true),
            Control::Rst => packet.set_rst(true),
        }
        packet.set_ack(self.ack_number.is_some());
        {
            let mut bytes = [0; OPTIONS_MAX_LEN];
            let len = self.emit_options(&mut bytes);
            packet.options_mut().copy_from_slice(&bytes[..len]);
        }

        packet.set_urgent_at(0);
        packet.payload_mut()[..self.payload.len()].copy_from_slice(self.payload);

        packet.fill_checksum(src_addr, dst_addr);
    }

    /// Return the length of the segment, in terms of sequence space.
    pub(crate) const fn segment_len(&self) -> usize {
        self.payload.len() + self.control.len()
    }

    /// Return whether the segment has no flags set (except PSH) and no data.
    pub(crate) const fn is_empty(&self) -> bool {
        match self.control {
            _ if !self.payload.is_empty() => false,
            Control::Syn | Control::Fin | Control::Rst => false,
            Control::None | Control::Psh => true,
        }
    }
}

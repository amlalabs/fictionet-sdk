//! A received message, as the engine will hold it (brief step 4). Nothing
//! calls this yet: it fixes the shape before `Input::Message` lands.
//!
//! The octets stay where the driver put them, behind the owned handle `B`;
//! the engine keeps positions into them. The codec has already decoded the
//! message (`Dns.decodeWith`), so every position here is one the decoder
//! visited, and every name field is well formed (RFC 1035 sections 3.1 and
//! 4.1.4). Reading a field is reading the octets at its position, which is
//! how the spec's decoder reads it, so the view of a `Message` is the
//! decoded message and needs no law about the codec.

use crate::names::Name;
use fictionet_core::domain_names::fold_case;

/// The octets of a received message. The handle is moved into the engine
/// with the message and handed back with any result that names parts of it.
pub trait Octets {
    /// The whole message.
    fn octets(&self) -> &[u8];
}

/// One resource record as the decoder found it (RFC 1035 section 4.1.3):
/// where its owner name starts, the fixed fields after the name, and where
/// its RDATA starts and ends.
#[derive(Clone, Copy)]
pub struct Record {
    pub name_at: u16,
    pub kind: u16,
    pub class: u16,
    pub ttl: u32,
    pub data_start: u16,
    pub data_end: u16,
}

impl Record {
    pub const ZERO: Record = Record {
        name_at: 0,
        kind: 0,
        class: 0,
        ttl: 0,
        data_start: 0,
        data_end: 0,
    };
}

/// Room for every record a message can carry. A message is at most 65,535
/// octets (RFC 1035 section 4.2.2) with a 12-octet header (4.1.1), and a
/// record takes at least 11 octets: one for a root or pointer owner name,
/// ten for TYPE, CLASS, TTL and RDLENGTH (4.1.3). So a message holds at
/// most (65,535 - 12) / 11 = 5,956 records, and a table of this size fits
/// every message the codec decodes (`messageFits_of_below`).
pub const RECORDS: usize = 5956;

/// A decoded message with at most `R` records in its three sections:
/// the answers first, then the authority records, then the additional
/// records, as RFC 1035 section 4.1 orders them.
pub struct Message<B, const R: usize> {
    pub octets: B,
    /// Where the question's name starts; the question count is in the
    /// header.
    pub question_at: u16,
    /// Where the question section ends. With one question, its QTYPE and
    /// QCLASS are the four octets before this (RFC 1035 section 4.1.2).
    pub question_end: u16,
    pub records: [Record; R],
    pub answers: u16,
    pub authorities: u16,
    pub additionals: u16,
}

/// The octet at `at`, or 0 past the end.
pub(crate) fn octet(bytes: &[u8], at: usize) -> u8 {
    if at < bytes.len() { bytes[at] } else { 0 }
}

/// The two octets at `at` as a big-endian number, 0 past the end.
pub(crate) fn be16(bytes: &[u8], at: usize) -> u16 {
    ((octet(bytes, at) as u16) << 8) | (octet(bytes, at + 1) as u16)
}

/// The four octets at `at` as a big-endian number, 0 past the end.
#[allow(dead_code)]
pub(crate) fn be32(bytes: &[u8], at: usize) -> u32 {
    ((be16(bytes, at) as u32) << 16) | (be16(bytes, at + 2) as u32)
}

/// The octets hold a whole header (RFC 1035 section 4.1.1, 12 octets) with
/// QR clear: a query.
pub fn query_header(bytes: &[u8]) -> bool {
    (bytes.len() >= 12) & (octet(bytes, 2) < 128)
}

impl<B: Octets, const R: usize> Message<B, R> {
    /// RFC 1035 section 4.1.1: the ID.
    pub fn id(&self) -> u16 {
        let bytes = self.octets.octets();
        ((octet(bytes, 0) as u16) << 8) | (octet(bytes, 1) as u16)
    }

    /// QR: a response.
    pub fn response(&self) -> bool {
        let bytes = self.octets.octets();
        octet(bytes, 2) >= 128
    }

    /// AA: an authoritative answer.
    pub fn authoritative(&self) -> bool {
        let bytes = self.octets.octets();
        (octet(bytes, 2) >> 2) & 1 == 1
    }

    /// TC: truncated.
    pub fn truncated(&self) -> bool {
        let bytes = self.octets.octets();
        (octet(bytes, 2) >> 1) & 1 == 1
    }

    /// RCODE, the header's four bits.
    pub fn rcode(&self) -> u8 {
        let bytes = self.octets.octets();
        octet(bytes, 3) & 15
    }

    /// OPCODE, the header's four bits after QR.
    pub fn opcode(&self) -> u8 {
        let bytes = self.octets.octets();
        (octet(bytes, 2) >> 3) & 15
    }

    /// QDCOUNT: the number of questions.
    pub fn question_count(&self) -> u16 {
        be16(self.octets.octets(), 4)
    }

    /// The message's length in octets.
    pub fn size(&self) -> usize {
        self.octets.octets().len()
    }

    /// The one question is `name`, `qtype` and `qclass`: the name without
    /// regard to ASCII case, QTYPE and QCLASS exactly (RFC 1035 sections
    /// 2.3.3 and 4.1.2).
    pub fn question_is(&self, name: &Name, qtype: u16, qclass: u16) -> bool {
        let end = self.question_end as usize;
        if end < 4 {
            return false;
        }
        let bytes = self.octets.octets();
        if be16(bytes, end - 4) != qtype {
            return false;
        }
        if be16(bytes, end - 2) != qclass {
            return false;
        }
        self.name_is(self.question_at as usize, name)
    }

    /// The TTL field of the first OPT row among the additional rows, if
    /// there is one (RFC 6891 section 6.1.1: OPT is TYPE 41 and belongs to
    /// the additional section). The `at < R` test keeps the index in
    /// bounds; it never fails on a decoded message, whose rows all fit a
    /// table of `RECORDS` rows.
    fn opt_ttl(&self) -> Option<u32> {
        let mut at = self.answers as usize + self.authorities as usize;
        let end = at + self.additionals as usize;
        while at < end {
            if at < R {
                let row = self.records[at];
                if row.kind == 41 {
                    return Some(row.ttl);
                }
            }
            at += 1;
        }
        None
    }

    /// A referral: AA clear, NS (TYPE 2) in the authority section and no
    /// SOA (TYPE 6) there. It is read from NS and SOA, never from RA (RFC
    /// 1034 section 4.3.1, RFC 2308 section 2.2). One pass over the
    /// authority rows, stopping at an SOA; the end is kept within the
    /// table, which a decoded message never exceeds.
    pub fn referral(&self) -> bool {
        if self.authoritative() {
            return false;
        }
        let mut at = self.answers as usize;
        let mut end = at + self.authorities as usize;
        if end > R {
            end = R;
        }
        let mut ns = false;
        while at < end {
            let kind = self.records[at].kind;
            if kind == 6 {
                return false;
            }
            if kind == 2 {
                ns = true;
            }
            at += 1;
        }
        ns
    }

    /// The message carries OPT (RFC 6891 section 6.1.1).
    pub fn has_opt(&self) -> bool {
        self.opt_ttl().is_some()
    }

    /// How many OPT rows the additional section holds, counted up to two:
    /// a second one is already a format error (RFC 6891 section 6.1.1).
    fn opts_up_to_two(&self) -> u8 {
        let mut at = self.answers as usize + self.authorities as usize;
        let end = at + self.additionals as usize;
        let mut seen = 0;
        while at < end {
            if at < R {
                let row = self.records[at];
                if row.kind == 41 {
                    if seen == 1 {
                        return 2;
                    }
                    seen = 1;
                }
            }
            at += 1;
        }
        seen
    }

    /// OPT names an EDNS version other than 0: VERSION is the second octet
    /// of OPT's TTL (RFC 6891 section 6.1.3).
    fn other_version(&self) -> bool {
        match self.opt_ttl() {
            Some(ttl) => (ttl >> 16) & 255 != 0,
            None => false,
        }
    }

    /// QTYPE of the question that ends the question section (RFC 1035
    /// section 4.1.2: the four octets before its end are QTYPE and QCLASS).
    fn last_question_type(&self) -> u16 {
        let end = self.question_end as usize;
        if end < 4 {
            return 0;
        }
        be16(self.octets.octets(), end - 4)
    }

    /// `immediateError`: the RCODE a server returns for a query at once,
    /// before any zone is read, in the spec's order. FORMERR (1) for two
    /// OPT records (RFC 6891 section 6.1.1) or several questions in a
    /// standard query (RFC 9619 section 4); BADVERS (16) for an EDNS
    /// version other than 0 (RFC 6891 section 6.1.3); NOTIMP (4) for
    /// another opcode (RFC 1035 section 4.1.1); FORMERR for a query with no
    /// question; REFUSED (5) for a zone transfer (QTYPE 251 or 252), which
    /// this server does not offer. None for a query to answer.
    pub fn immediate_error(&self) -> Option<u16> {
        if self.opts_up_to_two() > 1 {
            return Some(1);
        }
        let opcode = self.opcode();
        let questions = self.question_count();
        if (opcode == 0) & (questions > 1) {
            return Some(1);
        }
        if self.other_version() {
            return Some(16);
        }
        if opcode != 0 {
            return Some(4);
        }
        if questions != 1 {
            return Some(1);
        }
        let qtype = self.last_question_type();
        if (qtype == 251) | (qtype == 252) {
            return Some(5);
        }
        None
    }

    /// RFC 6891 section 6.1.3: the 12-bit RCODE, the high octet of OPT's
    /// TTL above the header's four bits; without OPT, the header's four
    /// bits.
    pub fn full_rcode(&self) -> u16 {
        let low = self.rcode() as u16;
        match self.opt_ttl() {
            Some(ttl) => ((ttl >> 24) as u16) * 16 + low,
            None => low,
        }
    }

    /// The name at `at` is `name` without regard to ASCII case (RFC 1035
    /// sections 2.3.3 and 4.1.4). A pointer goes to an earlier name field
    /// (the decoder's table holds only prior occurrences), so the walk
    /// takes at most as many steps as the message has octets.
    pub fn name_is(&self, at: usize, name: &Name) -> bool {
        let bytes = self.octets.octets();
        let mut here = at;
        let mut mine = 0;
        let mut fuel = bytes.len();
        while fuel > 0 {
            fuel -= 1;
            let tag = octet(bytes, here);
            if tag >= 192 {
                here = (((tag & 63) as usize) << 8) | (octet(bytes, here + 1) as usize);
            } else {
                if !self.label_is(here, name, mine) {
                    return false;
                }
                if tag == 0 {
                    return true;
                }
                here += tag as usize + 1;
                mine += tag as usize + 1;
            }
        }
        false
    }

    /// The label at `here` is the label at `mine` in `name`: the same
    /// length octet and the same octets without regard to ASCII case.
    fn label_is(&self, here: usize, name: &Name, mine: usize) -> bool {
        let bytes = self.octets.octets();
        if mine >= name.len as usize {
            return false;
        }
        let tag = octet(bytes, here);
        if name.wire[mine] != tag {
            return false;
        }
        let mut k = 1;
        while k <= tag as usize {
            let theirs = fold_case(octet(bytes, here + k));
            let ours = if mine + k < 255 {
                fold_case(name.wire[mine + k])
            } else {
                0
            };
            if theirs != ours {
                return false;
            }
            k += 1;
        }
        true
    }
}

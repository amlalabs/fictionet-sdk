//! Messages: Ethernet MAC headers and 802.1Q tagged MAC headers, after
//! IEEE 802.3 clause 3 and IEEE 802.1Q clause 9.
//!
//! Headers end before client data, padding and the frame check sequence.
//! A length/type value up to 1500 counts client data octets; a value from
//! 1536 on is an EtherType. Values between those ranges are undefined.

use fictionet_codec::layout;

layout! {
    /// The destination, source and length/type of a basic MAC frame.
    /// A type of 0x8100 introduces an 802.1Q tag instead of client data.
    pub struct Header {
        destination: [u8; 6],
        source: [u8; 6] where { source[0] & 1 == 0, else Flaw::Tag },
        length_type: u16 be where { length_type <= 1500 || length_type >= 1536, else Flaw::Tag },
    }
}

layout! {
    /// Tag control information. VLAN zero carries priority alone; VLAN
    /// 4095 is reserved and may not be transmitted in a tag.
    pub struct TagControl: u16 be {
        priority: 3,
        drop_eligible: 1,
        vlan: 12 where (0..=4094, else Flaw::Tag),
    }
}

layout! {
    /// A MAC header with one Ethernet encoded 802.1Q tag. The inner
    /// length/type describes the client data following this header.
    pub struct TaggedHeader {
        destination: [u8; 6],
        source: [u8; 6] where { source[0] & 1 == 0, else Flaw::Tag },
        tag_protocol: u16 be where (0x8100, else Flaw::Tag),
        control: TagControl,
        length_type: u16 be where { length_type <= 1500 || length_type >= 1536, else Flaw::Tag },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_codec::Parse;
    use fictionet_codec::error::Flaw;
    use fictionet_codec::layout::Layout;
    use fictionet_core::{Piece, SM, Source, Time};

    #[test]
    fn headers_preserve_fields_across_every_cut_and_leave_payload() -> Result<(), Flaw> {
        for length_type in [0, 1500, 1536, u16::MAX] {
            let header = Header {
                destination: [255; 6],
                source: [2; 6],
                length_type,
            };
            let bytes = emit_in(Header::emitter(&header, &[])?, 1);
            let found = same_however_cut(Header::parser, &bytes)?;
            assert!(found.into_iter().all(|fed| fed.found() == header));
            let mut piece = Piece::new(bytes.as_slice());
            let mut parser = Header::parser();
            parser.step(Time(0), &mut piece);
            assert!(parser.next().is_some());
            let mut payload = Piece::new([9; 7]);
            assert!(parser.step(Time(0), &mut payload).is_none());
            assert!(payload.start() == 0);
            for cut in 1..bytes.len() {
                let mut parser = Header::parser();
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Flaw::Size)?),
                );
                assert!(parser.end().is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn tags_preserve_fields_and_reject_reserved_or_oversized_values() -> Result<(), Flaw> {
        for vlan in [0, 1, 4094] {
            let header = TaggedHeader {
                destination: [255; 6],
                source: [2; 6],
                tag_protocol: 0x8100,
                control: TagControl {
                    priority: 7,
                    drop_eligible: 1,
                    vlan,
                },
                length_type: 0x86dd,
            };
            let bytes = emit_in(TaggedHeader::emitter(&header, &[])?, 3);
            assert!(
                same_however_cut(TaggedHeader::parser, &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == header)
            );
        }
        for control in [
            TagControl {
                priority: 8,
                drop_eligible: 0,
                vlan: 0,
            },
            TagControl {
                priority: 0,
                drop_eligible: 2,
                vlan: 0,
            },
            TagControl {
                priority: 0,
                drop_eligible: 0,
                vlan: 4095,
            },
        ] {
            assert!(TagControl::emitter(&control, &[]).is_err());
        }
        Ok(())
    }

    #[test]
    fn tagged_headers_require_the_tag_protocol_and_defined_length_type() -> Result<(), Flaw> {
        let mut header = TaggedHeader {
            destination: [255; 6],
            source: [2; 6],
            tag_protocol: 0x8100,
            control: TagControl {
                priority: 0,
                drop_eligible: 0,
                vlan: 0,
            },
            length_type: 0x800,
        };
        let mut bytes = emit_in(TaggedHeader::emitter(&header, &[])?, 1);
        *bytes.get_mut(12).ok_or(Flaw::Size)? ^= 1;
        assert!(same_however_cut(TaggedHeader::parser, &bytes).is_err());
        header.tag_protocol = 0x88a8;
        assert!(TaggedHeader::emitter(&header, &[]).is_err());
        header.tag_protocol = 0x8100;
        header.length_type = 1501;
        assert!(TaggedHeader::emitter(&header, &[]).is_err());
        Ok(())
    }

    #[test]
    fn invalid_source_and_length_type_are_rejected_when_read_and_written() -> Result<(), Flaw> {
        let mut header = Header {
            destination: [0; 6],
            source: [2; 6],
            length_type: 1500,
        };
        for length_type in 1501..1536 {
            header.length_type = length_type;
            assert!(Header::emitter(&header, &[]).is_err());
        }
        header.length_type = 0x800;
        header.source = [1; 6];
        assert!(Header::emitter(&header, &[]).is_err());
        header.source = [2; 6];
        let mut bytes = emit_in(Header::emitter(&header, &[])?, 7);
        *bytes.get_mut(6).ok_or(Flaw::Size)? |= 1;
        assert!(same_however_cut(Header::parser, &bytes).is_err());
        Ok(())
    }
}

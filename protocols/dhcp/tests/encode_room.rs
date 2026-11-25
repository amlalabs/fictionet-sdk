//! Output buffers too short for option overload: option 52 and 'end' take
//! four octets of the options field (RFC 2131 section 4.1), so 241 to 243
//! octets have no room and the encoder says so instead of writing past the
//! buffer.

use fictionet_proto_dhcp::dhcp;

const fn fixed(overload: dhcp::Overload) -> dhcp::Fixed {
    dhcp::Fixed {
        header: dhcp::Header {
            op: 2,
            htype: 1,
            hlen: 6,
            hops: 0,
            xid: 1,
            secs: 0,
            flags: 0,
            ciaddr: 0,
            yiaddr: 0,
            siaddr: 0,
            giaddr: 0,
        },
        chaddr: [0; 16],
        overload,
    }
}

#[test]
fn overload_needs_four_octets_of_options() {
    let entries = [
        dhcp::OptionEntry {
            code: 53,
            start: 0,
            len: 1,
        },
        dhcp::OptionEntry {
            code: 52,
            start: 1,
            len: 1,
        },
    ];
    for (overload, octet) in [
        (dhcp::Overload::File, 1u8),
        (dhcp::Overload::Sname, 2),
        (dhcp::Overload::Both, 3),
    ] {
        let values = [5u8, octet];
        for size in 241..=243 {
            let mut out = vec![0u8; size];
            let got = dhcp::encode_message(&fixed(overload), &[], &[], &entries, &values, &mut out);
            assert_eq!(got, Err(dhcp::EncodeError::NoRoom), "{size} octets");
        }
        let mut out = vec![0u8; 244];
        let got = dhcp::encode_message(&fixed(overload), &[], &[], &entries, &values, &mut out);
        assert_eq!(got, Ok(244));
        assert!(dhcp::decode(&out).is_ok());
    }
}

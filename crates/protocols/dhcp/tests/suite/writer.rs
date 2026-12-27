//! The option writer: an option that does not fit leaves nothing of itself
//! in the message. RFC 3396: instances of an option "are concatenated
//! together to form a single option prior to processing", so a part
//! written alone would be read as the whole value.

use fictionet_proto_dhcp::dhcp;

const fn fixed() -> dhcp::Fixed {
    dhcp::Fixed {
        header: dhcp::Header {
            op: 1,
            htype: 1,
            hlen: 6,
            hops: 0,
            xid: 7,
            secs: 0,
            flags: 0,
            ciaddr: 0,
            yiaddr: 0,
            siaddr: 0,
            giaddr: 0,
        },
        chaddr: [0; 16],
        overload: dhcp::Overload::None,
    }
}

#[test]
fn an_option_that_does_not_fit_is_left_out() {
    let mut out = [0u8; 576];
    let mut w = dhcp::Writer::start(&fixed(), &[], &[], &mut out).expect("starts");
    w.option(53, &[1], &mut out).expect("fits");
    let long = [b'a'; 400];
    assert_eq!(
        w.option(77, &long, &mut out),
        Err(dhcp::EncodeError::NoRoom)
    );
    w.option(12, b"host", &mut out).expect("fits");
    let n = w.finish(300, &mut out).expect("finishes");
    let m = dhcp::decode(&out[..n]).expect("decodes");
    assert_eq!(m.kind, dhcp::MessageType::Discover);
    let mut v = [0u8; 600];
    assert_eq!(
        dhcp::option(&out[..n], m.overload, 77, &mut v),
        dhcp::Value::Absent
    );
    assert_eq!(
        dhcp::option(&out[..n], m.overload, 12, &mut v),
        dhcp::Value::Held(4)
    );
    assert_eq!(&v[..4], b"host");
}

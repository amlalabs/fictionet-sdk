//! The structs read and written by fictionet-pz and by zerocopy 0.8 agree on
//! random octets, short inputs included: the same fields, the same rest, the
//! same octets written back.
use fictionet_pz::{FromBytes as _, IntoBytes as _};
use fictionet_pz_check::{
    Ethernet, EthernetIpv4, Ipv4, OffsetWord, Packed32, Packed64, Signed, TcpHeader,
};
use zerocopy::{FromBytes as _, IntoBytes as _};

mod zc {
    use zerocopy::network_endian::{U16, U32};
    use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
    #[repr(C)]
    pub struct TcpHeader {
        pub src_port: U16,
        pub dst_port: U16,
        pub seq: U32,
        pub ack: U32,
        pub off_flags: U16,
        pub window: U16,
        pub checksum: U16,
        pub urgent: U16,
    }

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
    #[repr(C)]
    pub struct Ethernet {
        pub destination: [u8; 6],
        pub source: [u8; 6],
        pub ether_type: U16,
    }

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
    #[repr(C)]
    pub struct Ipv4 {
        pub version_ihl: u8,
        pub tos: u8,
        pub total_length: U16,
        pub id: U16,
        pub fragment: U16,
        pub ttl: u8,
        pub protocol: u8,
        pub checksum: U16,
        pub source: [u8; 4],
        pub destination: [u8; 4],
    }

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
    #[repr(C)]
    pub struct EthernetIpv4 {
        pub ethernet: Ethernet,
        pub ip: Ipv4,
    }

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
    #[repr(C)]
    pub struct Signed {
        pub kind: [u8; 6],
        pub key: [u8; 32],
        pub signature: [u8; 64],
    }
}

const fn next(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

fn octets(x: &mut u64, max: u64) -> Vec<u8> {
    let len = usize::try_from(next(x) % max).expect("small");
    (0..len).map(|_| next(x).to_le_bytes()[0]).collect()
}

#[test]
fn tcp_reads_and_writes_as_zerocopy() {
    let mut x = 0x1234_5678_9abc_def0;
    for _ in 0..50_000 {
        let buf = octets(&mut x, 30);
        let ours = TcpHeader::read_from_prefix(&buf);
        let theirs = zc::TcpHeader::read_from_prefix(&buf);
        assert_eq!(ours.is_ok(), theirs.is_ok());
        let (Ok((p, pr)), Ok((z, zr))) = (ours, theirs) else {
            continue;
        };
        assert_eq!(pr, zr);
        assert_eq!(p.src_port.get(), z.src_port.get());
        assert_eq!(p.dst_port.get(), z.dst_port.get());
        assert_eq!(p.seq.get(), z.seq.get());
        assert_eq!(p.ack.get(), z.ack.get());
        let word = z.off_flags.get();
        assert_eq!(u16::from(p.data_offset()), word >> 12);
        assert_eq!(u16::from(p.reserved()), (word >> 9) & 7);
        assert_eq!(p.flags(), word & 0x1ff);
        assert_eq!(p.window.get(), z.window.get());
        assert_eq!(p.checksum.get(), z.checksum.get());
        assert_eq!(p.urgent.get(), z.urgent.get());
        assert_eq!(&p.as_bytes()[..], z.as_bytes());
        let mut ours = vec![0xa5; buf.len()];
        let mut theirs = vec![0xa5; buf.len()];
        assert!(p.write_to_prefix(&mut ours).is_ok());
        assert!(z.write_to_prefix(&mut theirs).is_ok());
        assert_eq!(ours, theirs);
    }
}

/// Bit fields of the one-octet words read as the number shifted and masked:
/// every 16-bit word, and random 32- and 64-bit ones.
#[test]
fn bit_getters_read_every_word() {
    for word in 0..=u16::MAX {
        let (w, _) = OffsetWord::read_from_prefix(&word.to_be_bytes()).unwrap();
        assert_eq!(u16::from(w.data_offset()), word >> 12);
        assert_eq!(u16::from(w.reserved()), (word >> 8) & 15);
        assert_eq!(u16::from(w.flags()), word & 0xff);
        let mut tcp = [0u8; 20];
        tcp[12..14].copy_from_slice(&word.to_be_bytes());
        let (t, _) = TcpHeader::read_from_prefix(&tcp).unwrap();
        assert_eq!(u16::from(t.data_offset()), word >> 12);
        assert_eq!(u16::from(t.reserved()), (word >> 9) & 7);
        assert_eq!(t.flags(), word & 0x1ff);
    }
    let mut x = 0x005e_ed0f_ba5e_ba11;
    for _ in 0..200_000 {
        let v = next(&mut x);
        let (p, _) = Packed32::read_from_prefix(&(v as u32).to_be_bytes()).unwrap();
        let v32 = v as u32;
        assert_eq!(u32::from(p.high()), v32 >> 28);
        assert_eq!(u32::from(p.next()), (v32 >> 24) & 0xf);
        assert_eq!(u32::from(p.second()), (v32 >> 16) & 0xff);
        assert_eq!(u32::from(p.third()), (v32 >> 13) & 0x7);
        assert_eq!(u32::from(p.fourth()), (v32 >> 8) & 0x1f);
        assert_eq!(u32::from(p.last()), v32 & 0xff);
        let (q, _) = Packed64::read_from_prefix(&v.to_be_bytes()).unwrap();
        assert_eq!(u64::from(q.top()), v >> 63);
        assert_eq!(u64::from(q.rest()), (v >> 56) & 0x7f);
        assert_eq!(u64::from(q.second()), (v >> 48) & 0xff);
        assert_eq!(u64::from(q.third()), (v >> 46) & 0x3);
        assert_eq!(u64::from(q.fourth()), (v >> 40) & 0x3f);
        assert_eq!(u64::from(q.o4()), (v >> 32) & 0xff);
        assert_eq!(u64::from(q.o5()), (v >> 24) & 0xff);
        assert_eq!(u64::from(q.o6()), (v >> 16) & 0xff);
        assert_eq!(u64::from(q.o7()), (v >> 8) & 0xff);
        assert_eq!(u64::from(q.o8()), v & 0xff);
    }
}

#[test]
fn bit_setters_change_only_their_bits() {
    let mut x = 0x0bad_cafe_f00d_1234;
    for _ in 0..50_000 {
        let mut buf = [0u8; 20];
        for b in &mut buf {
            *b = next(&mut x).to_le_bytes()[0];
        }
        let Ok((mut h, _)) = TcpHeader::read_from_prefix(&buf) else {
            unreachable!()
        };
        let before = h;
        let v = next(&mut x);
        let offset = v.to_le_bytes()[0];
        let flags = u16::from_le_bytes([v.to_le_bytes()[1], v.to_le_bytes()[2]]);
        h.set_data_offset(offset);
        assert_eq!(h.data_offset(), offset & 0xf);
        assert_eq!(h.reserved(), before.reserved());
        assert_eq!(h.flags(), before.flags());
        h.set_flags(flags);
        assert_eq!(h.flags(), flags & 0x1ff);
        assert_eq!(h.data_offset(), offset & 0xf);
        assert_eq!(h.reserved(), before.reserved());
        assert_eq!(h.seq, before.seq);
        assert_eq!(h.window, before.window);
    }
}

#[test]
fn nested_and_long_arrays_read_and_write_as_zerocopy() {
    let mut x = 0x9e37_79b9_7f4a_7c15;
    for _ in 0..20_000 {
        let buf = octets(&mut x, 120);
        let ours = EthernetIpv4::read_from_prefix(&buf);
        let theirs = zc::EthernetIpv4::read_from_prefix(&buf);
        assert_eq!(ours.is_ok(), theirs.is_ok());
        if let (Ok((p, pr)), Ok((z, zr))) = (ours, theirs) {
            assert_eq!(pr, zr);
            assert_eq!(p.ethernet.destination, z.ethernet.destination);
            assert_eq!(p.ethernet.source, z.ethernet.source);
            assert_eq!(p.ethernet.ether_type.get(), z.ethernet.ether_type.get());
            assert_eq!(p.ip.total_length.get(), z.ip.total_length.get());
            assert_eq!(p.ip.source, z.ip.source);
            assert_eq!(p.ip.fragment_offset(), z.ip.fragment.get() & 0x1fff);
            assert_eq!(&p.as_bytes()[..], z.as_bytes());
        }
        let ours = Signed::read_from_prefix(&buf);
        let theirs = zc::Signed::read_from_prefix(&buf);
        assert_eq!(ours.is_ok(), theirs.is_ok());
        if let (Ok((p, pr)), Ok((z, zr))) = (ours, theirs) {
            assert_eq!(pr, zr);
            assert_eq!(p.kind, z.kind);
            assert_eq!(p.key, z.key);
            assert_eq!(p.signature, z.signature);
            assert_eq!(&p.as_bytes()[..], z.as_bytes());
        }
        let ours = Ethernet::read_from_prefix(&buf);
        let theirs = zc::Ethernet::read_from_prefix(&buf);
        assert_eq!(ours.is_ok(), theirs.is_ok());
    }
}

#[test]
fn ipv4_checks_in_order() {
    let mut x = 0x2545_f491_4f6c_dd1d;
    for _ in 0..50_000 {
        let buf = octets(&mut x, 26);
        let found = Ipv4::parse(&buf);
        let Ok((z, _)) = zc::Ipv4::read_from_prefix(&buf) else {
            assert_eq!(found, Err(fictionet_pz_check::Error::Short));
            continue;
        };
        let version = z.version_ihl >> 4;
        let ihl = z.version_ihl & 0xf;
        let want = if version != 4 {
            Err(fictionet_pz_check::Error::Version)
        } else if ihl < 5 {
            Err(fictionet_pz_check::Error::HeaderLength)
        } else if z.total_length.get() < 20 {
            Err(fictionet_pz_check::Error::TotalLength)
        } else {
            Ok(())
        };
        assert_eq!(found.map(|_| ()), want);
    }
}

#[test]
fn options_are_cut_at_their_length() {
    use fictionet_pz_check::{Error, option};
    assert_eq!(option(&[]), Err(Error::OptionCut));
    assert_eq!(option(&[1]), Err(Error::OptionCut));
    assert_eq!(option(&[1, 1]), Err(Error::OptionLength));
    assert_eq!(option(&[1, 5, 9, 9]), Err(Error::OptionCut));
    let Ok((head, value, after)) = option(&[7, 4, 9, 8, 3]) else {
        unreachable!()
    };
    assert_eq!((head.kind, head.length), (7, 4));
    assert_eq!(value, &[9, 8]);
    assert_eq!(after, &[3]);
}

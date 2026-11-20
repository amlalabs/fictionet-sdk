//! fictionet-pz against zerocopy 0.8 on the same structs and the same work:
//! a view of a TCP header with every field read, a long-array record read
//! through a view (two octets used) and by value, a nested header read, and
//! writes. Each row's result is checked against the other side before timing.
use divan::{Bencher, black_box};
use fictionet_pz::{FromBytes as _, IntoBytes as _, Ref};
use fictionet_pz_check::{EthernetIpv4, Signed, TcpHeader};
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

    #[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy)]
    #[repr(C)]
    pub struct Signed {
        pub kind: [u8; 6],
        pub key: [u8; 32],
        pub signature: [u8; 64],
    }
}

fn main() {
    let packet = packet();
    assert_eq!(tcp_all_pz(&packet), tcp_all_zc(&packet));
    assert_eq!(signed_view_pz(&packet), signed_view_zc(&packet));
    assert_eq!(signed_sum_pz(&packet), signed_sum_zc(&packet));
    assert_eq!(nested_pz(&packet), nested_zc(&packet));
    let (mut a, mut b) = ([0u8; 128], [0u8; 128]);
    signed_write_pz(&packet, &mut a);
    signed_write_zc(&packet, &mut b);
    assert_eq!(a, b);
    divan::main();
}

fn packet() -> [u8; 128] {
    let mut p = [0u8; 128];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for b in &mut p {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *b = x.to_le_bytes()[0];
    }
    p
}

#[inline(never)]
fn tcp_all_pz(p: &[u8]) -> Option<u64> {
    let Ok((h, _)) = Ref::<&[u8], TcpHeader>::from_prefix(p) else {
        return None;
    };
    Some(
        u64::from(h.src_port.get())
            + u64::from(h.dst_port.get())
            + u64::from(h.seq.get())
            + u64::from(h.ack.get())
            + u64::from(h.data_offset())
            + u64::from(h.flags())
            + u64::from(h.window.get())
            + u64::from(h.checksum.get())
            + u64::from(h.urgent.get()),
    )
}

#[inline(never)]
fn tcp_all_zc(p: &[u8]) -> Option<u64> {
    let Ok((h, _)) = zc::TcpHeader::ref_from_prefix(p) else {
        return None;
    };
    let word = h.off_flags.get();
    Some(
        u64::from(h.src_port.get())
            + u64::from(h.dst_port.get())
            + u64::from(h.seq.get())
            + u64::from(h.ack.get())
            + u64::from(word >> 12)
            + u64::from(word & 0x1ff)
            + u64::from(h.window.get())
            + u64::from(h.checksum.get())
            + u64::from(h.urgent.get()),
    )
}

#[inline(never)]
fn signed_view_pz(p: &[u8]) -> Option<u32> {
    let Ok((s, _)) = Ref::<&[u8], Signed>::from_prefix(p) else {
        return None;
    };
    Some(u32::from(s.key[0]) + u32::from(s.signature[63]))
}

#[inline(never)]
fn signed_view_zc(p: &[u8]) -> Option<u32> {
    let Ok((s, _)) = zc::Signed::ref_from_prefix(p) else {
        return None;
    };
    Some(u32::from(s.key[0]) + u32::from(s.signature[63]))
}

#[inline(never)]
fn signed_sum_pz(p: &[u8]) -> Option<u32> {
    let Ok((s, _)) = Signed::read_from_prefix(p) else {
        return None;
    };
    Some(
        s.key
            .iter()
            .chain(&s.signature)
            .chain(&s.kind)
            .map(|&b| u32::from(b))
            .sum(),
    )
}

#[inline(never)]
fn signed_sum_zc(p: &[u8]) -> Option<u32> {
    let Ok((s, _)) = zc::Signed::read_from_prefix(p) else {
        return None;
    };
    Some(
        s.key
            .iter()
            .chain(&s.signature)
            .chain(&s.kind)
            .map(|&b| u32::from(b))
            .sum(),
    )
}

#[inline(never)]
fn nested_pz(p: &[u8]) -> Option<u32> {
    let Ok((h, _)) = Ref::<&[u8], EthernetIpv4>::from_prefix(p) else {
        return None;
    };
    Some(
        u32::from(h.ethernet.ether_type.get())
            + u32::from(h.ip.total_length.get())
            + u32::from(h.ip.ttl),
    )
}

#[inline(never)]
fn nested_zc(p: &[u8]) -> Option<u32> {
    let Ok((h, _)) = zc::EthernetIpv4::ref_from_prefix(p) else {
        return None;
    };
    Some(
        u32::from(h.ethernet.ether_type.get())
            + u32::from(h.ip.total_length.get())
            + u32::from(h.ip.ttl),
    )
}

#[inline(never)]
fn signed_write_pz(p: &[u8], out: &mut [u8]) -> bool {
    let Ok((s, _)) = Signed::read_from_prefix(p) else {
        return false;
    };
    s.write_to_prefix(out).is_ok()
}

#[inline(never)]
fn signed_write_zc(p: &[u8], out: &mut [u8]) -> bool {
    let Ok((s, _)) = zc::Signed::read_from_prefix(p) else {
        return false;
    };
    s.write_to_prefix(out).is_ok()
}

#[divan::bench]
fn tcp_view_all_fields_pz(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| tcp_all_pz(black_box(&p)));
}

#[divan::bench]
fn tcp_view_all_fields_zerocopy(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| tcp_all_zc(black_box(&p)));
}

#[divan::bench]
fn signed_view_two_octets_pz(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| signed_view_pz(black_box(&p)));
}

#[divan::bench]
fn signed_view_two_octets_zerocopy(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| signed_view_zc(black_box(&p)));
}

#[divan::bench]
fn signed_read_sum_pz(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| signed_sum_pz(black_box(&p)));
}

#[divan::bench]
fn signed_read_sum_zerocopy(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| signed_sum_zc(black_box(&p)));
}

#[divan::bench]
fn nested_view_pz(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| nested_pz(black_box(&p)));
}

#[divan::bench]
fn nested_view_zerocopy(b: Bencher<'_, '_>) {
    let p = packet();
    b.bench_local(|| nested_zc(black_box(&p)));
}

#[divan::bench]
fn signed_copy_write_pz(b: Bencher<'_, '_>) {
    let p = packet();
    let mut out = [0u8; 128];
    b.bench_local(|| signed_write_pz(black_box(&p), black_box(&mut out)));
}

#[divan::bench]
fn signed_copy_write_zerocopy(b: Bencher<'_, '_>) {
    let p = packet();
    let mut out = [0u8; 128];
    b.bench_local(|| signed_write_zc(black_box(&p), black_box(&mut out)));
}

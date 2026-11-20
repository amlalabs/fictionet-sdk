//! The UDP header against etherparse 0.21 on the same work: read the four
//! fields of a header at the front of a datagram (with the Length check), and
//! write a header's eight octets. Each row's result is checked against the
//! other side before timing.
use divan::{Bencher, black_box};
use fictionet_proto_udp::udp::Header;

fn main() {
    let d = datagram();
    assert_eq!(parse_pz(&d), parse_etherparse_slice(&d));
    assert_eq!(parse_pz(&d), parse_etherparse(&d));
    assert_eq!(
        write_pz(53, 4000, 1480, 0xbeef),
        write_etherparse(53, 4000, 1480, 0xbeef)
    );
    divan::main();
}

fn datagram() -> [u8; 64] {
    let mut d = [7u8; 64];
    d[..8].copy_from_slice(&[0x13, 0x88, 0x00, 0x35, 0x00, 0x40, 0xab, 0xcd]);
    d
}

#[inline(never)]
fn parse_pz(d: &[u8]) -> Option<(u16, u16, u16, u16, usize)> {
    let Ok((h, rest)) = Header::parse(d) else {
        return None;
    };
    Some((
        h.source.get(),
        h.destination.get(),
        h.length.get(),
        h.checksum.get(),
        rest.len(),
    ))
}

#[inline(never)]
fn parse_etherparse_slice(d: &[u8]) -> Option<(u16, u16, u16, u16, usize)> {
    let Ok(h) = etherparse::UdpHeaderSlice::from_slice(d) else {
        return None;
    };
    if h.length() < 8 {
        return None;
    }
    Some((
        h.source_port(),
        h.destination_port(),
        h.length(),
        h.checksum(),
        d.len() - 8,
    ))
}

#[inline(never)]
fn parse_etherparse(d: &[u8]) -> Option<(u16, u16, u16, u16, usize)> {
    let Ok((h, rest)) = etherparse::UdpHeader::from_slice(d) else {
        return None;
    };
    if h.length < 8 {
        return None;
    }
    Some((
        h.source_port,
        h.destination_port,
        h.length,
        h.checksum,
        rest.len(),
    ))
}

#[inline(never)]
fn write_pz(s: u16, t: u16, l: u16, c: u16) -> [u8; 8] {
    Header::new(s, t, l, c).pz_write()
}

#[inline(never)]
fn write_etherparse(s: u16, t: u16, l: u16, c: u16) -> [u8; 8] {
    etherparse::UdpHeader {
        source_port: s,
        destination_port: t,
        length: l,
        checksum: c,
    }
    .to_bytes()
}

#[divan::bench]
fn udp_parse_pz(b: Bencher<'_, '_>) {
    let d = datagram();
    b.bench_local(|| parse_pz(black_box(&d)));
}

#[divan::bench]
fn udp_parse_etherparse_slice(b: Bencher<'_, '_>) {
    let d = datagram();
    b.bench_local(|| parse_etherparse_slice(black_box(&d)));
}

#[divan::bench]
fn udp_parse_etherparse(b: Bencher<'_, '_>) {
    let d = datagram();
    b.bench_local(|| parse_etherparse(black_box(&d)));
}

#[divan::bench]
fn udp_write_pz(b: Bencher<'_, '_>) {
    b.bench_local(|| {
        write_pz(
            black_box(53),
            black_box(4000),
            black_box(1480),
            black_box(0xbeef),
        )
    });
}

#[divan::bench]
fn udp_write_etherparse(b: Bencher<'_, '_>) {
    b.bench_local(|| {
        write_etherparse(
            black_box(53),
            black_box(4000),
            black_box(1480),
            black_box(0xbeef),
        )
    });
}

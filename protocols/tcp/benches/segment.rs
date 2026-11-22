//! A whole segment's decode and write against smoltcp 0.14 on the same
//! octets: the two segments a 64-octet transfer puts on the wire (data with
//! a Timestamps option and 64 octets of text, and its ACK with the same
//! option and no text), each decoded with its checksum checked over the
//! IPv4 pseudo-header, and each header written in front of its text with
//! the checksum over both. Each row's result is checked against the other
//! side before timing.
use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};
use smoltcp::phy::ChecksumCapabilities;
use smoltcp::wire::{IpAddress, Ipv4Address, TcpPacket, TcpRepr, TcpSeqNumber};

fn main() {
    for len in [0, 64] {
        let s = Case::new(len);
        assert_eq!(decode_ours(&s.network, &s.octets), Some(s.expected()));
        assert_eq!(decode_smoltcp(s.ends, &s.octets), Some(s.expected()));
        let mut ours = s.octets.clone();
        ours[..32].fill(0);
        assert!(write_ours(&s.network, &s.outgoing, &mut ours));
        assert_eq!(ours, s.octets);
        let mut theirs = s.octets.clone();
        theirs[..32].fill(0);
        write_smoltcp(s.ends, &s.outgoing, &s.octets[32..], &mut theirs);
        assert_eq!(theirs, s.octets);
    }
    fictionet_bench_support::main();
}

const SOURCE: [u8; 4] = [10, 0, 0, 1];
const DESTINATION: [u8; 4] = [10, 0, 0, 2];

/// Decodes in one call of `Bench`, so that the call around them weighs
/// little.
const LOOP: usize = 64;

/// One segment: its octets, and what wrote them.
struct Case {
    network: Network,
    ends: (IpAddress, IpAddress),
    outgoing: Outgoing,
    octets: Vec<u8>,
}

/// What a decode reads of a segment: ports, numbers, flags, window, the
/// Timestamps option, and where the text starts.
type Read = (u16, u16, u32, u32, u8, u16, u32, u32, usize);

impl Case {
    fn new(len: usize) -> Self {
        let network = Network::V4 {
            source: u32::from_be_bytes(SOURCE),
            destination: u32::from_be_bytes(DESTINATION),
        };
        let mut options = Summary::absent();
        options.timestamps = Some(Timestamps {
            value: 0x0102_0304,
            echo: 0x0506_0708,
        });
        let outgoing = Outgoing {
            source_port: 49152,
            destination_port: 80,
            sequence: 0x1122_3344,
            acknowledgment: 0x5566_7788,
            flags: if len == 0 { 0x10 } else { 0x18 },
            window: 511,
            urgent: 0,
            options,
        };
        let mut octets = vec![0u8; 32 + len];
        for (i, b) in octets[32..].iter_mut().enumerate() {
            *b = i as u8;
        }
        assert!(segment::write(&network, &outgoing, &[], 32, &mut octets));
        let ends = (
            IpAddress::Ipv4(Ipv4Address::from(SOURCE)),
            IpAddress::Ipv4(Ipv4Address::from(DESTINATION)),
        );
        Self {
            network,
            ends,
            outgoing,
            octets,
        }
    }

    const fn expected(&self) -> Read {
        let o = &self.outgoing;
        (
            o.source_port,
            o.destination_port,
            o.sequence,
            o.acknowledgment,
            o.flags,
            o.window,
            0x0102_0304,
            0x0506_0708,
            32,
        )
    }
}

#[inline(never)]
fn decode_ours(network: &Network, octets: &[u8]) -> Option<Read> {
    let Ok(d) = segment::decode(network, octets) else {
        return None;
    };
    let Some(t) = d.options.timestamps else {
        return None;
    };
    let f = d.fields;
    Some((
        f.source_port,
        f.destination_port,
        f.sequence,
        f.acknowledgment,
        f.flags,
        f.window,
        t.value,
        t.echo,
        4 * f.data_offset as usize,
    ))
}

#[inline(never)]
fn decode_smoltcp(ends: (IpAddress, IpAddress), octets: &[u8]) -> Option<Read> {
    let Ok(packet) = TcpPacket::new_checked(octets) else {
        return None;
    };
    let Ok(r) = TcpRepr::parse(&packet, &ends.0, &ends.1, &ChecksumCapabilities::default()) else {
        return None;
    };
    let Some(t) = r.timestamp else {
        return None;
    };
    let flags = if r.payload.is_empty() { 0x10 } else { 0x18 };
    Some((
        r.src_port,
        r.dst_port,
        r.seq_number.0 as u32,
        r.ack_number.map_or(0, |a| a.0 as u32),
        flags,
        r.window_len,
        t.tsval,
        t.tsecr,
        octets.len() - r.payload.len(),
    ))
}

#[inline(never)]
fn write_ours(network: &Network, outgoing: &Outgoing, octets: &mut [u8]) -> bool {
    segment::write(network, outgoing, &[], 32, octets)
}

#[inline(never)]
fn write_smoltcp(ends: (IpAddress, IpAddress), o: &Outgoing, payload: &[u8], octets: &mut [u8]) {
    let t = o.options.timestamps.unwrap();
    let repr = TcpRepr {
        src_port: o.source_port,
        dst_port: o.destination_port,
        control: if payload.is_empty() {
            smoltcp::wire::TcpControl::None
        } else {
            smoltcp::wire::TcpControl::Psh
        },
        seq_number: TcpSeqNumber(o.sequence as i32),
        ack_number: Some(TcpSeqNumber(o.acknowledgment as i32)),
        window_len: o.window,
        window_scale: None,
        max_seg_size: None,
        sack_permitted: false,
        sack_ranges: [None; 3],
        timestamp: Some(smoltcp::wire::TcpTimestampRepr::new(t.value, t.echo)),
        payload,
    };
    let mut packet = TcpPacket::new_unchecked(octets);
    repr.emit(
        &mut packet,
        &ends.0,
        &ends.1,
        &ChecksumCapabilities::default(),
    );
}

#[inline(never)]
fn decodes_ours(network: &Network, octets: &[u8]) -> usize {
    let mut n = 0;
    for _ in 0..LOOP {
        n += decode_ours(divan::black_box(network), divan::black_box(octets)).map_or(0, |r| r.8);
    }
    n
}

#[inline(never)]
fn decodes_smoltcp(ends: (IpAddress, IpAddress), octets: &[u8]) -> usize {
    let mut n = 0;
    for _ in 0..LOOP {
        n += decode_smoltcp(divan::black_box(ends), divan::black_box(octets)).map_or(0, |r| r.8);
    }
    n
}

#[inline(never)]
fn writes_ours(network: &Network, outgoing: &Outgoing, octets: &mut [u8]) -> usize {
    let mut n = 0;
    for _ in 0..LOOP {
        n += usize::from(write_ours(
            divan::black_box(network),
            divan::black_box(outgoing),
            divan::black_box(&mut *octets),
        ));
    }
    n
}

#[inline(never)]
fn writes_smoltcp(
    ends: (IpAddress, IpAddress),
    outgoing: &Outgoing,
    payload: &[u8],
    octets: &mut [u8],
) -> usize {
    for _ in 0..LOOP {
        write_smoltcp(
            divan::black_box(ends),
            divan::black_box(outgoing),
            divan::black_box(payload),
            divan::black_box(&mut *octets),
        );
    }
    LOOP
}

#[divan::bench(args = [0, 64])]
fn decode_fictionet(bencher: Bencher<'_, '_>, len: usize) {
    let s = Case::new(len);
    Bench::new(bencher)
        .case(len)
        .items(LOOP)
        .steady_state()
        .run(|| assert_eq!(decodes_ours(&s.network, &s.octets), 32 * LOOP));
}

#[divan::bench(args = [0, 64])]
fn decode_smoltcp_reference(bencher: Bencher<'_, '_>, len: usize) {
    let s = Case::new(len);
    Bench::new(bencher)
        .case(len)
        .items(LOOP)
        .steady_state()
        .run(|| assert_eq!(decodes_smoltcp(s.ends, &s.octets), 32 * LOOP));
}

#[divan::bench(args = [0, 64])]
fn write_fictionet(bencher: Bencher<'_, '_>, len: usize) {
    let s = Case::new(len);
    let mut octets = s.octets.clone();
    Bench::new(bencher)
        .case(len)
        .items(LOOP)
        .steady_state()
        .run(|| assert_eq!(writes_ours(&s.network, &s.outgoing, &mut octets), LOOP));
}

#[divan::bench(args = [0, 64])]
fn write_smoltcp_reference(bencher: Bencher<'_, '_>, len: usize) {
    let s = Case::new(len);
    let payload = s.octets[32..].to_vec();
    let mut octets = s.octets.clone();
    Bench::new(bencher)
        .case(len)
        .items(LOOP)
        .steady_state()
        .run(|| {
            assert_eq!(
                writes_smoltcp(s.ends, &s.outgoing, &payload, &mut octets),
                LOOP
            );
        });
}

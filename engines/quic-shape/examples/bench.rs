//! Instruction-count workloads for the packet paths.
//!
//! `bench <workload> <iterations>` runs one workload. Measure it twice with
//! `perf stat -e instructions:u`, at R and 2R iterations, and divide the
//! difference by R: start-up and setup cancel out.
//!
//! Workloads (`<aead>` is `null`, which does nothing and isolates the
//! connection's own work, or `mask`, the `testing::Mask` stand-in, which is
//! not a cipher):
//! - `send-<aead>-<n>`: one 1-RTT packet carrying `n` octets of STREAM data
//!   through `Connection::send_stream`. Every 64 packets one ACK frame
//!   acknowledging them is processed, so the ring never fills; that ACK's
//!   cost is included, spread over its 64 packets.
//! - `roundtrip-<aead>-<n>`: the same, and the peer receives each packet with
//!   `Connection::receive`. Receive costs the difference from `send`.
//! - `record-32`: 32 `PacketSpace::record_sent` calls; the bench then empties
//!   the ring by assigning its fields (the baseline the ACK workloads add to).
//! - `ack-1-32`: 32 tracked packets acknowledged by one ACK frame of one
//!   range.
//! - `ack-16-32`: 32 tracked packets; one ACK frame of sixteen ranges
//!   acknowledges the odd ones, the packet threshold declares 15 even ones
//!   lost, and a second ACK frame of one range acknowledges the last.
//! - `ack-loss-32`: 32 tracked packets; one ACK frame acknowledges the
//!   last four and the other 28 are declared lost by the packet threshold.
//!   A subsequent ACK settles all 28 retained losses.
//! - `recovery-owned` and `recovery-driver`: send four 1,200-byte packets and
//!   process their protected ACK. The owned mode keeps and settles four
//!   backing ranges. The driver measures the packet work alone.
//! - `repair-owned`: send two 1,200-byte packets, lose the earlier packet,
//!   repair it from the owned buffer, and acknowledge the repair.

use fictionet_core::{Piece, Time};
use fictionet_engine_quic_shape::stream::{control::SendLimits, send::SendBuffer};
use fictionet_engine_quic_shape::testing::Mask;
use fictionet_engine_quic_shape::*;
use std::hint::black_box;

/// Does nothing: isolates the connection from the cipher.
struct Null;

impl Aead for Null {
    fn seal(&self, _: &[u8; NONCE], _: &mut [u8], _: usize, _: usize) -> bool {
        true
    }
    fn open(&self, _: &[u8; NONCE], _: &mut [u8], _: usize, _: usize) -> bool {
        true
    }
    fn mask(&self, _: &[u8; SAMPLE]) -> [u8; MASK] {
        [0; MASK]
    }
}

fn config(role: Role, local: u8, peer: u8) -> Config {
    Config {
        role,
        local_cid: [local; CID],
        local_cid_len: 8,
        peer_cid: [peer; CID],
        peer_cid_len: 8,
        local_max_ack_delay: 25,
        peer_max_ack_delay: 25,
        ack_delay_exponent: 3,
        idle_timeout: 30_000,
        active_cid_limit: 4,
        peer_bidi_limit: 4,
        peer_uni_limit: 4,
        local_bidi_limit: 4,
        local_uni_limit: 4,
        max_data_local: 1 << 61,
        max_data_peer: 1 << 61,
        max_stream_data_local: 1 << 61,
        max_stream_data_peer: 1 << 61,
        send_limits: SendLimits {
            slots: 16,
            bytes: 65536,
            segment: 16384,
            backing: 65536,
        },
        key_limit: u64::MAX,
        integrity_limit: u64::MAX,
    }
}

fn ack_frame(buf: &mut [u8], largest: u64, first: u64, ranges: &[(u64, u64)]) -> usize {
    buf[0] = 0x02;
    let mut at = write_varint(buf, 1, largest);
    at = write_varint(buf, at, 0);
    at = write_varint(buf, at, ranges.len() as u64);
    at = write_varint(buf, at, first);
    for &(gap, len) in ranges {
        at = write_varint(buf, at, gap);
        at = write_varint(buf, at, len);
    }
    at
}

/// Acknowledges every tracked packet of `space` with one range.
fn ack_all(space: &mut PacketSpace, streams: &mut Streams, frame: &mut [u8]) {
    if space.len == 0 {
        return;
    }
    let largest = space.next - 1;
    let end = ack_frame(frame, largest, largest - space.base, &[]);
    let mut summary = Summary::new();
    match space.read_ack(streams, &frame[..end], 1, false, 1, 1000, &mut summary) {
        Ok(_) => {}
        Err(_) => panic!("ack"),
    }
    black_box(summary.visited);
}

fn packets<A: Aead>(
    mut client: Connection<A>,
    mut server: Connection<A>,
    n: usize,
    receive: bool,
    r: u64,
) {
    let row = client.streams.open_local(0).unwrap();
    let data = vec![7u8; n];
    let mut packet = vec![0u8; 1452];
    let mut frame = [0u8; 64];
    for i in 0..r {
        let total = match client.send_stream(black_box(&mut packet), row, &data, false, Time(1)) {
            Ok(t) => t,
            Err(_) => panic!("send"),
        };
        if receive {
            match server.receive(black_box(&mut packet[..total]), Time(2)) {
                Ok(received) => {
                    black_box(received.number);
                }
                Err(_) => panic!("receive"),
            }
        }
        if i % 64 == 63 {
            ack_all(&mut client.application, &mut client.streams, &mut frame);
        }
    }
}

fn pair<A>(make: fn(u8) -> A) -> (Connection<A>, Connection<A>)
where
    A: Aead,
{
    let client = Connection::new(
        &config(Role::Client, 1, 2),
        make(5),
        [9; NONCE],
        make(3),
        [7; NONCE],
    )
    .unwrap();
    let server = Connection::new(
        &config(Role::Server, 2, 1),
        make(3),
        [7; NONCE],
        make(5),
        [9; NONCE],
    )
    .unwrap();
    (client, server)
}

fn null(_: u8) -> Null {
    Null
}

fn mask(k: u8) -> Mask {
    Mask { key: [k; 16] }
}

fn streams() -> Streams {
    let (client, _) = pair(null);
    client.streams
}

fn track(space: &mut PacketSpace, count: u64) {
    for k in 0..count {
        black_box(space.record_sent(1, 1200, 0, 1200 * k));
    }
}

fn acks(shape: &str, r: u64) {
    let mut space = PacketSpace::new();
    let mut streams = streams();
    streams.open_local(0).unwrap();
    let mut frame = [0u8; 256];
    let odd: Vec<(u64, u64)> = (0..15).map(|_| (0, 0)).collect();
    for _ in 0..r {
        let base = space.next;
        track(&mut space, 32);
        let top = base + 31;
        let mut summary = Summary::new();
        match shape {
            "record-32" => {
                space.head = (space.head + space.len) % SENT_SLOTS;
                space.base = space.next;
                space.len = 0;
                space.in_flight = 0;
            }
            "ack-1-32" => {
                let end = ack_frame(&mut frame, top, 31, &[]);
                if space
                    .read_ack(&mut streams, &frame[..end], 1, false, 1, 1000, &mut summary)
                    .is_err()
                {
                    panic!("ack");
                }
            }
            "ack-16-32" => {
                // 31, 29, ..., 1: sixteen ranges of one packet.
                let end = ack_frame(&mut frame, top, 0, &odd);
                if space
                    .read_ack(&mut streams, &frame[..end], 1, false, 1, 1000, &mut summary)
                    .is_err()
                {
                    panic!("ack");
                }
                // 30, the one even packet too close to 31 to be lost.
                let end = ack_frame(&mut frame, top, 31, &[]);
                if space
                    .read_ack(&mut streams, &frame[..end], 1, false, 1, 1000, &mut summary)
                    .is_err()
                {
                    panic!("ack");
                }
            }
            "ack-loss-32" => {
                let end = ack_frame(&mut frame, top, 3, &[]);
                if space
                    .read_ack(&mut streams, &frame[..end], 1, false, 1, 1000, &mut summary)
                    .is_err()
                {
                    panic!("ack");
                }
                assert_eq!(summary.lost, 28);
                assert_eq!(space.len, 32);
                let end = ack_frame(&mut frame, top - 4, 27, &[]);
                if space
                    .read_ack(&mut streams, &frame[..end], 1, false, 1, 1000, &mut summary)
                    .is_err()
                {
                    panic!("late ack");
                }
            }
            _ => panic!("workload"),
        }
        if space.len != 0 {
            panic!("ring not emptied");
        }
        black_box(summary.visited);
    }
}

struct AckOwners<'a>(SendBuffer<&'a [u8]>);

impl StreamRecoverySink for AckOwners<'_> {
    fn stream_recovery(&mut self, event: StreamRecovery) {
        if event.verdict == StreamVerdict::Acknowledged {
            self.0.acknowledge(event.offset_bytes, event.length_bytes);
        }
    }
}

struct RepairOwners<'a> {
    owned: AckOwners<'a>,
    lost: Option<StreamRecovery>,
}

impl StreamRecoverySink for RepairOwners<'_> {
    fn stream_recovery(&mut self, event: StreamRecovery) {
        match event.verdict {
            StreamVerdict::Acknowledged => self.owned.stream_recovery(event),
            StreamVerdict::Lost => self.lost = Some(event),
        }
    }
}

fn receive_ack(
    client: &mut Connection<Null>,
    owners: &mut RepairOwners<'_>,
    incoming: &mut [u8; 64],
    receipt: u32,
    now: Time,
) {
    const HEADER_BYTES: usize = 13;
    incoming[9..HEADER_BYTES].copy_from_slice(&receipt.to_be_bytes());
    let end = HEADER_BYTES
        + ack_frame(
            &mut incoming[HEADER_BYTES..],
            client.application.next - 1,
            0,
            &[],
        )
        + TAG;
    let Ok(received) = client.receive_with_recovery(black_box(&mut incoming[..end]), now, owners)
    else {
        panic!("receive refused");
    };
    assert_eq!(received.summary.acked, 1);
}

fn repair_packets(iterations: u64) {
    const PAYLOAD_BYTES: usize = 1200;
    let (mut client, _) = pair(null);
    let row = client.streams.open_local(0).unwrap();
    let data = [7_u8; PAYLOAD_BYTES];
    let mut owners = RepairOwners {
        owned: AckOwners(
            SendBuffer::new(SendLimits {
                slots: 2,
                bytes: PAYLOAD_BYTES * 2,
                segment: PAYLOAD_BYTES,
                backing: PAYLOAD_BYTES,
            })
            .unwrap(),
        ),
        lost: None,
    };
    let mut outgoing = [0_u8; 1452];
    let mut incoming = [0_u8; 64];
    incoming[0] = 0x43;
    incoming[1..9].fill(1);
    for batch in 0..iterations {
        let now = batch * 1001;
        for _ in 0..2 {
            owners.owned.0.write(Piece::new(data.as_slice())).unwrap();
            let Ok(written) = client.send_stream(&mut outgoing, row, &data, false, Time(now))
            else {
                panic!("send refused");
            };
            black_box(&outgoing[..written]);
        }
        let receipt = (batch * 2) as u32;
        receive_ack(
            &mut client,
            &mut owners,
            &mut incoming,
            receipt,
            Time(now + 1000),
        );
        let loss = owners.lost.take().unwrap();
        let Ok(sent) = client.send_stream_repair(
            &mut outgoing,
            &owners.owned.0,
            &loss,
            loss.offset_bytes,
            Time(now + 1000),
        ) else {
            panic!("repair refused");
        };
        assert_eq!(
            sent.next_offset_bytes,
            loss.offset_bytes + PAYLOAD_BYTES as u64
        );
        black_box(&outgoing[..sent.packet_bytes]);
        receive_ack(
            &mut client,
            &mut owners,
            &mut incoming,
            receipt + 1,
            Time(now + 1000),
        );
    }
    eprintln!(
        "connection_bytes={} send_buffer_bytes={} repair_receipt_bytes={}",
        size_of::<Connection<Null>>(),
        size_of::<SendBuffer<&[u8]>>(),
        size_of::<RepairSent>()
    );
}

fn recovery(owned: bool, iterations: u64) {
    const PAYLOAD_BYTES: usize = 1200;
    const PACKETS: usize = 4;
    let (mut client, _) = pair(null);
    let row = client.streams.open_local(0).unwrap();
    let data = [7_u8; PAYLOAD_BYTES];
    let mut owners = AckOwners(
        SendBuffer::new(SendLimits {
            slots: PACKETS,
            bytes: PAYLOAD_BYTES * PACKETS,
            segment: PAYLOAD_BYTES,
            backing: PAYLOAD_BYTES,
        })
        .unwrap(),
    );
    let mut outgoing = [0_u8; 1452];
    let mut incoming = [0_u8; 64];
    const HEADER_BYTES: usize = 13;
    incoming[0] = 0x43;
    incoming[1..9].fill(1);
    for receipt in 0..iterations {
        for _ in 0..PACKETS {
            if owned {
                owners.0.write(Piece::new(data.as_slice())).unwrap();
            }
            let Ok(written) = client.send_stream(&mut outgoing, row, &data, false, Time(1)) else {
                panic!("send refused");
            };
            black_box(&outgoing[..written]);
        }
        incoming[9..HEADER_BYTES].copy_from_slice(&(receipt as u32).to_be_bytes());
        let top = client.application.next - 1;
        let end = HEADER_BYTES + ack_frame(&mut incoming[HEADER_BYTES..], top, 3, &[]) + TAG;
        let wire = black_box(&mut incoming[..end]);
        let result = if owned {
            client.receive_with_recovery(wire, Time(2), &mut owners)
        } else {
            client.receive(wire, Time(2))
        };
        let Ok(received) = result else {
            panic!("receive refused");
        };
        assert_eq!(received.summary.acked, PACKETS as u64);
        black_box(received.summary);
    }
    eprintln!(
        "connection_bytes={} packet_space_bytes={} send_buffer_bytes={} verdict_bytes={}",
        size_of::<Connection<Null>>(),
        size_of::<PacketSpace>(),
        size_of::<SendBuffer<&[u8]>>(),
        size_of::<StreamRecovery>()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let workload = args[1].as_str();
    let r: u64 = args[2].parse().unwrap();
    let parts: Vec<&str> = workload.split('-').collect();
    match parts[0] {
        "send" | "roundtrip" => {
            let n: usize = parts[2].parse().unwrap();
            let receive = parts[0] == "roundtrip";
            match parts[1] {
                "null" => {
                    let (c, s) = pair(null);
                    packets(c, s, n, receive, r)
                }
                "mask" => {
                    let (c, s) = pair(mask);
                    packets(c, s, n, receive, r)
                }
                _ => panic!("aead"),
            }
        }
        "recovery" => recovery(workload == "recovery-owned", r),
        "repair" => repair_packets(r),
        _ => acks(workload, r),
    }
}

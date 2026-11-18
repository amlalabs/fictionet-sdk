//! What the DHCP client costs per operation: `client <workload> <iterations>`.
//! It prints wall time; the instruction count comes from running it under
//! `perf stat -e instructions:u` at two iteration counts and taking the
//! difference, which leaves out start-up and the messages built once.
//!
//! Workloads, each iteration one unit:
//! - `renew`: one renewal exchange of a bound client: the tick to T1 that
//!   queues the DHCPREQUEST, its drain, the DHCPACK received, and the drain
//!   of the notice it gives (four calls, one received message).
//! - `exchange`: a whole lease from boot: DHCPDISCOVER, DHCPOFFER,
//!   DHCPREQUEST, DHCPACK, the address check and its clear result, then
//!   DHCPRELEASE, with every output drained (two received messages).
//! - `discard`: one reply for another transaction, read and dropped.
//!
//! The counts include this driver: the loop and a reference count taken per
//! received message. Every message is built before the loop.

use std::rc::Rc;
use std::time::Instant;

use fictionet_engine_dhcp::{
    Answer, Client, ClientConfig, Command, Duration, Entropy, Output, Parameter, Phase,
    ProbeResult, Received, Value, XidPolicy,
};
use fictionet_proto_dhcp::dhcp;

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// Fixed draws, so every transaction has the same identifier and every
/// message can be built once.
struct Fixed;

const XID: u32 = 0x1234_5678;

impl Entropy for Fixed {
    fn word(&self, _index: u64) -> u32 {
        XID
    }
    fn bounded(&self, _index: u64, upper: u64) -> u64 {
        upper / 2
    }
}

const HW: [u8; 6] = [2, 0, 0, 0, 0, 1];
const SERVER: u32 = 0xc000_0201;
const ADDRESS: u32 = 0xc000_020a;

fn config() -> ClientConfig {
    ClientConfig {
        htype: 1,
        hw_addr: HW.to_vec(),
        client_id: None,
        prl: Some(vec![1, 3, 6, 15, 51]),
        vendor_class: None,
        requested_ip: None,
        requested_lease: None,
        known_server: None,
        maximum_size: 1500,
        can_receive_unconfigured_unicast: false,
        fallback: vec![
            Parameter {
                code: 23,
                value: Value::U8(64),
            },
            Parameter {
                code: 26,
                value: Value::U16(1500),
            },
            Parameter {
                code: 37,
                value: Value::U8(64),
            },
        ],
        recognized_vendors: Vec::new(),
        acceptable_servers: None,
        required_offer_parameters: vec![1, 3],
        minimum_offer_lease: Duration::Seconds(60),
        collect_milliseconds: 0,
        request_attempts: 4,
        reboot_fallback: true,
        transaction_identifiers: XidPolicy::Random,
        retransmission_identifiers: XidPolicy::Reuse,
    }
}

/// A server message of type `kind` with a typical option set: server
/// identifier, lease time, mask, router, name servers and domain name.
fn server_message(kind: u8, xid: u32) -> Received<Buf> {
    let mut bytes = vec![0u8; dhcp::MIN_MESSAGE];
    bytes[0] = 2;
    bytes[1] = 1;
    bytes[2] = 6;
    bytes[4..8].copy_from_slice(&xid.to_be_bytes());
    bytes[16..20].copy_from_slice(&ADDRESS.to_be_bytes());
    bytes[28..34].copy_from_slice(&HW);
    bytes[dhcp::OPTIONS_AT..dhcp::MIN_MESSAGE].copy_from_slice(&[99, 130, 83, 99]);
    bytes.extend_from_slice(&[53, 1, kind]);
    bytes.extend_from_slice(&[54, 4]);
    bytes.extend_from_slice(&SERVER.to_be_bytes());
    bytes.extend_from_slice(&[51, 4, 0, 0, 0x0e, 0x10]);
    bytes.extend_from_slice(&[1, 4, 255, 255, 255, 0]);
    bytes.extend_from_slice(&[3, 4, 192, 0, 2, 1]);
    bytes.extend_from_slice(&[6, 8, 192, 0, 2, 53, 192, 0, 2, 54]);
    bytes.extend_from_slice(&[15, 11]);
    bytes.extend_from_slice(b"example.org");
    bytes.push(255);
    let reading = dhcp::decode(&bytes).expect("the bench message decodes");
    Received {
        payload: Buf(Rc::from(bytes)),
        reading,
    }
}

type C = Client<Buf, 8, 32>;

fn drain(c: &mut C, e: &Fixed) -> usize {
    let mut n = 0;
    while let Some(output) = c.drain(e) {
        std::hint::black_box(&output);
        n += 1;
    }
    n
}

/// Boot, then take one lease: the client ends bound.
fn exchange(c: &mut C, e: &Fixed, offer: &Received<Buf>, ack: &Received<Buf>) {
    assert_eq!(c.command(e, Command::Boot(None)), Answer::Consumed);
    assert!(c.tick(e, 10_000));
    drain(c, e);
    assert!(c.receive(e, offer.clone()).is_none());
    drain(c, e);
    assert!(c.receive(e, ack.clone()).is_none());
    drain(c, e);
    assert_eq!(c.probe(e, ADDRESS, ProbeResult::Clear), Answer::Consumed);
    drain(c, e);
}

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| "renew".to_owned());
    let iterations: u64 = args.next().and_then(|n| n.parse().ok()).unwrap_or(100_000);
    let e = Fixed;
    let offer = server_message(2, XID);
    let ack = server_message(5, XID);
    let other = server_message(5, XID ^ 1);
    let mut c = C::new(config()).expect("the bench configuration is sound");
    let start = Instant::now();
    match workload.as_str() {
        "renew" => {
            exchange(&mut c, &e, &offer, &ack);
            for _ in 0..iterations {
                // T1 is the client's next deadline.
                let t1 = c.wake().expect("a bound client has T1");
                assert!(c.tick(&e, t1 - c.now()));
                assert_eq!(c.phase(), Phase::Renewing);
                drain(&mut c, &e);
                assert!(c.receive(&e, ack.clone()).is_none());
                assert_eq!(c.phase(), Phase::Bound);
                drain(&mut c, &e);
            }
        }
        "exchange" => {
            for _ in 0..iterations {
                exchange(&mut c, &e, &offer, &ack);
                assert_eq!(c.command(&e, Command::Release), Answer::Consumed);
                drain(&mut c, &e);
            }
        }
        "discard" => {
            exchange(&mut c, &e, &offer, &ack);
            for _ in 0..iterations {
                assert!(c.receive(&e, other.clone()).is_none());
            }
        }
        _ => panic!("unknown workload {workload}"),
    }
    let output: Option<Output<Buf>> = c.drain(&e);
    std::hint::black_box(output);
    let elapsed = start.elapsed();
    println!(
        "{workload}: {iterations} iterations, {:.1} ns each",
        elapsed.as_nanos() as f64 / iterations as f64
    );
}

//! What the DHCP client costs per operation, on divan and bench-support:
//! `cargo bench -p fictionet-engine-dhcp --bench client`. One call is one
//! operation:
//! - `renew`: one renewal of a bound client: the step to T1 that queues the
//!   DHCPREQUEST, its drain, the DHCPACK received, and the drain of the
//!   notice it gives (four calls, one received message).
//! - `renew_large`: the same with a 1,400-octet DHCPACK of 31 options and a
//!   client with 30 explicit defaults and the eight Host Requirements
//!   defaults, so `configure` reads an option per fallback row.
//! - `exchange`: a whole lease from boot: DHCPDISCOVER, DHCPOFFER,
//!   DHCPREQUEST, DHCPACK, the address check and its clear result, then
//!   DHCPRELEASE, with every output drained (two received messages).
//! - `discard`: one reply for another transaction, read and dropped.
//!
//! The counts include the driver's reference count taken per received
//! message. Every message is built before timing. The sizes of the client
//! and of each item it stores are printed first.

use std::net::Ipv4Addr;
use std::rc::Rc;
use std::time::Duration;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_dhcp::{
    Answer, Builder, Client, Command, Configuration, Entropy, Hardware, Lease, LeaseTime, Limits,
    Offer, Output, Owned, Parameter, Phase, ProbeResult, Received, Value,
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
const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const ADDRESS: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 10);

const DEFAULTS: [Parameter<'static>; 3] = [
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
];

const fn config() -> Builder<'static> {
    let limits = Limits {
        offers: 8,
        outputs: 32,
    };
    Client::builder(Hardware::Ethernet(HW), limits)
        .request_list(&[1, 3, 6, 15, 51])
        .message_bytes(1500)
        .defaults(&DEFAULTS)
        .require_options(&[1, 3])
        .lease_least(LeaseTime::Ends(Duration::from_secs(60)))
}

/// A server message of type `kind` with a typical option set: server
/// identifier, lease time, mask, router, name servers and domain name.
fn server_message(kind: u8, xid: u32) -> Received<Buf> {
    let mut bytes = vec![0u8; dhcp::MIN_MESSAGE];
    bytes[0] = 2;
    bytes[1] = 1;
    bytes[2] = 6;
    bytes[4..8].copy_from_slice(&xid.to_be_bytes());
    bytes[16..20].copy_from_slice(&ADDRESS.octets());
    bytes[28..34].copy_from_slice(&HW);
    bytes[dhcp::OPTIONS_AT..dhcp::MIN_MESSAGE].copy_from_slice(&[99, 130, 83, 99]);
    bytes.extend_from_slice(&[53, 1, kind]);
    bytes.extend_from_slice(&[54, 4]);
    bytes.extend_from_slice(&SERVER.octets());
    bytes.extend_from_slice(&[51, 4, 0, 0, 0x0e, 0x10]);
    bytes.extend_from_slice(&[1, 4, 255, 255, 255, 0]);
    bytes.extend_from_slice(&[3, 4, 192, 0, 2, 1]);
    bytes.extend_from_slice(&[6, 8, 192, 0, 2, 53, 192, 0, 2, 54]);
    bytes.extend_from_slice(&[15, 11]);
    bytes.extend_from_slice(b"example.org");
    bytes.push(255);
    Received::new(Buf(Rc::from(bytes))).expect("the bench message is deliverable")
}

type C = Client<Buf, Owned>;

fn drain(c: &mut C, e: &Fixed) -> usize {
    let mut n = 0;
    while let Some(output) = c.give(e) {
        std::hint::black_box(&output);
        n += 1;
    }
    n
}

/// Boot, then take one lease: the client ends bound.
fn exchange(c: &mut C, e: &Fixed, offer: &Received<Buf>, ack: &Received<Buf>) {
    assert_eq!(
        c.take_above(
            e,
            fictionet_engine_dhcp::Application::Command(Command::Boot(None))
        ),
        Answer::Consumed
    );
    assert!(c.step(
        fictionet_core::Time::from_millis(c.now().as_millis() + 10_000),
        e
    ));
    drain(c, e);
    assert!(c.take_below(c.now(), e, offer.clone()).is_ok());
    drain(c, e);
    assert!(c.take_below(c.now(), e, ack.clone()).is_ok());
    drain(c, e);
    assert_eq!(
        c.take_above(
            e,
            fictionet_engine_dhcp::Application::Probe(ADDRESS, ProbeResult::Clear)
        ),
        Answer::Consumed
    );
    drain(c, e);
}

/// The bench configuration with `rows` explicit defaults: the three of
/// `config`, then flags with codes from 64 on. The client adds the eight
/// Host Requirements defaults of `HostContext::STANDARD`.
fn config_with(rows: usize) -> Builder<'static> {
    let mut defaults = DEFAULTS.to_vec();
    let mut code = 64u8;
    while defaults.len() < rows {
        defaults.push(Parameter {
            code,
            value: Value::Flag(true),
        });
        code += 1;
    }
    config().defaults(defaults.leak())
}

/// A DHCPACK of `length` octets: the typical options of `server_message`,
/// then one option for each of the first 25 fallback codes from 64 on, then
/// opaque site-specific options (RFC 2132 section 2) up to the length.
fn large_ack(xid: u32, length: usize) -> Received<Buf> {
    let typical = server_message(5, xid);
    let mut bytes = typical.payload().0.to_vec();
    bytes.pop();
    for code in 64u8..89 {
        bytes.extend_from_slice(&[code, 1, 1]);
    }
    let mut code = 224u8;
    while bytes.len() + 3 < length {
        let room = length - bytes.len() - 3;
        let n = room.min(255);
        bytes.extend_from_slice(&[code, n as u8]);
        bytes.extend(std::iter::repeat_n(7u8, n));
        code += 1;
    }
    bytes.push(255);
    Received::new(Buf(Rc::from(bytes))).expect("the large ACK is deliverable")
}

/// One renewal of a bound client; gives back the outputs drained.
fn renew(c: &mut C, e: &Fixed, ack: &Received<Buf>) -> usize {
    // T1 is the client's next deadline.
    let t1 = c.wake().expect("a bound client has T1");
    assert!(c.step(t1, e));
    assert_eq!(c.phase(), Phase::Renewing);
    let mut n = drain(c, e);
    assert!(c.take_below(c.now(), e, ack.clone()).is_ok());
    assert_eq!(c.phase(), Phase::Bound);
    n += drain(c, e);
    n
}

fn main() {
    println!("size_of Client<Buf, Owned>: {}", size_of::<C>());
    println!("size_of Output<Buf>: {}", size_of::<Output<Buf>>());
    println!("size_of Offer<Buf>: {}", size_of::<Offer<Buf>>());
    println!("size_of Lease<Buf>: {}", size_of::<Lease<Buf>>());
    println!(
        "size_of Configuration<Buf>: {}",
        size_of::<Configuration<Buf>>()
    );
    println!("size_of Received<Buf>: {}", size_of::<Received<Buf>>());
    fictionet_bench_support::main();
}

#[divan::bench]
fn renew_typical(bencher: Bencher) {
    let e = Fixed;
    let offer = server_message(2, XID);
    let ack = server_message(5, XID);
    let mut c = config()
        .build(fictionet_core::Time::ZERO)
        .expect("the settings are good");
    exchange(&mut c, &e, &offer, &ack);
    let calls = Bench::new(bencher)
        .case("typical")
        .run(|| renew(&mut c, &e, &ack));
    assert!(calls > 0);
}

#[divan::bench]
fn renew_large(bencher: Bencher) {
    let e = Fixed;
    let offer = server_message(2, XID);
    let ack = large_ack(XID, 1400);
    assert_eq!(ack.payload().0.len(), 1400);
    let mut c = config_with(30)
        .build(fictionet_core::Time::ZERO)
        .expect("the settings are good");
    exchange(&mut c, &e, &offer, &ack);
    let calls = Bench::new(bencher)
        .case("1400 octets, 38 fallback rows")
        .bytes(1400)
        .run(|| renew(&mut c, &e, &ack));
    assert!(calls > 0);
}

#[divan::bench]
fn exchange_and_release(bencher: Bencher) {
    let e = Fixed;
    let offer = server_message(2, XID);
    let ack = server_message(5, XID);
    let mut c = config()
        .build(fictionet_core::Time::ZERO)
        .expect("the settings are good");
    Bench::new(bencher).case("typical").run(|| {
        exchange(&mut c, &e, &offer, &ack);
        assert_eq!(
            c.take_above(
                &e,
                fictionet_engine_dhcp::Application::Command(Command::Release)
            ),
            Answer::Consumed
        );
        drain(&mut c, &e)
    });
}

#[divan::bench]
fn discard(bencher: Bencher) {
    let e = Fixed;
    let offer = server_message(2, XID);
    let ack = server_message(5, XID);
    let other = server_message(5, XID ^ 1);
    let mut c = config()
        .build(fictionet_core::Time::ZERO)
        .expect("the settings are good");
    exchange(&mut c, &e, &offer, &ack);
    Bench::new(bencher)
        .case("other transaction")
        .run(|| c.take_below(c.now(), &e, other.clone()).is_ok());
}

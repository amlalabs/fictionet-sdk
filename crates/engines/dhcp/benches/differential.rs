//! Compare decoders and full receive transitions on the same OFFER and ACK.
//! The OFFER is captured; dhcproto has no captured ACK, so the ACK is built
//! from RFC 2131 Table 3 with the capture's lease parameters. Input creation,
//! client setup and teardown are outside timing. A receive transition
//! includes Received::new, step, and its queued outputs, without draining.
//! Decoder results are returned so their destruction is outside timing too.
//! Bench support instruction counts include result destruction and loop
//! overhead; unlike time, those counts include client and decoder teardown.

#[path = "../tests/suite/differential_client.rs"]
pub mod scenarios;
#[path = "../tests/support/settings.rs"]
mod settings;

use dhcproto::{Decodable, Decoder, v4};
use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_dhcp::{Action, Observation, Phase, Received};
use scenarios::fixtures::*;

fn main() {
    fictionet_bench_support::main();
}

#[divan::bench(args = [false, true])]
fn received_new(bencher: Bencher, is_ack: bool) {
    let bytes: Buf = payload(is_ack).into();
    assert!(Received::new(bytes.clone()).is_some());
    Bench::new(bencher)
        .case(if is_ack { "ACK" } else { "OFFER" })
        .bytes(bytes.len())
        .run_with(
            || bytes.clone(),
            |bytes| Received::new(divan::black_box(bytes)),
        );
}

#[divan::bench(args = [false, true])]
fn dhcproto_decode(bencher: Bencher, is_ack: bool) {
    let bytes = payload(is_ack);
    let expected = if is_ack {
        v4::MessageType::Ack
    } else {
        v4::MessageType::Offer
    };
    let decoded = v4::Message::decode(&mut Decoder::new(&bytes)).unwrap();
    assert_eq!(decoded.opts().msg_type(), Some(expected));
    Bench::new(bencher)
        .case(if is_ack { "ACK" } else { "OFFER" })
        .bytes(bytes.len())
        .run_with(
            || (),
            |()| v4::Message::decode(&mut Decoder::new(divan::black_box(&bytes))),
        );
}

fn payload(is_ack: bool) -> Vec<u8> {
    let mut c = config().client().unwrap();
    let request = if is_ack {
        requesting(&mut c)
    } else {
        start(&mut c)
    };
    if is_ack {
        ack(request.xid, ADDRESS)
    } else {
        captured_offer(request.xid, false)
    }
}

fn prepared(is_ack: bool) -> Box<C> {
    let mut c = config().client().unwrap();
    if is_ack {
        requesting(&mut c);
    } else {
        start(&mut c);
    }
    Box::new(c)
}

fn receive(mut c: Box<C>, bytes: Buf) -> (Box<C>, Observation<Buf>) {
    let message = Received::new(divan::black_box(bytes)).unwrap();
    let observation = c.step(&Fixed, Action::Receive(message));
    (c, observation)
}

#[divan::bench(args = [false, true])]
fn client_receive(bencher: Bencher, is_ack: bool) {
    let bytes: Buf = payload(is_ack).into();
    let (mut check, observation) = receive(prepared(is_ack), bytes.clone());
    assert!(matches!(observation, Observation::Consumed));
    assert_eq!(check.phase(), Phase::Requesting);
    let outputs = drain(&mut check);
    if is_ack {
        assert!(
            matches!(outputs.as_slice(), [fictionet_engine_dhcp::Output::CheckAddress(a)] if *a == ADDRESS)
        );
    } else {
        one_send(&outputs, fictionet_engine_dhcp::SendType::Request);
    }
    Bench::new(bencher)
        .case(if is_ack { "ACK" } else { "OFFER" })
        .bytes(bytes.len())
        .run_with(
            || (prepared(is_ack), bytes.clone()),
            |(c, bytes)| receive(c, bytes),
        );
}

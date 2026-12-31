//! Two SYNs of one address and port pair that a listener answers inside one
//! millisecond get two initial sequence numbers, so the peer's ACK of the
//! first answer does not open the connection of the second (RFC 9293 3.4.1).
//! The number is chosen when the SYN is taken (RFC 9293 3.10.7.2), also when
//! the answer goes out later. Through public calls alone.

#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, Host, ISS, RST, SYN, Segment, peer, read};
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;

const TCP: TcpBuffers = TcpBuffers::new();

const PORT: u16 = 8080;
const TEXT: &[u8] = b"the start of the stream";

/// The segments the host sends in a poll at `micros` that brings it `packet`.
fn after(host: &mut Host, micros: i64, packet: Vec<u8>) -> Vec<Segment> {
    host.wire.rx.push(packet);
    host.net.poll(Instant::from_micros(micros), &mut host.wire);
    let sent = host.wire.tx.drain(..);
    sent.filter_map(|p| read(&p)).map(|(_, s)| s).collect()
}

#[test]
fn the_ack_of_the_first_answer_does_not_open_the_second() {
    let mut host = Host::new();
    let mut listener = host.net.listen(PORT, 1, TCP, TcpOptions::new()).unwrap();
    let syn = |seq| peer(PORT, seq, 0, SYN, 1000, &[]);
    let first = after(&mut host, 1_000, syn(ISS)).remove(0);
    assert_eq!((first.flags, first.ack), (SYN | ACK, ISS + 1));
    // A SYN in the window sends the connection back to LISTEN (RFC 9293
    // 3.10.7.4), and the next one is answered anew.
    let forged = ISS + 10;
    assert!(after(&mut host, 1_060, syn(forged)).is_empty());
    let second = after(&mut host, 1_120, syn(forged)).remove(0);
    assert_eq!((second.flags, second.ack), (SYN | ACK, forged + 1));

    // The peer opened on the first answer.
    let ack = first.seq.wrapping_add(1);
    let sent = after(&mut host, 1_500, peer(PORT, ISS + 1, ack, ACK, 1000, TEXT));
    let mut read = [0; 64];
    let n = match host.net.accept(&mut listener).unwrap() {
        Some(stream) => host.net.tcp_mut(&stream).recv(&mut read).unwrap(),
        None => 0,
    };
    assert_eq!(&read[..n], b"", "the text of a connection the host gave up");
    assert_eq!((sent[0].flags, sent[0].seq), (RST, ack));
    assert_ne!(first.seq, second.seq);
}

#[test]
fn the_number_is_chosen_when_the_syn_is_taken() {
    let syn = peer(PORT, ISS, 0, SYN, 1000, &[]);
    let mut prompt = Host::new();
    let _listener = prompt.net.listen(PORT, 1, TCP, TcpOptions::new()).unwrap();
    let at_once = after(&mut prompt, 1_000, syn.clone()).remove(0);

    let mut late = Host::new();
    let _listener = late.net.listen(PORT, 1, TCP, TcpOptions::new()).unwrap();
    late.wire.rx.push(syn);
    let taken = Instant::from_micros(1_000);
    late.net.poll_ingress_single(taken, &mut late.wire);
    assert!(late.wire.tx.is_empty());
    late.net.poll(Instant::from_secs(1), &mut late.wire);
    let (_, answer) = read(&late.wire.tx[0]).unwrap();
    assert_eq!((answer.flags, answer.seq), (SYN | ACK, at_once.seq));
}

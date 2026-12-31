//! The ARP replies a full device holds when the addresses change: a reply
//! says that its sender address is at our hardware address (RFC 826), so one
//! for an address the host gave up is dropped, and the others go. And the
//! sender address of the ARP requests that go after the change.

use fictionet_core::Endpoint;
use fictionet_net::memory::{IpMemory, LinkMemory};
use fictionet_net::socket::udp::UdpOptions;
use fictionet_net::time::Instant;
use fictionet_stack::sockets::{TcpMemory, UdpMemory};

use super::{Host, PEER, UDP_SIZES, V4, both, cidr, mac, near, octets};

const A: u8 = 1;
const B: u8 = 3;

/// The peer's request for the host's address that ends in `last`.
fn request(last: u8) -> Vec<u8> {
    let mut f = vec![0xff; 6];
    f.extend(mac(PEER));
    f.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
    f.extend(mac(PEER));
    f.extend(octets(near(V4, PEER)));
    f.extend([0; 6]);
    f.extend(octets(near(V4, last)));
    f
}

/// The last octets of the addresses the host says it has, in the replies
/// that leave once the device takes frames again.
fn claimed<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    h: &mut Host<TM, UM, LM, IM>,
) -> Vec<u8> {
    h.wire.full.set(false);
    h.net.poll(Instant::from_millis(h.now + 1), &mut h.wire);
    let frames = h.wire.tx.borrow();
    let replies = frames
        .iter()
        .filter(|f| (f[12..14] == [8, 6]) & (f[21] == 2));
    replies.map(|f| f[31]).collect()
}

fn replies_across<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    after: &[u8],
    expected: &[u8],
) {
    h.addresses(&[cidr(V4, A), cidr(V4, B)]);
    h.run(5);
    h.wire.full.set(true);
    h.arrives(request(A));
    h.arrives(request(B));
    h.run(1);
    let list: Vec<_> = after.iter().map(|last| cidr(V4, *last)).collect();
    h.addresses(&list);
    assert_eq!(claimed(&mut h), expected, "addresses after: {after:?}");
}

#[test]
fn a_queued_arp_reply_goes_only_for_an_address_still_held() {
    both!(replies_across(&[A, B], &[A, B]));
    both!(replies_across(&[B, A], &[A, B]));
    both!(replies_across(&[B], &[B]));
    both!(replies_across(&[A], &[A]));
    both!(replies_across(&[4, B], &[B]));
    both!(replies_across(&[], &[]));
}

/// The sender address of a request is the source the host picks for the
/// neighbor, whatever order the addresses it kept are given in.
fn request_after<TM: TcpMemory, UM: UdpMemory, LM: LinkMemory, IM: IpMemory>(
    mut h: Host<TM, UM, LM, IM>,
    before: &[u8],
    after: &[u8],
) {
    let list = |lasts: &[u8]| -> Vec<_> { lasts.iter().map(|last| cidr(V4, *last)).collect() };
    h.addresses(&list(before));
    h.run(5);
    h.addresses(&list(after));
    let peer = near(V4, PEER);
    let source = h.net.source_address(peer).unwrap();
    let u = h.net.bind_udp(6000, UDP_SIZES, UdpOptions::new()).unwrap();
    h.net
        .udp_mut(&u)
        .send_to(&[1], Endpoint::new(peer, 5000))
        .unwrap();
    h.net.poll(Instant::from_millis(h.now + 1), &mut h.wire);
    let frames = h.wire.tx.borrow();
    let asked: Vec<_> = frames
        .iter()
        .filter(|f| (f[12..14] == [8, 6]) & (f[21] == 1))
        .map(|f| f[28..32].to_vec())
        .collect();
    assert_eq!(asked, [octets(source)], "{before:?} to {after:?}");
}

#[test]
fn an_arp_request_names_the_source_the_host_picks() {
    both!(request_after(&[A, B], &[A, B]));
    both!(request_after(&[A, B], &[B, A]));
    both!(request_after(&[A, B, 4], &[4, A, B]));
    both!(request_after(&[A, B], &[4, A]));
}

//! More from the host to itself than one poll hands over.
//!
//! What a program sends to an address of its own host crosses no link, and a
//! poll hands over only so much of it. The rest is due at once: no device has to
//! wake for it, and no time has to pass.

use super::own_address::{Link, own};
use super::own_address_sizes::host;
use fictionet_core::Time;
use fictionet_net::OwnedNet;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};

const NOW: Time = Time::from_millis(4_000);

/// Polls while the host says that it has more to do now.
fn poll_all(net: &mut OwnedNet, link: &mut Link) {
    net.poll(NOW, link);
    while net.poll_at(NOW) == Some(NOW) {
        net.poll(NOW, link);
    }
}

#[test]
fn many_datagrams_to_an_own_address_arrive_at_once() {
    const COUNT: u16 = 200;
    let (mut net, mut link) = host(1_500);
    let buffers = UdpBuffers::new().datagrams(COUNT.into()).bytes(4_000);
    for v6 in [false, true] {
        let from = net.bind_udp(4000, buffers, UdpOptions::new()).unwrap();
        let to = net.bind_udp(4001, buffers, UdpOptions::new()).unwrap();
        link.sent.clear();
        for n in 0..COUNT {
            let sent = net
                .udp_mut(&from)
                .send_to(&n.to_be_bytes(), (own(v6), 4001));
            assert_eq!(sent, Ok(()));
        }
        poll_all(&mut net, &mut link);
        for n in 0..COUNT {
            let mut got = [0; 2];
            assert_eq!(net.udp_mut(&to).recv_from(&mut got).unwrap().0, 2);
            assert_eq!(got, n.to_be_bytes());
        }
        assert_eq!(link.sent.len(), 0);
        net.close(from).unwrap();
        net.close(to).unwrap();
    }
}

#[test]
fn a_long_stream_to_an_own_address_arrives_at_once() {
    const LEN: usize = 1_000_000;
    let (mut net, mut link) = host(1_500);
    let (buffers, options) = (TcpBuffers::new(), TcpOptions::new());
    let mut listener = net.listen(80, 1, buffers, options).unwrap();
    for v6 in [false, true] {
        let to = (own(v6), 80);
        let from = net.connect(to, LocalPort::Any, buffers, options).unwrap();
        link.sent.clear();
        poll_all(&mut net, &mut link);
        let to = net.accept(&mut listener).unwrap().unwrap();
        let text: Vec<u8> = (0..LEN).map(|at| (at % 251) as u8).collect();
        let (mut sent, mut got) = (0, Vec::new());
        while got.len() < LEN {
            sent += net.tcp_mut(&from).send(&text[sent..]).unwrap_or(0);
            poll_all(&mut net, &mut link);
            let mut buffer = vec![0; 65_536];
            let n = net.tcp_mut(&to).recv(&mut buffer);
            got.extend_from_slice(&buffer[..n.expect("text is there with no time passed")]);
        }
        assert!(got == text);
        assert_eq!(link.sent.len(), 0);
    }
}

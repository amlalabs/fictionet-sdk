//! smoltcp 0.14's `examples/loopback.rs`, its `main` as the test body,
//! with the imports changed. The other changes:
//! - `Loopback::new(Medium::Ethernet)` becomes `Medium::Ip`: no link
//!   engine is joined yet;
//! - 127.0.0.1/8 becomes 192.168.69.1/24: the IP engine refuses a loopback
//!   address as an interface's own (RFC 1122 3.2.1.3 (g));
//! - the `static mut` buffers become vectors (the workspace forbids
//!   `unsafe`), and the `Medium::Ieee802154` arm goes (no such medium);
//! - the logging goes, and the received text is kept for the asserts.

#![allow(
    missing_docs,
    elided_lifetimes_in_paths,
    clippy::all,
    clippy::pedantic,
    clippy::nursery
)]

use core::str;

use fictionet_net::iface::{Config, Interface, SocketSet};
use fictionet_net::phy::{Device, Loopback, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{EthernetAddress, IpAddress, IpCidr};

mod mock {
    use fictionet_net::time::{Duration, Instant};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicU64, Ordering};

    #[derive(Debug, Clone)]
    pub struct Clock(Arc<AtomicU64>);

    impl Clock {
        pub fn new() -> Clock {
            Clock(Arc::new(AtomicU64::new(0)))
        }

        pub fn advance(&self, duration: Duration) {
            self.0.fetch_add(duration.total_millis(), Ordering::SeqCst);
        }

        pub fn elapsed(&self) -> Instant {
            Instant::from_millis(self.0.load(Ordering::SeqCst) as i64)
        }
    }
}

#[test]
fn loopback() {
    let clock = mock::Clock::new();
    let mut device = Loopback::new(Medium::Ip);

    // Create interface
    let config = match device.capabilities().medium {
        Medium::Ethernet => {
            Config::new(EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x01]).into())
        }
        Medium::Ip => Config::new(fictionet_net::wire::HardwareAddress::Ip),
    };

    let mut iface = Interface::new(config, &mut device, Instant::now());
    iface.update_ip_addrs(|ip_addrs| {
        ip_addrs
            .push(IpCidr::new(IpAddress::v4(192, 168, 69, 1), 24))
            .unwrap();
    });

    // Create sockets
    let server_socket = {
        let tcp_rx_buffer = tcp::SocketBuffer::new(vec![0; 1024]);
        let tcp_tx_buffer = tcp::SocketBuffer::new(vec![0; 1024]);
        tcp::Socket::new(tcp_rx_buffer, tcp_tx_buffer)
    };

    let client_socket = {
        let tcp_rx_buffer = tcp::SocketBuffer::new(vec![0; 1024]);
        let tcp_tx_buffer = tcp::SocketBuffer::new(vec![0; 1024]);
        tcp::Socket::new(tcp_rx_buffer, tcp_tx_buffer)
    };

    let mut sockets: [_; 2] = Default::default();
    let mut sockets = SocketSet::new(&mut sockets[..]);
    let server_handle = sockets.add(server_socket);
    let client_handle = sockets.add(client_socket);

    let mut did_listen = false;
    let mut did_connect = false;
    let mut done = false;
    let mut got = String::new();
    while !done && clock.elapsed() < Instant::from_millis(10_000) {
        iface.poll(clock.elapsed(), &mut device, &mut sockets);

        let socket = sockets.get_mut::<tcp::Socket>(server_handle);
        if !socket.is_active() && !socket.is_listening() {
            if !did_listen {
                socket.listen(1234).unwrap();
                did_listen = true;
            }
        }

        if socket.can_recv() {
            got = socket
                .recv(|buffer| (buffer.len(), str::from_utf8(buffer).unwrap().to_owned()))
                .unwrap();
            socket.close();
            done = true;
        }

        let socket = sockets.get_mut::<tcp::Socket>(client_handle);
        let cx = iface.context();
        if !socket.is_open() {
            if !did_connect {
                socket
                    .connect(cx, (IpAddress::v4(192, 168, 69, 1), 1234), 65000)
                    .unwrap();
                did_connect = true;
            }
        }

        if socket.can_send() {
            socket.send_slice(b"0123456789abcdef").unwrap();
            socket.close();
        }

        match iface.poll_delay(clock.elapsed(), &sockets) {
            Some(Duration::ZERO) => {}
            Some(delay) => clock.advance(delay),
            None => clock.advance(Duration::from_millis(1)),
        }
    }

    assert!(done, "this is taking too long");
    assert_eq!(got, "0123456789abcdef");
}

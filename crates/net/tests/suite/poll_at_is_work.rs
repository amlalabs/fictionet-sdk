//! A program that polls exactly when `poll_at` says finds the work due: no poll before that moment
//! sends a thing, and no moment is named twice. The clock starts between two whole milliseconds.

use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::Net;
use fictionet_net::address::HardwareAddress;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};

/// Counts the packets that go, and gives none.
struct Count(usize, [u8; 1500]);

impl Device for Count {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        None
    }

    fn release(&mut self) {}

    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        Some(&mut self.1[..len])
    }

    fn send(&mut self) {
        self.0 += 1;
    }

    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

#[test]
fn each_moment_poll_at_names_has_work() {
    for part in [0, 1, 500, 999] {
        let mut now = Time::from_micros(7_000_000 + part);
        let mut wire = Count(0, [0; 1500]);
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .build(&mut wire, now)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, 1]), 24).unwrap()])
            .unwrap();
        let _dial = net
            .connect(
                Endpoint::new(Address::V4([10, 0, 0, 2]), 80),
                LocalPort::Any,
                TcpBuffers::new(),
                TcpOptions::new(),
            )
            .unwrap();
        net.poll(now, &mut wire);
        for sent in 1..5 {
            assert_eq!(wire.0, sent, "{part}: the SYN goes, and goes again");
            let at = net.poll_at(now).expect("a SYN without an answer waits");
            assert!(at > now, "{part}: {at:?} is named twice");
            net.poll(Time::from_micros(at.as_micros() - 1), &mut wire);
            assert_eq!(wire.0, sent, "{part}: nothing is due before {at:?}");
            now = at;
            net.poll(now, &mut wire);
        }
    }
}

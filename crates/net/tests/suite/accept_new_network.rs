//! What `Builder::build` answers, and what it made, through public calls alone: the
//! native run beside the statement `NetAccept.NewNetworkIsAsAsked`. The
//! answer foreseen comes from the RFCs and the documentation of the call, not from the code.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::BTreeMap;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::BuildError;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::time::Instant;
use fictionet_net::{Net, Secrets};

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d) % n
    }
    fn of<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u64) as usize]
    }
}

struct Port {
    medium: Medium,
    mtu: usize,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Port {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        None
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

fn one_network(rng: &mut Rng, arms: &mut BTreeMap<&'static str, u64>) {
    let packets = rng.of(&[0, 67, 68, 100, 576, 1279, 1280, 1500, 9000, 70_000]);
    let messages = rng.of(&[0, 3, 4, 16, 17]);
    let medium = rng.of(&[Medium::Ethernet, Medium::Ip]);
    let near = rng.of(&[
        0, 14, 67, 68, 69, 81, 82, 83, 576, 1279, 1280, 1281, 1293, 1294, 1500, 1514, 9000, 70000,
    ]);
    let mut device = Port {
        medium,
        mtu: near,
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mac = rng.of(&[
        [2, 0, 0, 0, 0, 1],
        [0; 6],
        [1, 0, 0, 0, 0, 1],
        [0xff; 6],
        [0, 0, 0, 0, 0, 9],
    ]);
    let ethernet = rng.below(3) != 0;
    let hardware = if ethernet {
        HardwareAddress::Ethernet(EthernetAddress(mac))
    } else {
        HardwareAddress::Ip
    };
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [5; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    };
    let mut t = fictionet_layer_tcp::Config {
        connections: rng.of(&[0, 1, 2]),
        receive_bytes: rng.of(&[0, 1, 1024]),
        send_bytes: rng.of(&[0, 1, 512]),
        runs: 0,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: fictionet_layer_tcp::RESETS,
    };
    let mut u = fictionet_layer_udp::Config {
        sockets: rng.of(&[0, 1, 2]),
        entries: rng.of(&[0, 1, 3]),
        payload_bytes: rng.of(&[1451, 1452, 2000]),
    };
    match rng.below(12) {
        0 => t.resets = 0,
        1 => t.receive_bytes = usize::MAX / 2 + 1,
        2 => u.payload_bytes = usize::MAX / 2,
        _ => {}
    }
    let limits = super::memory::limits_of(&t, &u)
        .packet_bytes(packets)
        .icmp_messages(messages);

    // What the RFCs and the documentation say.
    let on_ethernet = medium == Medium::Ethernet;
    let device_mtu = if on_ethernet {
        near.saturating_sub(14)
    } else {
        near
    };
    // RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address.
    let station = !on_ethernet || (ethernet && mac[0].is_multiple_of(2) && mac != [0; 6]);
    let serves = device_mtu >= 68 && station;
    let valid = packets >= 68
        && messages >= 4
        && t.resets != 0
        && t.receive_bytes <= usize::MAX / 2
        && t.send_bytes <= usize::MAX / 2
        && u.entries != 0
        && u.payload_bytes >= 1452;
    let fits = t
        .connections
        .checked_mul(t.receive_bytes + t.send_bytes)
        .is_some()
        && (2 * u.sockets).checked_mul(u.entries).is_some()
        && (2 * u.sockets).checked_mul(u.payload_bytes).is_some();

    let now = rng.of(&[0, 1, 1000, 86_400_000, 1 << 40]);
    let answer =
        Net::builder(hardware, secrets, limits).build(&mut device, Instant::from_millis(now));
    let mut hit = |arm| *arms.entry(arm).or_default() += 1;
    let mut net = match answer {
        Err(BuildError::Device) => {
            assert!(!serves, "refused mtu {near} {medium:?} {hardware:?}");
            return hit(if !station {
                "station address"
            } else {
                "mtu below 68"
            });
        }
        Err(BuildError::Layout(_)) => {
            assert!(serves && !(valid && fits));
            return hit(if valid {
                "layout overflows"
            } else {
                "limits refused"
            });
        }
        // The allocator has no such room.
        Err(BuildError::Allocation) => {
            assert!(serves && valid && fits && u.payload_bytes > 1 << 40 && u.sockets != 0);
            return hit("no room");
        }
        Err(e) => panic!("{e:?}"),
        Ok(net) => net,
    };
    assert!(
        serves && valid && fits,
        "made mtu {near} {medium:?} {hardware:?} {limits:?}"
    );
    hit("made");
    assert_eq!(net.ip_addrs().iter().count(), 0);

    // It sends no packet longer than the device or the program allows.
    let me = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(me, 24).unwrap()]).unwrap();
    let mtu = device_mtu.min(packets).min(65_535);
    let whole = net.udp_max_sizes(me, Address::V4([10, 0, 0, 2]), 0).1;
    assert_eq!(whole, mtu - 20, "packets {packets} mtu {near} {medium:?}");

    // It is made at `now`: its clock does not go back to a poll before it.
    if on_ethernet || t.connections == 0 {
        return;
    }
    let there = Endpoint::new(Address::V4([10, 0, 0, 2]), 80);
    let _client = net.connect(there, LocalPort::Any).unwrap();
    net.poll(Instant::from_millis(0), &mut device);
    assert_eq!(device.sent.len(), 1, "the SYN");
    let again = net
        .poll_at(Instant::from_millis(0))
        .expect("the SYN's timer")
        .total_millis();
    assert!(
        (now + 1000..now + 1100).contains(&again),
        "a timer at {again} on a network made at {now}"
    );
    hit(if now == 0 {
        "clock from zero"
    } else {
        "clock from now"
    });
}

#[test]
fn a_new_network_is_as_asked() {
    let mut arms = BTreeMap::new();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..32_000 {
        one_network(&mut rng, &mut arms);
    }
    println!("{arms:#?}");
    assert_eq!(arms.len(), 8, "arms not reached");
}

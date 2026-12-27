//! What `Builder::build` answers, and what it made, through public calls alone: the
//! native run beside the statement `NetAccept.NewNetworkIsAsAsked`. The
//! answer foreseen comes from the RFCs and the documentation of the call, not from the code.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::BTreeMap;

use fictionet_core::{DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
use fictionet_net::{Config, Error, Limits, Net};
use fictionet_net::{
    LinkSources,
    memory::{message_arena, reassembly_arena},
};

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

/// The octets of data one of the four datagrams being reassembled can hold in an arena of
/// `R`: eight for each nine octets past a head of 128, and no more than IP has.
const fn holds(r: usize) -> usize {
    let data = if r / 4 < 128 {
        0
    } else {
        (r / 4 - 128) / 9 * 8
    };
    if data < 65472 { data } else { 65472 }
}

fn one_arena<const R: usize, const MB: usize>(
    rng: &mut Rng,
    arms: &mut BTreeMap<&'static str, u64>,
) {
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
    let mut config = Config::new(
        hardware,
        IsnKey::new([1; 32]),
        PortSource::new([2; 32]),
        LinkSources {
            nd: NdSource::new([3; 32]),
            dad: DadSource::new([4; 32]),
        },
        Ipv4IdKey::new([6; 32]),
    );
    let ports = rng.below(3) != 0;
    if ports {
        config = config.udp_ports(UdpPortSource::new([5; 32]));
    }
    let mut limits = Limits::new()
        .tcp(
            rng.of(&[0, 1, 2]),
            rng.of(&[0, 1, 1024]),
            rng.of(&[0, 1, 512]),
        )
        .udp(
            rng.of(&[0, 1, 2]),
            rng.of(&[0, 1, 3]),
            rng.of(&[1451, 1452, 2000]),
        );
    match rng.below(12) {
        0 => limits.tcp.resets = 0,
        1 => limits.tcp.receive_bytes = usize::MAX / 2 + 1,
        2 => limits.udp.payload_bytes = usize::MAX / 2,
        _ => {}
    }

    // What the RFCs and the documentation say.
    let on_ethernet = medium == Medium::Ethernet;
    let device_mtu = if on_ethernet {
        near.saturating_sub(14)
    } else {
        near
    };
    let mtu = device_mtu.min(holds(R) + 20).min(MB / 4);
    // RFC 894: on an Ethernet, IP datagrams go in Ethernet frames, so the station has an address.
    let station = !on_ethernet || (ethernet && mac[0].is_multiple_of(2) && mac != [0; 6]);
    let serves = mtu >= 68
        && holds(R) + 20 >= mtu.max(576)
        && (mtu < 1280 || holds(R) + 40 >= 1500)
        && MB / 4 <= 65535
        && station;
    let (t, u) = (limits.tcp, limits.udp);
    let valid = t.resets != 0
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
    let answer = Net::builder(config)
        .limits(limits)
        .ip_arenas::<R, MB>()
        .build(&mut device, Instant::from_millis(now));
    let mut hit = |arm| *arms.entry(arm).or_default() += 1;
    let mut net = match answer {
        Err(Error::NoUdpPorts) => {
            assert!(u.sockets != 0 && !ports);
            return hit("no UDP ports");
        }
        Err(Error::Device) => {
            assert!(
                (u.sockets == 0 || ports) && !serves,
                "refused R {R} MB {MB} mtu {near} {medium:?} {hardware:?}"
            );
            return hit(if !station {
                "station address"
            } else if mtu < 68 {
                "mtu below 68"
            } else {
                "arenas too small to reassemble"
            });
        }
        Err(Error::Layout(_)) => {
            assert!((u.sockets == 0 || ports) && serves && !(valid && fits));
            return hit(if valid {
                "layout overflows"
            } else {
                "limits refused"
            });
        }
        // The allocator has no such room.
        Err(Error::ArenasRefused) => {
            assert!(
                (u.sockets == 0 || ports)
                    && serves
                    && valid
                    && fits
                    && u.payload_bytes > 1 << 40
                    && u.sockets != 0
            );
            return hit("no room");
        }
        Err(e) => panic!("{e:?}"),
        Ok(net) => net,
    };
    assert!(
        (u.sockets == 0 || ports) && serves && valid && fits,
        "made R {R} MB {MB} mtu {near} {medium:?} {hardware:?} {limits:?}"
    );
    hit("made");
    assert_eq!(net.ip_addrs().iter().count(), 0);

    // It is made at `now`: its clock does not go back to a poll before it.
    if on_ethernet || t.connections == 0 {
        return;
    }
    let me = IpAddress::v4(10, 0, 0, 1);
    net.set_ip_addrs(&[IpCidr::new(me, 24).unwrap()]).unwrap();
    let there = IpEndpoint::new(IpAddress::v4(10, 0, 0, 2), 80);
    let _client = net.connect(there, 0).unwrap();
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
    for _ in 0..4000 {
        one_arena::<{ reassembly_arena(1500) }, { message_arena(1500) }>(&mut rng, &mut arms);
        one_arena::<{ reassembly_arena(9000) }, { message_arena(9000) }>(&mut rng, &mut arms);
        one_arena::<{ reassembly_arena(68) }, { message_arena(68) }>(&mut rng, &mut arms);
        one_arena::<{ reassembly_arena(1500) }, { message_arena(100) }>(&mut rng, &mut arms);
        one_arena::<{ reassembly_arena(1500) }, 271>(&mut rng, &mut arms);
        one_arena::<2000, { message_arena(1500) }>(&mut rng, &mut arms);
        one_arena::<6500, { message_arena(1500) }>(&mut rng, &mut arms);
        one_arena::<0, 0>(&mut rng, &mut arms);
    }
    println!("{arms:#?}");
    assert_eq!(arms.len(), 10, "arms not reached");
}

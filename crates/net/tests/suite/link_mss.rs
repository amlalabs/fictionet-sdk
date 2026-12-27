//! TCP over a link whose MTU is below 1500 octets: no segment is larger than
//! the link carries (RFC 9293 section 3.7.1: the effective send MSS is at
//! most MMS_S less the headers, and MMS_S follows the link MTU).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::memory::{
    OwnedTcp, OwnedUdp, STANDARD_MESSAGES, STANDARD_REASSEMBLY, message_arena, reassembly_arena,
};
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::{Net, TcpListener, TcpStream};

/// A network whose interface's arenas are `R` and `MB` octets.
type NetOf<const R: usize, const MB: usize> = Net<OwnedTcp, OwnedUdp<false>, R, MB>;

/// The arenas of an interface configured for a 9000-octet link.
const JR: usize = reassembly_arena(9000);
const JM: usize = message_arena(9000);
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

use super::memory::net_tcp_only;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Pipe {
    rx: Shared,
    tx: Shared,
    medium: Medium,
    mtu: usize,
    sent: Rc<RefCell<usize>>,
    frame: Vec<u8>,
}

impl Device for Pipe {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        *self.sent.borrow_mut() += 1;
        assert!(*self.sent.borrow() < 100_000, "runaway sending");
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

fn net<const R: usize, const MB: usize>(device: &mut Pipe, last: u8, v6: bool) -> NetOf<R, MB> {
    let hardware = match device.medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last])),
        _ => HardwareAddress::Ip,
    };
    let mut net = Net::builder(
        hardware,
        super::secrets_of(u64::from(last), last),
        net_tcp_only(1, 65535),
    )
    .ip_arenas()
    .build(device, Instant::from_millis(0))
    .unwrap();
    let own = [
        IpCidr::new(IpAddress::v4(10, 0, 0, last), 24).unwrap(),
        IpCidr::new(v6_of(last), 64).unwrap(),
    ];
    net.set_ip_addrs(if v6 { &own } else { &own[..1] }).unwrap();
    net
}

fn v6_of(last: u8) -> IpAddress {
    IpAddress::Ipv6(fictionet_net::wire::Ipv6Address::from_bits(
        0xfd00_0000_0000_0000_0000_0000_0000_0000 | u128::from(last),
    ))
}

/// The world's link: its medium, device MTU (the frame without FCS on
/// Ethernet), whether the connection is over IPv6, and the IP MTU of a
/// path in the middle that fragments A's packets to B, if any.
#[derive(Clone, Copy)]
struct Opts {
    medium: Medium,
    mtu: usize,
    v6: bool,
    fragment: Option<usize>,
}

struct World<const R: usize, const MB: usize> {
    a: NetOf<R, MB>,
    b: NetOf<R, MB>,
    da: Pipe,
    db: Pipe,
    client: TcpStream,
    /// B's listener on port 80, until it hands over `server`.
    listener: TcpListener,
    /// B's end of the connection, once accepted.
    server: Option<TcpStream>,
    now: i64,
    fragment: Option<usize>,
    /// The longest TCP segment, header options and data, A sent.
    longest: usize,
}

/// Two networks configured for a 9000-octet link.
type Jumbo = World<JR, JM>;
/// Two networks configured for a 1500-octet link.
type Standard = World<STANDARD_REASSEMBLY, STANDARD_MESSAGES>;

impl<const R: usize, const MB: usize> World<R, MB> {
    fn with(opts: Opts) -> Self {
        let mut w = Self::opening_with(opts);
        for _ in 0..4 {
            w.settle();
        }
        w
    }

    fn opening(medium: Medium, mtu: usize) -> Self {
        Self::opening_with(Opts {
            medium,
            mtu,
            v6: false,
            fragment: None,
        })
    }

    fn opening_with(opts: Opts) -> Self {
        let Opts {
            medium,
            mtu,
            v6,
            fragment,
        } = opts;
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let n = Rc::new(RefCell::new(0));
        let mut da = Pipe {
            frame: Vec::new(),
            rx: x.clone(),
            tx: y.clone(),
            medium,
            mtu,
            sent: n.clone(),
        };
        let mut db = Pipe {
            frame: Vec::new(),
            rx: y,
            tx: x,
            medium,
            mtu,
            sent: n,
        };
        let mut a = net(&mut da, 1, v6);
        let mut b = net(&mut db, 2, v6);
        let listener = b
            .listen_with(80, TcpOptions::new().ack_delay(None))
            .unwrap();
        // The client names its address: an IPv6 one is under test at first.
        let (own_address, server_address) = if v6 {
            (v6_of(1), v6_of(2))
        } else {
            (IpAddress::v4(10, 0, 0, 1), IpAddress::v4(10, 0, 0, 2))
        };
        let client = a
            .connect_with(
                IpEndpoint::new(server_address, 80),
                (own_address, 10000),
                TcpOptions::new().ack_delay(None),
            )
            .unwrap();
        Self {
            a,
            b,
            da,
            db,
            client,
            listener,
            server: None,
            now: 0,
            fragment,
            longest: 0,
        }
    }

    fn settle(&mut self) {
        let now = Instant::from_millis(self.now);
        for _ in 0..100 {
            self.a.poll(now, &mut self.da);
            let sent: Vec<Vec<u8>> = self.db.rx.borrow_mut().drain(..).collect();
            for frame in sent {
                let ip = if matches!(self.db.medium, Medium::Ethernet) {
                    &frame[14..]
                } else {
                    &frame[..]
                };
                self.longest = self.longest.max(tcp_segment_len(ip));
                let mut out = match self.fragment {
                    Some(mtu) => fragments(ip, mtu),
                    None => vec![ip.to_vec()],
                };
                if matches!(self.db.medium, Medium::Ethernet) {
                    for packet in &mut out {
                        let mut f = frame[..14].to_vec();
                        f.extend_from_slice(packet);
                        f.resize(f.len().max(60), 0);
                        *packet = f;
                    }
                }
                self.db.rx.borrow_mut().extend(out);
            }
            self.b.poll(now, &mut self.db);
            self.accept();
            if self.da.rx.borrow().is_empty() && self.db.rx.borrow().is_empty() {
                return;
            }
        }
        panic!("the link never went quiet");
    }

    /// Takes B's connection from its listener once the handshake is done.
    fn accept(&mut self) {
        if self.server.is_none() {
            self.server = self.b.accept(&mut self.listener).unwrap();
        }
    }
}

#[test]
fn tcp_segments_fit_a_link_below_1500() {
    // A bare IP link of MTU 1000: MMS_S is 980 octets for IPv4 (RFC 9293
    // 3.7.1, RFC 1122 3.3.1), so no TCP segment may carry more than 960
    // octets of data, and 5000 octets still arrive.
    carries_5000_octets(Medium::Ip, 1000);
}

#[test]
fn tcp_segments_fit_an_ethernet_link_below_1500() {
    // The same over Ethernet, frames of at most 1014 octets: an IP MTU of
    // 1000. IP refuses a segment larger than that as too large, and TCP
    // recomputes its send MSS from the path's MTU IP gives with the
    // refusal (RFC 1191 section 6.4, RFC 8201 section 5.4).
    carries_5000_octets(Medium::Ethernet, 1014);
}

#[test]
fn tcp_carries_data_over_a_9000_octet_ethernet_link() {
    // Ethernet frames of up to 9014 octets: an IP MTU of 9000. Each end
    // offers an MSS no larger than what it can receive (RFC 9293 3.7.1,
    // MUST-67: at most MMS_R - 20, MMS_R the largest transport message it
    // can receive and reassemble), so a segment of the size the server
    // offered reaches it. DST seed 300001415053 (MTU 9000): the server
    // offered 8960, dropped the 3702-octet frame of a 3648-octet segment,
    // and never acknowledged it.
    carries_5000_octets(Medium::Ethernet, 9014);
}

#[test]
fn tcp_carries_data_over_a_9000_octet_ethernet_link_over_ipv6() {
    // The same over IPv6: the server offers 8940 (9000 less the 40-octet
    // IPv6 header and 20 of TCP), and segments of that size arrive.
    let w = carries::<JR, JM>(
        Opts {
            medium: Medium::Ethernet,
            mtu: 9014,
            v6: true,
            fragment: None,
        },
        40_000,
    );
    assert_eq!(w.longest, 8940);
}

#[test]
fn full_jumbo_segments_arrive_and_are_as_long_as_the_mss_offered() {
    // RFC 9293 3.7.1: each end sends segments of data and options of up
    // to the MSS the other offered, 8960 on a 9000-octet IPv4 link; that
    // MSS is at most MMS_R - 20, so they arrive.
    for medium in [Medium::Ethernet, Medium::Ip] {
        let mtu = if matches!(medium, Medium::Ethernet) {
            9014
        } else {
            9000
        };
        let w = carries::<JR, JM>(
            Opts {
                medium,
                mtu,
                v6: false,
                fragment: None,
            },
            40_000,
        );
        assert_eq!(w.longest, 8960, "{}", mtu);
    }
}

#[test]
fn a_jumbo_segment_fragmented_on_the_way_is_reassembled() {
    // The path from A to B fragments A's 9000-octet datagrams to 1500
    // (a router on the way, RFC 791 section 3.2): B reassembles them,
    // since EMTU_R is at least its link MTU (RFC 1122 section 3.3.2), for
    // IPv4 and IPv6.
    for v6 in [false, true] {
        let w = carries::<JR, JM>(
            Opts {
                medium: Medium::Ethernet,
                mtu: 9014,
                v6,
                fragment: Some(1500),
            },
            40_000,
        );
        assert_eq!(w.longest, if v6 { 8940 } else { 8960 }, "{v6}");
    }
}

#[test]
fn an_interface_configured_for_1500_uses_a_9000_octet_device_at_1500() {
    // The interface's arenas are sized for its configured MTU: one for
    // 1500 octets offers the MSS of 1500 on a 9000-octet device (1460),
    // and sends no segment longer, so what it offers it receives (RFC 9293
    // 3.7.1, MUST-67).
    let w: Standard = carries(
        Opts {
            medium: Medium::Ethernet,
            mtu: 9014,
            v6: false,
            fragment: None,
        },
        40_000,
    );
    assert_eq!(w.longest, 1460);
}

fn carries_5000_octets(medium: Medium, mtu: usize) {
    carries::<JR, JM>(
        Opts {
            medium,
            mtu,
            v6: false,
            fragment: None,
        },
        5000,
    );
}

/// Sends `len` octets from A to B and checks they arrive; the world after.
fn carries<const R: usize, const MB: usize>(opts: Opts, len: usize) -> World<R, MB> {
    let mut w = World::<R, MB>::with(opts);
    let data: Vec<u8> = (0..len).map(|i| i as u8).collect();
    let mut sink = vec![0; 65535];
    let mut got = Vec::new();
    let mut sent = 0;
    for _ in 0..1000 {
        w.now += 10;
        if sent < data.len() {
            sent += w.a.tcp_mut(&w.client).send(&data[sent..]).unwrap();
        }
        w.settle();
        if let Some(server) = &w.server
            && let Ok(n) = w.b.tcp_mut(server).recv(&mut sink)
        {
            got.extend_from_slice(&sink[..n]);
        }
        if got.len() == data.len() {
            break;
        }
    }
    assert_eq!(got, data);
    w
}

/// The octets of the TCP segment past its fixed 20-octet header, options
/// and data, in the IP packet `ip`; 0 for another packet or a fragment.
fn tcp_segment_len(ip: &[u8]) -> usize {
    tcp_len(ip).saturating_sub(20)
}

/// The octets of the TCP segment, header and data, in the IP packet `ip`,
/// or 0 for another packet or a fragment.
fn tcp_len(ip: &[u8]) -> usize {
    match ip.first().map(|b| b >> 4) {
        Some(4) => {
            let header = usize::from(ip[0] & 0x0f) * 4;
            let total = usize::from(u16::from_be_bytes([ip[2], ip[3]]));
            let fragment = u16::from_be_bytes([ip[6], ip[7]]) & 0x3fff != 0;
            if ip[9] == 6 && !fragment {
                total - header
            } else {
                0
            }
        }
        Some(6) if ip[6] == 6 => usize::from(u16::from_be_bytes([ip[4], ip[5]])),
        _ => 0,
    }
}

/// `ip` in fragments of at most `mtu` octets, or whole if it fits (RFC 791
/// section 3.2; RFC 8200 section 4.5, the packet's fragmentable part being
/// all after its fixed header).
fn fragments(ip: &[u8], mtu: usize) -> Vec<Vec<u8>> {
    if ip.len() <= mtu {
        return vec![ip.to_vec()];
    }
    let mut out = Vec::new();
    if ip[0] >> 4 == 4 {
        let header = usize::from(ip[0] & 0x0f) * 4;
        let data = &ip[header..];
        let step = (mtu - header) / 8 * 8;
        let mut at = 0;
        while at < data.len() {
            let end = (at + step).min(data.len());
            let mut f = ip[..header].to_vec();
            f.extend_from_slice(&data[at..end]);
            let total = f.len() as u16;
            f[2..4].copy_from_slice(&total.to_be_bytes());
            let more = if end < data.len() { 0x2000 } else { 0 };
            f[6..8].copy_from_slice(&(more | (at / 8) as u16).to_be_bytes());
            f[10..12].copy_from_slice(&[0, 0]);
            let mut sum = 0u32;
            for pair in f[..header].chunks(2) {
                sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
            }
            while sum > 0xffff {
                sum = (sum & 0xffff) + (sum >> 16);
            }
            f[10..12].copy_from_slice(&(!(sum as u16)).to_be_bytes());
            out.push(f);
            at = end;
        }
    } else {
        let next = ip[6];
        let data = &ip[40..];
        let step = (mtu - 48) / 8 * 8;
        let mut at = 0;
        while at < data.len() {
            let end = (at + step).min(data.len());
            let mut f = ip[..40].to_vec();
            f[6] = 44;
            let more = u16::from(end < data.len());
            f.extend_from_slice(&[next, 0]);
            f.extend_from_slice(&(((at / 8) as u16) << 3 | more).to_be_bytes());
            f.extend_from_slice(&0x1234_5678u32.to_be_bytes());
            f.extend_from_slice(&data[at..end]);
            let payload = (f.len() - 40) as u16;
            f[4..6].copy_from_slice(&payload.to_be_bytes());
            out.push(f);
            at = end;
        }
    }
    out
}

/// The MSS option in a bare IPv4 TCP packet, checking the handshake flags.
fn offered_mss(packet: &[u8], flags: u8) -> Option<u16> {
    let ip_header = usize::from(packet[0] & 0x0f) * 4;
    let tcp = &packet[ip_header..];
    assert_eq!(tcp[13] & 0x12, flags);
    let header_end = usize::from(tcp[12] >> 4) * 4;
    fictionet_proto_tcp::segment::options(&tcp[20..header_end])
        .unwrap()
        .mss
}

#[test]
fn both_ends_advertise_the_ipv4_device_mss() {
    for (mtu, mss) in [
        (68, 28),
        (575, 535),
        (1000, 960),
        (1500, 1460),
        (9000, 8960),
    ] {
        let mut w = Jumbo::opening(Medium::Ip, mtu);
        let now = Instant::from_millis(w.now);
        w.a.poll(now, &mut w.da);
        assert_eq!(offered_mss(&w.db.rx.borrow()[0], 0x02), Some(mss), "{mtu}");
        w.b.poll(now, &mut w.db);
        assert_eq!(offered_mss(&w.da.rx.borrow()[0], 0x12), Some(mss), "{mtu}");
    }
}

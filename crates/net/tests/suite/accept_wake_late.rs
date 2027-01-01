//! What `poll_at` answers while something is late: the native run beside
//! `WakesFor.late` of the whole-stack statement. When the records owe something
//! that was due at the millisecond `t`, `poll_at` names a time in `t` or before
//! it, and the time it was asked at when `t` has passed.

use std::collections::VecDeque;

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::{Net, OwnedNet, TcpStream};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(4096).send_bytes(4096);

#[derive(Clone, Default)]
struct Port {
    rx: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
    frame: Vec<u8>,
    full: bool,
    refused: usize,
}

impl Device for Port {
    fn receive(&mut self, _: Time) -> Option<&[u8]> {
        self.frame = self.rx.pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Time, len: usize) -> Option<&mut [u8]> {
        if self.full {
            self.refused += 1;
            return None;
        }
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(std::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ethernet,
            max_transmission_unit: 1514,
            ..DeviceCapabilities::default()
        }
    }
}

fn is_tcp(f: &[u8]) -> bool {
    f[12..14] == [0x08, 0x00] && f[23] == 6
}

fn host(last: u8, port: &mut Port) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .tcp_capacity(2)
        .build(port, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(Address::V4([10, 0, 0, last]), 24).unwrap()])
        .unwrap();
    net
}

const fn ms(t: Time) -> u64 {
    t.as_micros() / 1000
}

/// B opened a connection to A, and both are at rest.
struct Pair {
    a: OwnedNet,
    b: OwnedNet,
    pa: Port,
    pb: Port,
    now: Time,
    client: TcpStream,
    server: TcpStream,
}

impl Pair {
    fn new() -> Self {
        let (mut pa, mut pb) = (Port::default(), Port::default());
        let mut a = host(1, &mut pa);
        let mut b = host(2, &mut pb);
        let mut listener = a.listen(80, 1, TCP, TcpOptions::new()).unwrap();
        let mut now = Time::ZERO;
        let (mut client, mut server) = (None, None);
        for step in 0..400 {
            if step == 100 {
                let to = Endpoint::new(Address::V4([10, 0, 0, 1]), 80);
                client = Some(
                    b.connect(to, LocalPort::Any, TCP, TcpOptions::new())
                        .unwrap(),
                );
            }
            if server.is_none() {
                server = a.accept(&mut listener).unwrap();
            }
            a.poll(now, &mut pa);
            b.poll(now, &mut pb);
            pb.rx.extend(pa.sent.drain(..));
            pa.rx.extend(pb.sent.drain(..));
            now = now + Duration::from_millis(10);
        }
        Self {
            a,
            b,
            pa,
            pb,
            now,
            client: client.unwrap(),
            server: server.expect("the connection"),
        }
    }

    /// B sends four octets, and A's device holds the segment.
    fn text_for_a(&mut self) {
        self.b.tcp_mut(&self.client).send(b"text").unwrap();
        self.b.poll(self.now, &mut self.pb);
        let segments: Vec<_> = self.pb.sent.drain(..).filter(|f| is_tcp(f)).collect();
        assert_eq!(segments.len(), 1, "B's segment");
        self.pa.rx.extend(segments);
    }

    fn at(&self) -> Option<u64> {
        self.a.poll_at(self.now).map(ms)
    }
}

/// RFC 9293 3.8.6.3 (MUST-40): the ACK of a segment is owed for less than half
/// a second. A poll took the segment at `came` and sent no ACK, so `poll_at`
/// names a time no later than `came` + 500 ms.
#[test]
fn poll_at_names_the_ack_before_it_is_late() {
    let mut pair = Pair::new();
    pair.text_for_a();
    let came = ms(pair.now);
    pair.a.poll(pair.now, &mut pair.pa);
    let acks = pair.pa.sent.iter().filter(|f| is_tcp(f)).count();
    let at = pair.at();
    println!("ack: came {came}, ACKs in the poll {acks}, poll_at {at:?}");
    assert_eq!(pair.a.tcp(&pair.server).status().unwrap().recv_queue, 4);
    if acks == 0 {
        assert!(
            at.is_some_and(|t| t <= came + 500),
            "the segment came at {came}, poll_at names {at:?}"
        );
    }
    // No poll for 600 ms: the ACK is late, so the time asked at is named.
    pair.now = pair.now + Duration::from_millis(600);
    let late = pair.at();
    println!("ack: at {}, poll_at {late:?}", ms(pair.now));
    if acks == 0 {
        assert_eq!(late, Some(ms(pair.now)), "the ACK is 100 ms late");
    }
}

/// The same when the device refused the ACK in the last poll: the text asks the
/// time in every state but one where a path is held (`Held` with no frame
/// refused), so `poll_at` names the time it is asked at.
#[test]
fn poll_at_names_now_for_a_late_ack_the_device_refused() {
    let mut pair = Pair::new();
    pair.text_for_a();
    let came = ms(pair.now);
    pair.pa.full = true;
    pair.a.poll(pair.now, &mut pair.pa);
    let first = (pair.pa.refused, pair.at());
    pair.now = pair.now + Duration::from_millis(500);
    pair.a.poll(pair.now, &mut pair.pa);
    let refused = pair.pa.refused;
    let at = pair.at();
    println!(
        "refused ack: came {came}; after the first poll refused {}, poll_at {:?}; at {} refused {refused}, poll_at {at:?}",
        first.0,
        first.1,
        ms(pair.now)
    );
    assert!(pair.pa.sent.is_empty(), "the device took nothing");
    assert!(refused > 0, "the device refused the ACK");
    assert!(
        at.is_some_and(|t| t <= ms(pair.now)),
        "the ACK was due at {}, the device refused it, and poll_at names {at:?}",
        came + 500
    );
    pair.now = pair.now + Duration::from_millis(7);
    let later = pair.at();
    println!("refused ack: at {}, poll_at {later:?}", ms(pair.now));
    assert_eq!(later, Some(ms(pair.now)), "7 ms after the refusal");
}

/// The first fragment of an IPv4 datagram from 10.0.0.2 to 10.0.0.1, in an
/// Ethernet frame.
fn first_fragment() -> Vec<u8> {
    let mut ip = vec![
        0x45, 0, 0, 36, 0, 9, 0x20, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
    ];
    let mut sum = 0u32;
    for pair in ip.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    ip[10..12].copy_from_slice(&(!(sum as u16)).to_be_bytes());
    let mut frame = vec![2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 8, 0];
    frame.extend_from_slice(&ip);
    frame.extend_from_slice(&[7; 16]);
    frame
}

/// RFC 1122 3.3.2: a reassembly ends at its timeout. A poll took a first
/// fragment at `came`, so `poll_at` names a time no later than the timeout
/// after it, and the time it is asked at once that has passed, also after a
/// poll in which the device refused a frame.
#[test]
fn poll_at_names_the_end_of_a_reassembly() {
    for full in [false, true] {
        let mut pair = Pair::new();
        pair.pa.rx.push_back(first_fragment());
        let came = ms(pair.now);
        pair.a.poll(pair.now, &mut pair.pa);
        let timeout = pair.a.reassembly_timeout().as_millis() as u64;
        let at = pair.at();
        println!("reassembly, full {full}: came {came}, timeout {timeout}, poll_at {at:?}");
        assert!(
            at.is_some_and(|t| t <= came + timeout),
            "the fragment came at {came}, poll_at names {at:?}"
        );
        pair.now = pair.now + Duration::from_millis(timeout + 5);
        let late = pair.at();
        println!(
            "reassembly, full {full}: at {}, poll_at {late:?}",
            ms(pair.now)
        );
        assert_eq!(late, Some(ms(pair.now)), "5 ms past the timeout, no poll");
        if full {
            // B asks for A's link address; A's device refuses the answer.
            let ask = [
                &[0xff; 6][..],
                &[2, 0, 0, 0, 0, 2, 8, 6, 0, 1, 8, 0, 6, 4, 0, 1],
                &[2, 0, 0, 0, 0, 2, 10, 0, 0, 2, 0, 0, 0, 0, 0, 0, 10, 0, 0, 1],
            ]
            .concat();
            pair.pa.rx.push_back(ask);
            pair.pa.full = true;
            pair.a.poll(pair.now, &mut pair.pa);
            let refused = pair.pa.refused;
            let after = pair.at();
            println!(
                "reassembly: poll at {} refused {refused}, poll_at {after:?}",
                ms(pair.now)
            );
            assert!(refused > 0, "the device refused a frame");
            assert_eq!(after, Some(ms(pair.now)), "after the refused poll");
            pair.now = pair.now + Duration::from_millis(3);
            let later = pair.at();
            println!("reassembly: at {}, poll_at {later:?}", ms(pair.now));
            assert_eq!(later, Some(ms(pair.now)), "3 ms after the refused poll");
        }
    }
}

/// RFC 9293 3.6.1: TIME-WAIT ends after two MSL (four minutes). A closes
/// first, B closes after it, and a program that polls A only when `poll_at`
/// says so finds no time named past the moment A's close was answered plus
/// two MSL and 2 ms, until `poll_at` names none.
#[test]
fn poll_at_names_the_end_of_time_wait() {
    let Pair {
        mut a,
        mut b,
        mut pa,
        mut pb,
        mut now,
        client,
        server,
    } = Pair::new();
    a.close(server).unwrap();
    for _ in 0..20 {
        a.poll(now, &mut pa);
        b.poll(now, &mut pb);
        pb.rx.extend(pa.sent.drain(..));
        pa.rx.extend(pb.sent.drain(..));
        now = now + Duration::from_millis(10);
    }
    b.close(client).unwrap();
    for _ in 0..20 {
        a.poll(now, &mut pa);
        b.poll(now, &mut pb);
        pb.rx.extend(pa.sent.drain(..));
        pa.rx.extend(pb.sent.drain(..));
        now = now + Duration::from_millis(10);
    }
    // Every segment of the close came before this time.
    let closed = ms(now);
    let mut named = Vec::new();
    while let Some(at) = a.poll_at(now) {
        named.push(ms(at));
        assert!(
            ms(at) <= closed + 240_000 + 2,
            "closed by {closed}, poll_at names {named:?}"
        );
        assert!(named.len() < 100, "poll_at names {named:?}");
        now = now.max(at);
        a.poll(now, &mut pa);
    }
    println!("time-wait: closed by {closed}, poll_at named {named:?}, then none");
    assert!(!named.is_empty(), "TIME-WAIT has a time");
}

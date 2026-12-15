//! Diagnostic: every frame of one conversation, on smoltcp and on this
//! crate, decoded field by field, for comparison. Ethernet link; ARP; the
//! TCP handshake; two writes of 64 octets and their ACKs; the close from
//! both ends; a UDP datagram, and one to a port nobody binds. Then the
//! same conversation over IPv6 link-local addresses, with neighbour
//! discovery in place of ARP.
#![allow(warnings, missing_docs, clippy::all, clippy::pedantic, clippy::nursery)]

mod support;

/// The device each stack's `phy` asks for, on `Pipe`: smoltcp's tokens, or
/// Fictionet's lent frame bytes.
macro_rules! device {
    (smoltcp) => {
        use smoltcp::phy::{RxToken, TxToken};

        pub struct Pipe {
            rx: Shared,
            tx: Shared,
            who: char,
            log: Log,
        }

        fn pipe(rx: Shared, tx: Shared, who: char, log: Log) -> Pipe {
            Pipe { rx, tx, who, log }
        }

        pub struct Rx(Vec<u8>);
        pub struct Tx(Shared, char, Log);
        impl RxToken for Rx {
            fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
                f(&self.0)
            }
        }
        impl TxToken for Tx {
            fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
                let mut p = vec![0u8; len];
                let r = f(&mut p);
                self.2.borrow_mut().push((self.1, p.clone()));
                self.0.borrow_mut().push_back(p);
                r
            }
        }
        impl Device for Pipe {
            type RxToken<'a> = Rx;
            type TxToken<'a> = Tx;
            fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
                let p = self.rx.borrow_mut().pop_front()?;
                Some((Rx(p), Tx(self.tx.clone(), self.who, self.log.clone())))
            }
            fn transmit(&mut self, _: Instant) -> Option<Tx> {
                Some(Tx(self.tx.clone(), self.who, self.log.clone()))
            }
            fn capabilities(&self) -> DeviceCapabilities {
                let mut c = DeviceCapabilities::default();
                c.medium = Medium::Ethernet;
                c.max_transmission_unit = 1514;
                c
            }
        }
    };
    (fictionet_net) => {
        /// `frame` is the frame lent to the interface, received or to send.
        pub struct Pipe {
            rx: Shared,
            tx: Shared,
            who: char,
            log: Log,
            frame: Vec<u8>,
        }

        fn pipe(rx: Shared, tx: Shared, who: char, log: Log) -> Pipe {
            Pipe {
                rx,
                tx,
                who,
                log,
                frame: Vec::new(),
            }
        }

        impl Device for Pipe {
            fn capabilities(&self) -> DeviceCapabilities {
                let mut c = DeviceCapabilities::default();
                c.medium = Medium::Ethernet;
                c.max_transmission_unit = 1514;
                c
            }
            fn receive(&mut self, _: Instant) -> Option<&[u8]> {
                self.frame = self.rx.borrow_mut().pop_front()?;
                Some(&self.frame)
            }
            fn release(&mut self) {}
            fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
                self.frame = vec![0u8; len];
                Some(&mut self.frame)
            }
            fn send(&mut self) {
                let p = std::mem::take(&mut self.frame);
                self.log.borrow_mut().push((self.who, p.clone()));
                self.tx.borrow_mut().push_back(p);
            }
        }
    };
}

pub mod smol {
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use std::rc::Rc;

    use super::support::Fixed;
    use smoltcp::iface::{Config, Interface, SocketSet};
    use smoltcp::phy::{Device, DeviceCapabilities, Medium};
    use smoltcp::socket::{tcp, udp};
    use smoltcp::time::Instant;
    use smoltcp::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr};

    pub type Log = Rc<RefCell<Vec<(char, Vec<u8>)>>>;
    type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;
    device!(smoltcp);

    fn addr(last: u8) -> IpAddress {
        IpAddress::v4(10, 0, 0, last)
    }

    pub fn run() -> Vec<(char, Vec<u8>)> {
        let log: Log = Rc::new(RefCell::new(Vec::new()));
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = pipe(x.clone(), y.clone(), 'a', log.clone());
        let mut db = pipe(y, x, 'b', log.clone());
        let mk = |d: &mut Pipe, last: u8| {
            let hw = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
            let mut i = Interface::new(Config::fixed(hw), d, Instant::from_millis(0));
            i.update_ip_addrs(|a| a.push(IpCidr::new(addr(last), 24)).unwrap());
            i
        };
        let mut a = mk(&mut da, 1);
        let mut b = mk(&mut db, 2);
        let mut sa = SocketSet::new(vec![]);
        let mut sb = SocketSet::new(vec![]);
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        s.set_ack_delay(None);
        s.listen(80).unwrap();
        let srv = sb.add(s);
        let mut c = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; 65535]),
            tcp::SocketBuffer::new(vec![0; 65535]),
        );
        c.set_ack_delay(None);
        c.connect(a.context(), (addr(2), 80), 10000).unwrap();
        let cli = sa.add(c);
        let meta = || vec![udp::PacketMetadata::EMPTY; 8];
        let mut u1 = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
        );
        u1.bind(5000).unwrap();
        let ua = sa.add(u1);
        let mut u2 = udp::Socket::new(
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
            udp::PacketBuffer::new(meta(), vec![0; 8192]),
        );
        u2.bind(5001).unwrap();
        sb.add(u2);
        let mut now = 0i64;
        let mut sink = vec![0u8; 65535];
        macro_rules! settle {
            () => {{
                for _ in 0..20 {
                    let t = Instant::from_millis(now);
                    a.poll(t, &mut da, &mut sa);
                    b.poll(t, &mut db, &mut sb);
                    let s = sb.get_mut::<tcp::Socket<'_>>(srv);
                    while s.can_recv() {
                        let _ = s.recv_slice(&mut sink);
                    }
                    if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
                        break;
                    }
                }
            }};
        }
        for _ in 0..3 {
            settle!();
            now += 1;
        }
        for _ in 0..2 {
            now += 1;
            sa.get_mut::<tcp::Socket<'_>>(cli)
                .send_slice(&[7; 64])
                .unwrap();
            settle!();
        }
        now += 1;
        sa.get_mut::<tcp::Socket<'_>>(cli).close();
        settle!();
        now += 1;
        sb.get_mut::<tcp::Socket<'_>>(srv).close();
        settle!();
        now += 1;
        sa.get_mut::<udp::Socket<'_>>(ua)
            .send_slice(&[9; 16], (addr(2), 5001))
            .unwrap();
        settle!();
        now += 1;
        sa.get_mut::<udp::Socket<'_>>(ua)
            .send_slice(&[9; 16], (addr(2), 5999))
            .unwrap();
        settle!();
        let out = log.borrow().clone();
        out
    }
}

/// This crate's conversation, over IPv4 or over IPv6 link-local addresses.
/// smoltcp is built here without IPv6 (the reference of the `against`
/// bench), so the IPv6 conversation runs on this crate alone.
pub mod ours {
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use std::rc::Rc;

    use super::support::{net_config, net_limits};
    use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
    use fictionet_net::time::Instant;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};
    use fictionet_net::{Net, OwnedNet};

    pub type Log = Rc<RefCell<Vec<(char, Vec<u8>)>>>;
    type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;
    device!(fictionet_net);

    fn addr(v6: bool, last: u8) -> IpAddress {
        if v6 {
            IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, u16::from(last))
        } else {
            IpAddress::v4(10, 0, 0, last)
        }
    }

    pub fn run(v6: bool) -> Vec<(char, Vec<u8>)> {
        let log: Log = Rc::new(RefCell::new(Vec::new()));
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = pipe(x.clone(), y.clone(), 'a', log.clone());
        let mut db = pipe(y, x, 'b', log.clone());
        let mk = |d: &mut Pipe, last: u8| -> OwnedNet {
            let hw = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
            let limits = net_limits(1, 65535, 1, 8, 8192);
            let mut n = Net::owned(
                net_config(hw, u32::from(last)),
                limits,
                d,
                Instant::from_millis(0),
            )
            .unwrap();
            n.iface_mut()
                .update_ip_addrs(|a| {
                    a.push(IpCidr::new(addr(v6, last), if v6 { 64 } else { 24 }).unwrap())
                        .unwrap()
                })
                .unwrap();
            n
        };
        let mut a = mk(&mut da, 1);
        let mut b = mk(&mut db, 2);
        let mut listener = b.tcp_listen_with(80, |o| o.ack_delay = None).unwrap();
        let cli = a
            .tcp_connect_with(IpEndpoint::new(addr(v6, 2), 80), 10000, |o| {
                o.ack_delay = None;
            })
            .unwrap();
        let ua = a.udp_bind(5000).unwrap();
        let _ub = b.udp_bind(5001).unwrap();
        let mut srv = None;
        let mut now = 0i64;
        let mut sink = vec![0u8; 65535];
        macro_rules! settle {
            () => {{
                for _ in 0..20 {
                    let t = Instant::from_millis(now);
                    a.poll(t, &mut da);
                    b.poll(t, &mut db);
                    if srv.is_none() {
                        srv = b.accept(&mut listener).unwrap();
                    }
                    if let Some(s) = &srv {
                        while let Ok(1..) = b.tcp(s).recv_slice(&mut sink) {}
                    }
                    if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
                        break;
                    }
                }
            }};
        }
        for _ in 0..(if v6 { 60 } else { 3 }) {
            settle!();
            now += if v6 { 50 } else { 1 };
        }
        for _ in 0..2 {
            now += 1;
            a.tcp(&cli).send_slice(&[7; 64]).unwrap();
            settle!();
        }
        now += 1;
        a.tcp(&cli).shutdown().unwrap();
        settle!();
        now += 1;
        b.tcp(srv.as_ref().unwrap()).shutdown().unwrap();
        settle!();
        now += 1;
        let to = IpEndpoint::new(addr(v6, 2), 5001);
        a.udp(&ua).send_slice(&[9; 16], to).unwrap();
        settle!();
        now += 1;
        let to = IpEndpoint::new(addr(v6, 2), 5999);
        a.udp(&ua).send_slice(&[9; 16], to).unwrap();
        settle!();
        let out = log.borrow().clone();
        out
    }
}

/// The same conversation on the interface and the socket set's own calls.
mod raw {
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use std::rc::Rc;

    use super::support::{Fixed, limits, sockets, tune};
    use fictionet_net::iface::{Config, Interface};
    use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
    use fictionet_net::socket::udp::UdpTo;
    use fictionet_net::time::Instant;
    use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint};

    pub type Log = Rc<RefCell<Vec<(char, Vec<u8>)>>>;
    type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;
    device!(fictionet_net);

    fn addr(v6: bool, last: u8) -> IpAddress {
        if v6 {
            IpAddress::v6(0xfe80, 0, 0, 0, 0, 0, 0, u16::from(last))
        } else {
            IpAddress::v4(10, 0, 0, last)
        }
    }

    pub fn run(v6: bool) -> Vec<(char, Vec<u8>)> {
        let log: Log = Rc::new(RefCell::new(Vec::new()));
        let x: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let y: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut da = pipe(x.clone(), y.clone(), 'a', log.clone());
        let mut db = pipe(y, x, 'b', log.clone());
        let mk = |d: &mut Pipe, last: u8| {
            let hw = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
            let mut i = Interface::new(Config::fixed(hw), d, Instant::from_millis(0)).unwrap();
            i.update_ip_addrs(|a| {
                a.push(IpCidr::new(addr(v6, last), if v6 { 64 } else { 24 }).unwrap())
                    .unwrap()
            })
            .unwrap();
            i
        };
        let mut a = mk(&mut da, 1);
        let mut b = mk(&mut db, 2);
        let mut sa = sockets(&limits(1, 1, 65535, 1, 8, 8192), &a);
        let mut sb = sockets(&limits(2, 1, 65535, 1, 8, 8192), &b);
        let srv = sb.add_tcp().unwrap();
        tune(sb.tcp_mut(), srv, |o| o.ack_delay = None);
        sb.tcp_mut().listen(srv, 80.into()).unwrap();
        let cli = sa.add_tcp().unwrap();
        tune(sa.tcp_mut(), cli, |o| o.ack_delay = None);
        sa.tcp_mut()
            .connect(
                cli,
                a.context(),
                IpEndpoint::new(addr(v6, 2), 80).into(),
                10000.into(),
            )
            .unwrap();
        let ua = sa.add_udp().unwrap();
        sa.udp_mut().bind(ua, 5000.into()).unwrap();
        let ub = sb.add_udp().unwrap();
        sb.udp_mut().bind(ub, 5001.into()).unwrap();
        let mut now = 0i64;
        let mut sink = vec![0u8; 65535];
        macro_rules! settle {
            () => {{
                for _ in 0..20 {
                    let t = Instant::from_millis(now);
                    a.poll(t, &mut da, &mut sa);
                    b.poll(t, &mut db, &mut sb);
                    while let Ok(1..) = sb.tcp_mut().recv_slice(srv, &mut sink) {}
                    if da.rx.borrow().is_empty() && db.rx.borrow().is_empty() {
                        break;
                    }
                }
            }};
        }
        for _ in 0..(if v6 { 60 } else { 3 }) {
            settle!();
            now += if v6 { 50 } else { 1 };
        }
        for _ in 0..2 {
            now += 1;
            sa.tcp_mut().send_slice(cli, &[7; 64]).unwrap();
            settle!();
        }
        now += 1;
        sa.tcp_mut().close(cli).unwrap();
        settle!();
        now += 1;
        sb.tcp_mut().close(srv).unwrap();
        settle!();
        now += 1;
        let to = UdpTo::from(IpEndpoint::new(addr(v6, 2), 5001));
        sa.udp_mut().send_slice(ua, &[9; 16], &to).unwrap();
        settle!();
        now += 1;
        let to = UdpTo::from(IpEndpoint::new(addr(v6, 2), 5999));
        sa.udp_mut().send_slice(ua, &[9; 16], &to).unwrap();
        settle!();
        let out = log.borrow().clone();
        out
    }
}

fn be16(b: &[u8], i: usize) -> u16 {
    u16::from_be_bytes([b[i], b[i + 1]])
}
fn be32(b: &[u8], i: usize) -> u32 {
    u32::from_be_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]])
}

fn transport(proto: u8, t: &[u8], side: usize, iss: &mut [Option<u32>; 2]) -> String {
    let mut s = String::new();
    if proto == 6 {
        let flags = t[13];
        let seq = be32(t, 4);
        let ack = be32(t, 8);
        if flags & 2 != 0 {
            iss[side] = Some(seq);
        }
        let rel =
            |x: u32, base: Option<u32>| base.map(|b| x.wrapping_sub(b) as i64).unwrap_or(x as i64);
        let names = [
            (0x02, "S"),
            (0x10, "."),
            (0x08, "P"),
            (0x01, "F"),
            (0x04, "R"),
        ];
        let fl: String = names
            .iter()
            .filter(|(b, _)| flags & b != 0)
            .map(|(_, n)| *n)
            .collect();
        let off = ((t[12] >> 4) as usize) * 4;
        let mut opts = Vec::new();
        let mut i = 20;
        while i < off {
            match t[i] {
                0 => {
                    opts.push("eol".to_string());
                    i += 1;
                }
                1 => {
                    opts.push("nop".to_string());
                    i += 1;
                }
                k => {
                    let l = t[i + 1] as usize;
                    let v = &t[i + 2..i + l];
                    opts.push(match k {
                        2 => format!("mss {}", be16(v, 0)),
                        3 => format!("ws {}", v[0]),
                        4 => "sackok".into(),
                        8 => "ts".into(),
                        _ => format!("opt{k}"),
                    });
                    i += l;
                }
            }
        }
        s += &format!(
            " TCP {}->{} [{fl}] seq {} ack {} win {} data {} opts {:?}",
            be16(t, 0),
            be16(t, 2),
            rel(seq, iss[side]),
            if flags & 0x10 != 0 {
                rel(ack, iss[1 - side])
            } else {
                0
            },
            be16(t, 14),
            t.len() - off,
            opts
        );
    } else if proto == 17 {
        s += &format!(
            " UDP {}->{} len {} sum {:#x}",
            be16(t, 0),
            be16(t, 2),
            be16(t, 4),
            be16(t, 6)
        );
    } else if proto == 1 {
        s += &format!(" ICMP type {} code {} quoted {}", t[0], t[1], t.len() - 8);
    }
    s
}

fn describe(frames: &[(char, Vec<u8>)]) -> Vec<String> {
    let mut iss = [None::<u32>; 2];
    let mut out = Vec::new();
    for (who, f) in frames {
        let side = if *who == 'a' { 0 } else { 1 };
        let kind = be16(f, 12);
        let mut s = format!(
            "{who}> {} {}",
            f.len(),
            if f[0] == 0xff { "bcast" } else { "ucast" }
        );
        if kind == 0x0806 {
            s += &format!(" ARP op {} {:?}->{:?}", be16(f, 20), &f[28..32], &f[38..42]);
        } else if kind == 0x0800 {
            let p = &f[14..];
            let ihl = ((p[0] & 15) as usize) * 4;
            s += &format!(
                " IPv4 tos {} len {} id {} flags {:#x} ttl {} proto {}",
                p[1],
                be16(p, 2),
                be16(p, 4),
                be16(p, 6) >> 13,
                p[8],
                p[9]
            );
            let t = &p[ihl..be16(p, 2) as usize];
            s += &transport(p[9], t, side, &mut iss);
        } else if kind == 0x86dd {
            let p = &f[14..];
            let end = 40 + be16(p, 4) as usize;
            s += &format!(
                " IPv6 {:x}->{:x} next {} hop {} plen {}",
                u128::from_be_bytes(p[8..24].try_into().unwrap()),
                u128::from_be_bytes(p[24..40].try_into().unwrap()),
                p[6],
                p[7],
                be16(p, 4)
            );
            let t = &p[40..end];
            if p[6] == 58 {
                s += &format!(" ICMPv6 type {} code {}", t[0], t[1]);
                if (135..=136).contains(&t[0]) {
                    s += &format!(
                        " flags {:#x} target {:x}",
                        t[4],
                        u128::from_be_bytes(t[8..24].try_into().unwrap())
                    );
                }
                let fixed = match t[0] {
                    133 => 8,
                    134 => 16,
                    _ => 24,
                };
                let mut i = if (133..=137).contains(&t[0]) {
                    fixed
                } else {
                    t.len()
                };
                while i + 2 <= t.len() {
                    s += &format!(" opt{}:{:?}", t[i], &t[i + 2..i + 8 * t[i + 1] as usize]);
                    i += 8 * (t[i + 1] as usize).max(1);
                }
            } else {
                s += &transport(p[6], t, side, &mut iss);
            }
        }
        out.push(s);
    }
    out
}

fn main() {
    // A `Net` sends the very frames the interface and the set's own calls do.
    assert!(
        ours::run(false) == raw::run(false),
        "IPv4 frames of Net and raw"
    );
    assert!(
        ours::run(true) == raw::run(true),
        "IPv6 frames of Net and raw"
    );
    for (name, frames) in [
        ("smoltcp", smol::run()),
        ("fictionet", ours::run(false)),
        ("fictionet IPv6", ours::run(true)),
    ] {
        println!("== {name}");
        for l in describe(&frames) {
            println!("  {l}");
        }
    }
}

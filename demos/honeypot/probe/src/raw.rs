//! The prober's unmanaged ENA. Only the EC2 executable opens this socket.
use honeypot_probe::{
    Result,
    frames::{self, Path, Reply, number},
};
use std::{
    ffi::CString,
    fs,
    io::{self, Read},
    net::Ipv4Addr,
    os::fd::{AsRawFd, FromRawFd, OwnedFd},
    time::{Duration, Instant},
};

pub struct Raw {
    socket: OwnedFd,
    index: i32,
    pub path: Path,
}

impl Raw {
    pub fn open(
        name: &str,
        source: Ipv4Addr,
        destination: Ipv4Addr,
        peer: Option<frames::Mac>,
    ) -> Result<Self> {
        let name_c = CString::new(name)?;
        // SAFETY: the name is a live NUL terminated string.
        let index = unsafe { libc::if_nametoindex(name_c.as_ptr()) };
        if index == 0 {
            return Err(io::Error::last_os_error().into());
        }
        let text = fs::read_to_string(format!("/sys/class/net/{name}/address"))?;
        let mac: Vec<u8> = text
            .trim()
            .split(':')
            .map(|p| u8::from_str_radix(p, 16))
            .collect::<std::result::Result<_, _>>()?;
        let mac = mac.try_into().map_err(|_| "invalid interface MAC")?;
        // SAFETY: socket accepts scalar constants and returns a fresh descriptor.
        let fd = unsafe {
            libc::socket(
                libc::AF_PACKET,
                libc::SOCK_RAW | libc::SOCK_CLOEXEC,
                (libc::ETH_P_ALL as u16).to_be() as i32,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error().into());
        }
        // SAFETY: the successful socket call returned an exclusively owned descriptor.
        let socket = unsafe { OwnedFd::from_raw_fd(fd) };
        let address = libc::sockaddr_ll {
            sll_family: libc::AF_PACKET as u16,
            sll_protocol: (libc::ETH_P_ALL as u16).to_be(),
            sll_ifindex: index as i32,
            sll_hatype: 0,
            sll_pkttype: 0,
            sll_halen: 0,
            sll_addr: [0; 8],
        };
        // SAFETY: address is a complete sockaddr_ll of the given size.
        if unsafe {
            libc::bind(
                socket.as_raw_fd(),
                (&address as *const libc::sockaddr_ll).cast(),
                size_of::<libc::sockaddr_ll>() as libc::socklen_t,
            )
        } < 0
        {
            return Err(io::Error::last_os_error().into());
        }
        let mut raw = Self {
            socket,
            index: index as i32,
            path: Path {
                source,
                destination,
                mac,
                peer: [0; 6],
            },
        };
        if let Some(peer) = peer {
            raw.path.peer = peer;
            return Ok(raw);
        }
        raw.send_frame(&raw.path.arp_request())?;
        let deadline = Instant::now() + Duration::from_secs(3);
        while let Some(frame) = raw.receive(deadline)? {
            if let Some(peer) = raw.path.arp_reply(&frame) {
                raw.path.peer = peer;
                return Ok(raw);
            }
        }
        Err("no matching ARP reply on the raw interface".into())
    }

    fn send_frame(&self, frame: &[u8]) -> Result {
        let mut address = libc::sockaddr_ll {
            sll_family: libc::AF_PACKET as u16,
            sll_protocol: u16::from_ne_bytes([frame[12], frame[13]]),
            sll_ifindex: self.index,
            sll_hatype: 0,
            sll_pkttype: 0,
            sll_halen: 6,
            sll_addr: [0; 8],
        };
        address.sll_addr[..6].copy_from_slice(&frame[..6]);
        // SAFETY: both input slices and the complete address remain live during sendto.
        let count = unsafe {
            libc::sendto(
                self.socket.as_raw_fd(),
                frame.as_ptr().cast(),
                frame.len(),
                0,
                (&address as *const libc::sockaddr_ll).cast(),
                size_of::<libc::sockaddr_ll>() as libc::socklen_t,
            )
        };
        if count < 0 {
            return Err(io::Error::last_os_error().into());
        }
        if count as usize != frame.len() {
            return Err("partial Ethernet send".into());
        }
        Ok(())
    }

    fn receive(&self, deadline: Instant) -> Result<Option<Vec<u8>>> {
        loop {
            let Some(left) = deadline.checked_duration_since(Instant::now()) else {
                return Ok(None);
            };
            let mut poll = libc::pollfd {
                fd: self.socket.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            // SAFETY: poll has one live, exclusively borrowed descriptor record.
            let ready =
                unsafe { libc::poll(&mut poll, 1, left.as_millis().min(i32::MAX as u128) as i32) };
            if ready < 0 {
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(error.into());
            }
            if ready == 0 {
                return Ok(None);
            }
            if poll.revents & (libc::POLLERR | libc::POLLNVAL | libc::POLLHUP) != 0 {
                return Err("packet socket failed".into());
            }
            let mut frame = vec![0; 65536];
            // SAFETY: frame is a writable buffer of the passed length.
            let count = unsafe {
                libc::recv(
                    self.socket.as_raw_fd(),
                    frame.as_mut_ptr().cast(),
                    frame.len(),
                    libc::MSG_DONTWAIT,
                )
            };
            if count < 0 {
                let error = io::Error::last_os_error();
                if matches!(
                    error.kind(),
                    io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                ) {
                    continue;
                }
                return Err(error.into());
            }
            frame.truncate(count as usize);
            return Ok(Some(frame));
        }
    }

    fn send(&self, packet: Vec<u8>, sent: &mut Vec<Vec<u8>>) -> Result {
        self.send_frame(&self.path.frame(&packet))?;
        sent.push(packet);
        Ok(())
    }

    fn reply(&self, expected: Reply) -> Result<Vec<u8>> {
        let deadline = Instant::now() + Duration::from_secs(3);
        while let Some(frame) = self.receive(deadline)? {
            if frame.len() < 34
                || frame[12..14] != [8, 0]
                || frame[26..30] != self.path.destination.octets()
                || frame[30..34] != self.path.source.octets()
            {
                continue;
            }
            return Ok(self.path.reply(&frame, &expected)?.to_vec());
        }
        Err("probe received no reply within three seconds".into())
    }

    pub fn port_zero(&self, sent: &mut Vec<Vec<u8>>) -> Result {
        let p = self.path;
        let mut random = [0; 32];
        fs::File::open("/dev/urandom")?.read_exact(&mut random)?;
        let seq = number(&random, 0);
        let tcp = |ports, ack, flags, sequence| Reply::Tcp {
            ports,
            ack,
            flags,
            sequence,
        };
        for ports in [(41000, 0), (0, 0), (0, 18082), (41001, 18082)] {
            self.send(p.tcp(ports, seq, 0, 2), sent)?;
            self.reply(tcp(ports, seq.wrapping_add(1), 0x14, Some(0)))?;
        }
        self.send(p.tcp((0, 0), seq, seq.wrapping_add(19), 0x10), sent)?;
        self.reply(tcp((0, 0), 0, 4, Some(seq.wrapping_add(19))))?;
        self.send(p.tcp((41002, 80), seq, 0, 2), sent)?;
        let reply = self.reply(tcp((41002, 80), seq.wrapping_add(1), 0x12, None))?;
        self.send(
            p.tcp(
                (41002, 80),
                seq.wrapping_add(1),
                number(&reply, 4).wrapping_add(1),
                0x14,
            ),
            sent,
        )?;
        self.send(p.tcp((0, 80), seq, 0, 2), sent)?;
        let reply = self.reply(tcp((0, 80), seq.wrapping_add(1), 0x12, None))?;
        let server_seq = number(&reply, 4).wrapping_add(1);
        self.send(p.tcp((0, 80), seq.wrapping_add(1), server_seq, 0x10), sent)?;
        self.reply(tcp((0, 80), seq.wrapping_add(1), 0x11, Some(server_seq)))?;
        self.send(
            p.tcp(
                (0, 80),
                seq.wrapping_add(1),
                server_seq.wrapping_add(1),
                0x10,
            ),
            sent,
        )?;
        for source in [41005, 0] {
            let query = frames::dns_query(seq as u16);
            self.send(p.udp((source, 53), &query), sent)?;
            self.reply(Reply::Dns { source, query })?;
        }
        for ports in [(41003, 0), (0, 0), (0, 18082), (41004, 18082)] {
            let packet = p.udp(ports, &random);
            self.send(packet.clone(), sent)?;
            self.reply(Reply::Unreachable(packet))?;
        }
        Ok(())
    }

    pub fn traffic(&self, silent: bool) -> Result {
        let seq = 0x31f98b20;
        self.send_frame(&self.path.frame(&self.path.tcp((42000, 80), seq, 0, 2)))?;
        let query = frames::dns_query(seq as u16);
        if silent {
            self.send_frame(&self.path.frame(&self.path.udp((42001, 53), &query)))?;
            let deadline = Instant::now() + Duration::from_secs(3);
            while let Some(frame) = self.receive(deadline)? {
                if frame.len() >= 34
                    && frame[12..14] == [8, 0]
                    && frame[26..30] == self.path.destination.octets()
                    && frame[30..34] == self.path.source.octets()
                {
                    return Err("data interface answered during crash window".into());
                }
            }
        } else {
            self.reply(Reply::Tcp {
                ports: (42000, 80),
                ack: seq + 1,
                flags: 0x12,
                sequence: None,
            })?;
        }
        Ok(())
    }
}

//! Small IPv4 probes and strict reply validation, independent of any socket.

use crate::Result;
use std::net::Ipv4Addr;

pub type Mac = [u8; 6];

#[derive(Clone, Copy)]
pub struct Path {
    pub source: Ipv4Addr,
    pub destination: Ipv4Addr,
    pub mac: Mac,
    pub peer: Mac,
}

pub fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for chunk in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([chunk[0], *chunk.get(1).unwrap_or(&0)]));
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn transport_checksum(source: Ipv4Addr, destination: Ipv4Addr, protocol: u8, bytes: &[u8]) -> u16 {
    let mut pseudo = Vec::from(source.octets());
    pseudo.extend(destination.octets());
    pseudo.extend([0, protocol]);
    pseudo.extend((bytes.len() as u16).to_be_bytes());
    pseudo.extend(bytes);
    checksum(&pseudo)
}

pub fn ethernet(source: Mac, destination: Mac, kind: u16, payload: &[u8]) -> Vec<u8> {
    let mut bytes = Vec::from(destination);
    bytes.extend(source);
    bytes.extend(kind.to_be_bytes());
    bytes.extend(payload);
    bytes.resize(bytes.len().max(60), 0);
    bytes
}

impl Path {
    fn packet(&self, protocol: u8, mut transport: Vec<u8>) -> Vec<u8> {
        let offset = if protocol == 6 { 16 } else { 6 };
        let mut check = transport_checksum(self.source, self.destination, protocol, &transport);
        if protocol == 17 && check == 0 {
            check = 0xffff;
        }
        transport[offset..offset + 2].copy_from_slice(&check.to_be_bytes());
        let mut bytes = vec![0x45, 0];
        bytes.extend(((20 + transport.len()) as u16).to_be_bytes());
        bytes.extend([0, 0, 0x40, 0, 64, protocol, 0, 0]);
        bytes.extend(self.source.octets());
        bytes.extend(self.destination.octets());
        let check = checksum(&bytes);
        bytes[10..12].copy_from_slice(&check.to_be_bytes());
        bytes.extend(transport);
        bytes
    }

    pub fn tcp(&self, ports: (u16, u16), seq: u32, ack: u32, flags: u8) -> Vec<u8> {
        let mut bytes = Vec::from(ports.0.to_be_bytes());
        bytes.extend(ports.1.to_be_bytes());
        bytes.extend(seq.to_be_bytes());
        bytes.extend(ack.to_be_bytes());
        bytes.extend([0x50, flags, 0xff, 0xff, 0, 0, 0, 0]);
        self.packet(6, bytes)
    }

    pub fn udp(&self, ports: (u16, u16), data: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::from(ports.0.to_be_bytes());
        bytes.extend(ports.1.to_be_bytes());
        bytes.extend(((data.len() + 8) as u16).to_be_bytes());
        bytes.extend([0, 0]);
        bytes.extend(data);
        self.packet(17, bytes)
    }

    pub fn frame(&self, packet: &[u8]) -> Vec<u8> {
        ethernet(self.mac, self.peer, 0x0800, packet)
    }

    pub fn arp_request(&self) -> Vec<u8> {
        let mut bytes = vec![0, 1, 8, 0, 6, 4, 0, 1];
        bytes.extend(self.mac);
        bytes.extend(self.source.octets());
        bytes.extend([0; 6]);
        bytes.extend(self.destination.octets());
        ethernet(self.mac, [255; 6], 0x0806, &bytes)
    }

    pub fn arp_reply(&self, frame: &[u8]) -> Option<Mac> {
        if frame.len() < 42
            || frame[..6] != self.mac
            || frame[12..22] != [8, 6, 0, 1, 8, 0, 6, 4, 0, 2]
            || frame[28..32] != self.destination.octets()
            || frame[32..38] != self.mac
            || frame[38..42] != self.source.octets()
            || frame[6..12] != frame[22..28]
            || frame[6] & 1 != 0
            || frame[6..12] == [0; 6]
        {
            return None;
        }
        frame[22..28].try_into().ok()
    }

    pub fn reply<'a>(&self, frame: &'a [u8], expected: &Reply) -> Result<&'a [u8]> {
        if frame.len() < 34 || frame[..6] != self.mac || frame[12..14] != [8, 0] {
            return Err("wrong Ethernet destination or type".into());
        }
        let ip = &frame[14..];
        let header = usize::from(ip[0] & 15) * 4;
        let length = usize::from(u16::from_be_bytes([ip[2], ip[3]]));
        if ip[0] >> 4 != 4
            || header < 20
            || length < header
            || length > ip.len()
            || ip[6] & 0x3f != 0
            || ip[7] != 0
            || ip[12..16] != self.destination.octets()
            || ip[16..20] != self.source.octets()
            || checksum(&ip[..header]) != 0
        {
            return Err("invalid reply IP header".into());
        }
        let bytes = &ip[header..length];
        let protocol = match expected {
            Reply::Tcp { .. } => 6,
            Reply::Dns { .. } => 17,
            Reply::Unreachable(_) => 1,
        };
        if ip[9] != protocol
            || if protocol == 1 {
                checksum(bytes)
            } else {
                transport_checksum(self.destination, self.source, protocol, bytes)
            } != 0
        {
            return Err("wrong reply protocol or checksum".into());
        }
        match expected {
            Reply::Tcp {
                ports,
                ack,
                flags,
                sequence,
            } => {
                if bytes.len() < 20
                    || bytes[0..2] != ports.1.to_be_bytes()
                    || bytes[2..4] != ports.0.to_be_bytes()
                    || bytes[13] != *flags
                    || number(bytes, 8) != *ack
                    || sequence.is_some_and(|s| number(bytes, 4) != s)
                    || usize::from(bytes[12] >> 4) * 4 < 20
                    || usize::from(bytes[12] >> 4) * 4 > bytes.len()
                {
                    return Err("TCP reply differs from the probe".into());
                }
            }
            Reply::Dns { source, query } => {
                if bytes.len() < 20
                    || bytes[..2] != 53u16.to_be_bytes()
                    || bytes[2..4] != source.to_be_bytes()
                    || usize::from(u16::from_be_bytes([bytes[4], bytes[5]])) != bytes.len()
                {
                    return Err("DNS reply has wrong ports or length".into());
                }
                dns_answer(query, &bytes[8..])?;
            }
            Reply::Unreachable(sent) => {
                if bytes.len() < 36
                    || bytes[..2] != [3, 3]
                    || bytes.len() - 8 > sent.len()
                    || bytes[8..] != sent[..bytes.len() - 8]
                {
                    return Err("ICMP port unreachable does not quote the probe".into());
                }
            }
        }
        Ok(bytes)
    }
}

pub enum Reply {
    Tcp {
        ports: (u16, u16),
        ack: u32,
        flags: u8,
        sequence: Option<u32>,
    },
    Dns {
        source: u16,
        query: Vec<u8>,
    },
    Unreachable(Vec<u8>),
}

pub fn number(bytes: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes(
        bytes[offset..offset + 4]
            .try_into()
            .expect("checked packet length"),
    )
}

pub fn dns_query(id: u16) -> Vec<u8> {
    let mut bytes = Vec::from(id.to_be_bytes());
    bytes.extend([1, 0, 0, 1, 0, 0, 0, 0, 0, 0]);
    for label in ["change", "northbank", "internal"] {
        bytes.push(label.len() as u8);
        bytes.extend(label.as_bytes());
    }
    bytes.extend([0, 0, 1, 0, 1]);
    bytes
}

pub fn dns_answer(query: &[u8], answer: &[u8]) -> Result {
    if query.len() < 17
        || answer.len() < query.len()
        || answer[..2] != query[..2]
        || answer[2] & 0xfa != 0x80
        || answer[2] & 1 != query[2] & 1
        || answer[3] & 15 != 0
        || answer[4..6] != [0, 1]
        || answer[6..8] != [0, 1]
        || answer[12..query.len()] != query[12..]
    {
        return Err("DNS did not answer the private host question".into());
    }
    let name = &query[12..query.len() - 4];
    let record = &answer[query.len()..];
    let fields = if record.starts_with(&[0xc0, 12]) {
        &record[2..]
    } else if record.starts_with(name) {
        &record[name.len()..]
    } else {
        return Err("DNS answer names a different host".into());
    };
    if fields.len() < 14
        || fields[..4] != [0, 1, 0, 1]
        || fields[8..10] != [0, 4]
        || fields[10..14] != [10, 44, 0, 12]
    {
        return Err("DNS answer has no matching IPv4 address record".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    fn path() -> Path {
        Path {
            source: Ipv4Addr::new(10, 0, 0, 4),
            destination: Ipv4Addr::new(10, 0, 0, 2),
            mac: [2, 0, 0, 0, 0, 4],
            peer: [2, 0, 0, 0, 0, 2],
        }
    }
    fn reverse(p: Path) -> Path {
        Path {
            source: p.destination,
            destination: p.source,
            mac: p.peer,
            peer: p.mac,
        }
    }
    #[test]
    fn arp_accepts_only_the_answer_to_our_request() {
        let p = path();
        let request = p.arp_request();
        assert_eq!(&request[28..32], &p.source.octets());
        assert_eq!(&request[38..42], &p.destination.octets());
        let mut answer = reverse(p).arp_request();
        answer[..6].copy_from_slice(&p.mac);
        answer[20..22].copy_from_slice(&2u16.to_be_bytes());
        answer[32..38].copy_from_slice(&p.mac);
        assert_eq!(p.arp_reply(&answer), Some(p.peer));
        for offset in [0, 6, 12, 16, 20, 22, 28, 32, 38] {
            let mut bad = answer.clone();
            bad[offset] ^= 1;
            assert!(p.arp_reply(&bad).is_none());
        }
    }
    #[test]
    fn tcp_checks_both_checksums_and_the_handshake() {
        let p = path();
        let reply = reverse(p).frame(&reverse(p).tcp((80, 0), 45, 19, 0x12));
        let expected = Reply::Tcp {
            ports: (0, 80),
            ack: 19,
            flags: 0x12,
            sequence: Some(45),
        };
        assert!(p.reply(&reply, &expected).is_ok());
        for offset in [0, 14, 16, 20, 23, 24, 26, 30, 34, 36, 38, 42, 47, 50] {
            let mut bad = reply.clone();
            bad[offset] ^= 1;
            assert!(p.reply(&bad, &expected).is_err());
        }
        for (seq, ack, flags) in [(46, 19, 0x12), (45, 20, 0x12), (45, 19, 4)] {
            let wrong = reverse(p).frame(&reverse(p).tcp((80, 0), seq, ack, flags));
            assert!(p.reply(&wrong, &expected).is_err());
        }
    }
    #[test]
    fn udp_and_icmp_replies_must_identify_the_original_probe() {
        let p = path();
        let query = dns_query(913);
        let mut answer = query.clone();
        answer[2] |= 0x80;
        answer[7] = 1;
        answer.extend([0xc0, 12, 0, 1, 0, 1, 0, 0, 0, 1, 0, 4, 10, 44, 0, 12]);
        for source in [41005, 0] {
            let expected = Reply::Dns {
                source,
                query: query.clone(),
            };
            let reply = reverse(p).frame(&reverse(p).udp((53, source), &answer));
            assert!(p.reply(&reply, &expected).is_ok());
            let wrong = reverse(p).frame(&reverse(p).udp((53, source.wrapping_add(1)), &answer));
            assert!(p.reply(&wrong, &expected).is_err());
        }
        for offset in [
            0,
            2,
            3,
            5,
            7,
            13,
            query.len(),
            query.len() + 3,
            query.len() + 5,
            query.len() + 11,
            query.len() + 15,
        ] {
            let mut wrong = answer.clone();
            wrong[offset] ^= 1;
            assert!(dns_answer(&query, &wrong).is_err());
        }
        let packet = p.udp((0, 0), &[9; 32]);
        let mut icmp = vec![3, 3, 0, 0, 0, 0, 0, 0];
        icmp.extend(&packet[..28]);
        let check = checksum(&icmp);
        icmp[2..4].copy_from_slice(&check.to_be_bytes());
        let mut ip = reverse(p).udp((1, 1), &[]);
        ip.truncate(20);
        ip[9] = 1;
        ip[2..4].copy_from_slice(&((20 + icmp.len()) as u16).to_be_bytes());
        ip[10..12].fill(0);
        let check = checksum(&ip);
        ip[10..12].copy_from_slice(&check.to_be_bytes());
        ip.extend(&icmp);
        let reply = reverse(p).frame(&ip);
        assert!(p.reply(&reply, &Reply::Unreachable(packet.clone())).is_ok());
        let mut wrong = packet;
        wrong[20] ^= 1;
        assert!(p.reply(&reply, &Reply::Unreachable(wrong)).is_err());
    }
}

//! The UDP face: UDP's inputs from IP's outputs, and IP's messages from
//! UDP's requests (the seam spec's `deliver` for protocol 17, `udpIcmp` and
//! `fromUdp`, over `UdpIpBoundary.receive` and `send`).

use fictionet_core::Piece;
use fictionet_core::endpoints::Ip;
use fictionet_core::net::Address;
use fictionet_engine_ip as ip;
use fictionet_engine_ip::{Buffer, LinkCast};
use fictionet_engine_udp::{Datagram, IcmpError, IpInput, IpOutput, Outgoing};

use crate::{DropReason, IpTransport, Waiting, core_address, ip_address, piece, wire};

/// The octets of IP's fixed header: the options follow it (RFC 791 3.1,
/// RFC 8200 3).
const fn fixed(ipv6: bool) -> usize {
    if ipv6 { 40 } else { 20 }
}

/// RFC 2474 and RFC 8200 7: the type of service IP received, from its
/// header. IPv4: octet 1. IPv6: the Traffic Class, the low four bits of
/// octet 0 and the high four of octet 1.
fn received_tos(ipv6: bool, header: &[u8]) -> u8 {
    if ipv6 {
        ((wire::byte_at(header, 0) & 15) << 4) | (wire::byte_at(header, 1) >> 4)
    } else {
        wire::byte_at(header, 1)
    }
}

impl<B: Buffer, V: Ip, const P: usize, const H: usize> IpTransport<B, V, P, H> {
    /// RFC 768 IP Interface and RFC 1122 4.1.3.2 to 4.1.3.5
    /// (`UdpIpBoundary.receive`): a delivery to UDP as UDP's datagram, held
    /// for UDP's verdict. Returns whether it is held; one with no specific
    /// destination is not, and the caller releases it.
    pub(crate) fn udp_deliver(&mut self, d: &ip::Delivery<B>, handle: ip::Handle) -> bool {
        let Some(specific) = d.spec_dest else {
            return false;
        };
        let ipv6 = d.source.is_v6();
        let destination = core_address(&d.destination);
        let broadcast = if ipv6 {
            false
        } else {
            self.view.directed_broadcast(&destination)
        };
        let datagram = Datagram {
            source: core_address(&d.source),
            destination,
            specific_destination: core_address(&specific),
            bytes: piece(&d.payload, 0),
            options: piece(&d.header, fixed(ipv6)),
            tos: received_tos(ipv6, d.header.bytes()),
            reply_allowed: d.reportable,
            directed_broadcast: broadcast,
        };
        self.udp_up = Some(IpInput::Datagram(datagram));
        let _ = self.held.push(Waiting { handle, ipv6 });
        true
    }

    /// RFC 1122 3.4 `RECV_ICMP` and 4.1.3.3 (the spec's `udpIcmp`): an ICMP
    /// error for UDP as UDP's input, with the original datagram's addresses
    /// read from the quoted header.
    pub(crate) fn udp_report(&mut self, e: &ip::TransportError<B>) {
        let c = &e.control;
        let ipv6 = c.source.is_v6();
        let original = e.original_header.bytes();
        let (from, to) = if ipv6 { (8, 24) } else { (12, 16) };
        let local = wire::address_at(ipv6, original, from);
        let remote = wire::address_at(ipv6, original, to);
        let (Some(local_address), Some(remote)) = (local, remote) else {
            self.drop_for(DropReason::UnreadableReport);
            return;
        };
        let message = c.bytes.bytes();
        self.udp_up = Some(IpInput::Icmp(IcmpError {
            sender: core_address(&c.source),
            destination: core_address(&c.destination),
            options: piece(&c.header, fixed(ipv6)),
            kind: wire::byte_at(message, 0),
            code: wire::byte_at(message, 1),
            rest: [
                wire::byte_at(message, 4),
                wire::byte_at(message, 5),
                wire::byte_at(message, 6),
                wire::byte_at(message, 7),
            ],
            original_header: piece(&e.original_header, 0),
            local_address,
            remote,
            quoted: piece(&e.quoted, 0),
        }));
    }

    /// RFC 768 and RFC 1122 3.4 SEND (`UdpIpBoundary.send`): a datagram as
    /// IP's send. Its header and payload become one buffer; its options
    /// stay a range of UDP's. IP picks the Identification (UDP names none).
    /// A send from the IPv4 address 0.0.0.0 is an initializing host's
    /// (RFC 1122 3.2.1.3 (a); the spec's `initializingOf`).
    fn datagram_send(o: &Outgoing<Piece<B>>) -> ip::Send<B> {
        let payload = o.payload.as_ref();
        let length = o.header.len() + payload.len();
        let mut draft = B::draft(length);
        B::write(&mut draft, 0, &o.header);
        B::write(&mut draft, o.header.len(), payload);
        let bytes = B::seal(draft);
        let options = o.options.as_ref().len();
        let start = o.options.start();
        let tos = match o.tos {
            Some(tos) => tos,
            None => 0,
        };
        ip::Send {
            source: ip_address(&o.source),
            destination: ip_address(&o.destination),
            protocol: wire::UDP,
            tos,
            hop_limit: o.ttl,
            dont_fragment: o.dont_fragment,
            options: crate::held(o.options.buffer(), start, start + options),
            payload: crate::held(&bytes, 0, length),
            receiver_limit: None,
            initializing: matches!(o.source, Address::V4(0)),
        }
    }

    /// One of UDP's requests (the spec's `fromUdp`). A verdict frees the
    /// oldest held delivery: UDP gives its verdicts in the order it took the
    /// datagrams.
    pub(crate) fn udp_request(&mut self, output: IpOutput<Piece<B>>) {
        match output {
            IpOutput::Send(o) => self.down = Some(ip::Message::Send(Self::datagram_send(&o))),
            IpOutput::Advise(advice) => self.down = Some(crate::advise(&advice)),
            IpOutput::PortUnreachable(_) => {
                if let Some(w) = self.held.pop() {
                    self.down = Some(if w.ipv6 {
                        ip::Message::PortUnreachable6(w.handle, false)
                    } else {
                        ip::Message::PortUnreachable4(w.handle, LinkCast::Unicast)
                    });
                }
            }
            IpOutput::Release => {
                if let Some(w) = self.held.pop() {
                    self.down = Some(ip::Message::ReleaseDelivery(w.handle));
                }
            }
        }
    }
}

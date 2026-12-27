//! Connected UDP forwarding without putting the datagram in a socket queue.

use fictionet_core::Address;
use fictionet_core::layer::{
    Arrival, Header, Holds, Layer, Learns, PairRefusal, Pulled, Sending, Takes, Told,
};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, DfMode, Errored, LinkCast,
    PortUnreachable, SendRefusal, Specific, TooBig, Up, Upward,
};
use fictionet_proto_udp::datagram::{self, Checksum};

use crate::{HEADER, ToIp, udp_addresses};

const UDP: u8 = 17;
const HEADER_OCTETS: u32 = HEADER as u32;
const MAX_PAYLOAD: u32 = u16::MAX as u32 - HEADER_OCTETS;
type Record<'a> = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;
type Refusal<'a> = PortUnreachable<Datagram<&'a [u8]>>;

const fn endpoints(source: Address, destination: Address) -> Option<DatagramEndpoints> {
    match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => Some(DatagramEndpoints::V4 {
            source: u32::from_be_bytes(source),
            destination: u32::from_be_bytes(destination),
        }),
        (Address::V6(source), Address::V6(destination)) => Some(DatagramEndpoints::V6 {
            source: u128::from_be_bytes(source),
            destination: u128::from_be_bytes(destination),
        }),
        _ => None,
    }
}

/// One endpoint on the outer UDP service.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Peer {
    /// The carrying service address.
    pub address: Address,
    /// The UDP port.
    pub port: u16,
}

/// A dedicated UDP binding with its own pair of logical endpoints.
pub struct ConnectedUdp {
    local: Peer,
    remote: Peer,
    inner_source: Address,
    inner_destination: Address,
    protocol: u8,
    outer_limit: u32,
    outer_lesson: Option<TooBig>,
}

const fn unicast(address: Address) -> bool {
    match address {
        Address::V4(bytes) => {
            let addr = u32::from_be_bytes(bytes);
            addr != 0 && addr != u32::MAX && (addr >> 28) != 14
        }
        Address::V6(bytes) => u128::from_be_bytes(bytes) != 0 && bytes[0] != 0xff,
    }
}

impl ConnectedUdp {
    /// Binds the two UDP endpoints to the logical pair for the forwarded protocol.
    /// The outer bound includes the UDP header.
    #[must_use]
    pub const fn new(
        local: Peer,
        remote: Peer,
        inner_source: Address,
        inner_destination: Address,
        protocol: u8,
        outer_limit: u32,
    ) -> Option<Self> {
        if (local.port == 0 || remote.port == 0)
            || !(unicast(local.address)
                && unicast(remote.address)
                && unicast(inner_source)
                && unicast(inner_destination))
            || udp_addresses(&local.address, &remote.address).is_none()
            || udp_addresses(&inner_source, &inner_destination).is_none()
            || outer_limit < HEADER_OCTETS
        {
            return None;
        }
        Some(Self {
            local,
            remote,
            inner_source,
            inner_destination,
            protocol,
            outer_limit,
            outer_lesson: None,
        })
    }

    /// Applies a new bound supplied by the outer service in UDP datagram bytes.
    pub const fn apply_outer_limit(&mut self, outer_limit: u32) {
        self.outer_limit = outer_limit;
    }

    fn path_error(&mut self, error: Errored<&[u8]>) {
        let (source, destination) = error.quoted_endpoints.addresses();
        if source != self.local.address
            || destination != self.remote.address
            || error.control_endpoints.addresses().1 != self.local.address
        {
            return;
        }
        let quoted = error.quoted();
        if quoted.len() < 4 {
            return;
        }
        if u16::from_be_bytes([quoted[0], quoted[1]]) != self.local.port
            || u16::from_be_bytes([quoted[2], quoted[3]]) != self.remote.port
        {
            return;
        }
        if let Some(limit) = error.transport_limit() {
            self.outer_limit = self.outer_limit.min(limit);
        }
        self.outer_lesson = error.too_big();
    }

    /// Validates a datagram from the peer and lends its payload to the inner transport.
    #[must_use]
    pub fn receive<'a>(&self, incoming: Datagram<&'a [u8]>) -> Option<Datagram<&'a [u8]>> {
        let (source, destination) = incoming.endpoints.addresses();
        if source != self.remote.address
            || destination != self.local.address
            || !matches!(incoming.delivery, DatagramDelivery::Unicast)
            || !matches!(incoming.source_class, DatagramSource::Unicast)
        {
            return None;
        }
        let Some(addresses) = udp_addresses(&self.remote.address, &self.local.address) else {
            return None;
        };
        let Ok(received) = datagram::read(incoming.datagram()) else {
            return None;
        };
        if received.header.source.get() != self.remote.port
            || received.header.destination.get() != self.local.port
            || !datagram::verify(&addresses, received.octets)
        {
            return None;
        }
        let Some(endpoints) = endpoints(self.inner_destination, self.inner_source) else {
            return None;
        };
        Some(Datagram {
            packet: received.data,
            start: 0,
            end: received.data.len() as u32,
            endpoints,
            traffic_class: incoming.traffic_class,
            delivery: DatagramDelivery::Unicast,
            source_class: DatagramSource::Unicast,
            specific: Specific::Destination,
            link: LinkCast::Unicast,
            reply_allowed: false,
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: incoming.from_outside,
            source_anycast: false,
        })
    }

    /// The UDP header in front of one forwarded datagram, without touching
    /// the datagram bytes.
    #[must_use]
    pub fn header_for(&self, request: &ToIp) -> Sending<ToIp, SendRefusal> {
        let ToIp {
            source,
            destination,
            ..
        } = *request;
        if request.protocol != self.protocol
            || source != self.inner_source
            || destination != self.inner_destination
            || request.initializing
            || request.receiver_limit.is_some()
            || matches!(request.hop_limit, Some(0))
            || (request.tos & 3) == 3
            || matches!(request.df_mode, DfMode::Dont)
        {
            return Sending::Never(SendRefusal::Arguments);
        }
        let max = inner_capacity(self.outer_limit);
        if self.outer_limit < HEADER_OCTETS || request.payload > max {
            return Sending::Never(SendRefusal::TooLarge(max));
        }
        Sending::Now(Header {
            len: HEADER,
            requested: ToIp {
                source: self.local.address,
                destination: self.remote.address,
                protocol: UDP,
                tos: request.tos,
                hop_limit: request.hop_limit,
                df_mode: DfMode::Do,
                options: (),
                payload: request.payload + HEADER_OCTETS,
                receiver_limit: None,
                initializing: false,
            },
            least: 0,
        })
    }

    /// Writes the UDP header into `out` for the forwarded datagram in
    /// `payload`. Returns false before any write if either slice has an
    /// incorrect length.
    pub fn write_header(&self, request: &ToIp, out: &mut [u8], payload: &[u8]) -> bool {
        if !matches!(self.header_for(request), Sending::Now(_))
            || out.len() != HEADER
            || payload.len() != request.payload as usize
        {
            return false;
        }
        let Some(addresses) = udp_addresses(&self.local.address, &self.remote.address) else {
            return false;
        };
        datagram::write_header(
            &addresses,
            self.local.port,
            self.remote.port,
            Checksum::Computed,
            out,
            payload,
        )
    }
}

/// Removes the UDP header from a carrying service limit expressed in UDP datagram bytes.
const fn inner_capacity(outer: u32) -> u32 {
    let capacity = outer.saturating_sub(HEADER_OCTETS);
    if capacity < MAX_PAYLOAD {
        capacity
    } else {
        MAX_PAYLOAD
    }
}

impl Layer for ConnectedUdp {
    type Request = ToIp;
    type Requested = ToIp;
    type Unsendable = SendRefusal;

    fn header(&mut self, request: &ToIp) -> Sending<ToIp, SendRefusal> {
        self.header_for(request)
    }

    fn forward_refusal(&self, why: SendRefusal) -> SendRefusal {
        match why {
            SendRefusal::TooLarge(outer) => SendRefusal::TooLarge(inner_capacity(outer)),
            other => other,
        }
    }

    fn want(&mut self, _now: u64, _request: &ToIp) {}

    fn prepare(&mut self, _now: u64) -> Option<Header<ToIp>> {
        None
    }

    fn emit(&mut self, _now: u64, _out: &mut [u8]) {}

    fn unsent(&mut self, _now: u64, _why: SendRefusal) {}

    fn wrap(&mut self, _now: u64, request: &ToIp, out: &mut [u8]) {
        if out.len() >= HEADER {
            let (prefix, payload) = out.split_at_mut(HEADER);
            let _ = self.write_header(request, prefix, payload);
        }
    }

    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for ConnectedUdp {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl Learns for ConnectedUdp {
    type Lesson = TooBig;

    fn learned(&mut self) -> Option<TooBig> {
        self.outer_lesson.take()
    }
}

impl Told<TooBig> for ConnectedUdp {
    fn told(&mut self, _now: u64, _lesson: TooBig) {}
}

impl<'a> Takes<'a> for ConnectedUdp {
    type Below = Record<'a>;
    type Above = Record<'a>;
    type Refusal = PairRefusal<Record<'a>, Refusal<'a>>;
    type UpperRefusal = Refusal<'a>;

    fn arrive(&mut self, _now: u64, below: Self::Below) -> Arrival<Self::Above, Self::Refusal> {
        match below {
            Up::Upward(Upward::Transport { protocol: UDP, d }) => {
                if let Some(d) = self.receive(d) {
                    return Arrival::Up(Up::Upward(Upward::Transport {
                        protocol: self.protocol,
                        d,
                    }));
                }
            }
            Up::Upward(Upward::Error { protocol: UDP, e }) => self.path_error(e),
            _ => {}
        }
        Arrival::Done
    }

    fn refused(&mut self, _now: u64, _why: Self::UpperRefusal) {}

    fn held(&'a self) -> Option<Self::Above> {
        None
    }

    fn held_refused(&self, _why: Self::UpperRefusal) {}

    fn pull(&mut self, _now: u64) -> Pulled<Self::Above> {
        Pulled::Nothing
    }
}

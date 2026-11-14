//! The EtherNet/IP view of a device: list identity, list services,
//! sessions, and the CIP identity object over unconnected messages.
//!
//! [`EnipServer`] answers one TCP connection, on port 44818 by default:
//!
//! - ListIdentity, with the device's identity and the address the client
//!   reached it at. ListServices names the one communications service, and
//!   ListInterfaces lists none.
//! - RegisterSession hands out a session for protocol version 1, and
//!   UnRegisterSession closes the connection.
//! - SendRRData in that session carries a CIP request to the identity
//!   object (class 1, instance 1): Get_Attributes_All returns attributes 1
//!   to 7, and Get_Attribute_Single any of attributes 1 to 8.
//!
//! The identity's numbers come from the ODVA registry (vendor, device type,
//! product code), which a vendor profile fills in [`CipIdentity`]; its
//! product name and revision come from the device's
//! [`Identity`](super::identity::Identity), and its state from the
//! device's [`State`]: starting reads as self testing (1), running as
//! operational (3), stopped as standby (2) and faulted as a major
//! recoverable fault (4).
//!
//! Other objects answer path destination unknown, other services service
//! not supported, a packet in a session the server did not hand out
//! invalid session handle, and an unknown encapsulation command invalid
//! command. Connected messaging (Forward Open and SendUnitData) is not
//! served: Forward Open goes to the connection manager, which this view
//! does not have.

use std::convert::Infallible;
use std::net::SocketAddr;

use fictionet::stdlib::codec::{Frames, Wire};
use fictionet::stdlib::layer::{
    Admit, Chain, Decoded, Discard, Env, Framed, Framing, Layer, MessageCommand, MessageEvent,
    Owned, Top,
};
use fictionet::stdlib::network::ConnInfo;
use fictionet::stdlib::protocols::enip::{
    self, Command, Cpf, CpfItem, Identity, MAX_PRODUCT_NAME, MessageRequest, MessageResponse,
    PROTOCOL_VERSION, Packet, PathSegment, RegisterSession, SendData, encap_status, item, service,
    status,
};
use fictionet::stdlib::world::net::Host;

use super::identity::{Device, State};
use super::process::Shared;
use super::station::View;
use fictionet_buf::Audit;

/// The identity object's registry numbers and status word: what a vendor
/// profile sets for the model it plays.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CipIdentity {
    /// The ODVA vendor identifier.
    pub vendor_id: u16,
    /// The device type, such as 0x0e for a programmable logic controller.
    pub device_type: u16,
    /// The vendor's product code.
    pub product_code: u16,
    /// The serial number.
    pub serial_number: u32,
    /// The status word.
    pub status: u16,
}

/// The identity object's class.
const IDENTITY_CLASS: u16 = 1;

/// One connection's stack: encapsulation packets over the byte stream, and
/// the server on top.
pub type Stack = Chain<Framed<Frames<Packet>, Packet>, EnipServer>;

/// The stack for the connection `conn` to `device`.
pub fn stack(device: Shared<dyn Device>, cip: CipIdentity, conn: &ConnInfo) -> Stack {
    Chain::new(
        Framed::new(Frames::new()),
        EnipServer::new(device, cip, conn),
    )
}

/// The EtherNet/IP server for one connection. It answers each packet in
/// order and ends its side once the client's packets are over.
#[derive(Audit)]
pub struct EnipServer {
    #[audit(skip)]
    device: Shared<dyn Device>,
    #[audit(skip)]
    cip: CipIdentity,
    local: Option<SocketAddr>,
    handle: u32,
    session: Option<u32>,
    reply: Option<Owned<Packet>>,
    over: bool,
    end_sent: bool,
}

impl EnipServer {
    /// A server for `device` on the connection `conn`.
    pub fn new(device: Shared<dyn Device>, cip: CipIdentity, conn: &ConnInfo) -> EnipServer {
        // Any nonzero handle names the session; the connection's number
        // gives each connection its own.
        let handle = conn.id.map_or(1, |id| (id as u32).max(1));
        EnipServer {
            device,
            cip,
            local: conn.local,
            handle,
            session: None,
            reply: None,
            over: false,
            end_sent: false,
        }
    }

    /// The identity a ListIdentity reply carries.
    fn list_identity(&self) -> Identity {
        let device = self.device.lock();
        let identity = device.identity();
        let (socket_address, socket_port) = match self.local {
            Some(SocketAddr::V4(addr)) => (addr.ip().octets(), addr.port()),
            _ => ([0; 4], enip::PORT),
        };
        Identity {
            protocol_version: PROTOCOL_VERSION,
            socket_family: 2,
            socket_port,
            socket_address,
            vendor_id: self.cip.vendor_id,
            device_type: self.cip.device_type,
            product_code: self.cip.product_code,
            revision: [identity.firmware.major, identity.firmware.minor],
            status: self.cip.status,
            serial_number: self.cip.serial_number,
            product_name: product_name(&identity.product),
            state: state_code(device.state()),
        }
    }

    /// The reply to `packet`, or none.
    fn answer(&mut self, packet: &Packet) -> Option<Packet> {
        match packet.check() {
            Ok(()) => {}
            Err(enip::Error::TooLong) => {
                return Some(packet.reply(encap_status::INVALID_LENGTH, Vec::new()));
            }
            // A packet with options set is dropped without a reply.
            Err(_) => return None,
        }
        let ok = |data: Vec<u8>| Some(packet.reply(encap_status::SUCCESS, data));
        match packet.command {
            Command::Nop => None,
            Command::ListIdentity => {
                let identity = self.list_identity().to_bytes().ok()?;
                ok(cpf(vec![CpfItem {
                    type_id: item::LIST_IDENTITY_RESPONSE,
                    data: identity,
                }]))
            }
            Command::ListServices => ok(cpf(vec![CpfItem {
                type_id: item::LIST_SERVICES_RESPONSE,
                data: communications_service(),
            }])),
            Command::ListInterfaces => ok(cpf(Vec::new())),
            Command::RegisterSession => {
                let Ok(register) = RegisterSession::parse(&packet.data) else {
                    return Some(packet.reply(encap_status::INCORRECT_DATA, Vec::new()));
                };
                if register.protocol_version != PROTOCOL_VERSION {
                    let supported = RegisterSession {
                        protocol_version: PROTOCOL_VERSION,
                        options: 0,
                    };
                    return Some(packet.reply(
                        encap_status::UNSUPPORTED_PROTOCOL,
                        supported.to_bytes().ok()?,
                    ));
                }
                self.session = Some(self.handle);
                let mut reply = packet.reply(encap_status::SUCCESS, register.to_bytes().ok()?);
                reply.session_handle = self.handle;
                Some(reply)
            }
            Command::UnRegisterSession => {
                self.over = true;
                None
            }
            Command::SendRRData => {
                if self.session != Some(packet.session_handle) {
                    return Some(packet.reply(encap_status::INVALID_SESSION_HANDLE, Vec::new()));
                }
                match self.unconnected(&packet.data) {
                    Some(data) => ok(data),
                    None => Some(packet.reply(encap_status::INCORRECT_DATA, Vec::new())),
                }
            }
            // No connections are open, so connected data has no
            // destination.
            Command::SendUnitData => None,
            Command::Other(_) => Some(packet.reply(encap_status::INVALID_COMMAND, Vec::new())),
        }
    }

    /// The reply data to the SendRRData data `data`, or none when it is
    /// malformed.
    fn unconnected(&self, data: &[u8]) -> Option<Vec<u8>> {
        let send = SendData::parse(data).ok()?;
        let message = send
            .cpf
            .items
            .iter()
            .find(|i| i.type_id == item::UNCONNECTED_DATA)?;
        let request = MessageRequest::parse(&message.data).ok()?;
        let response = self.route(&request);
        let reply = SendData {
            interface_handle: send.interface_handle,
            timeout: 0,
            cpf: Cpf {
                items: vec![
                    CpfItem::null_address(),
                    CpfItem {
                        type_id: item::UNCONNECTED_DATA,
                        data: response.to_bytes().ok()?,
                    },
                ],
            },
        };
        reply.to_bytes().ok()
    }

    /// The message router: the identity object answers, and every other
    /// path is unknown.
    fn route(&self, request: &MessageRequest) -> MessageResponse {
        let respond = |status: u8, data: Vec<u8>| MessageResponse {
            service: request.service,
            status,
            additional_status: Vec::new(),
            data,
        };
        let (instance, attribute) = match request.path.as_slice() {
            [PathSegment::Class(IDENTITY_CLASS), PathSegment::Instance(i)] => (*i, None),
            [
                PathSegment::Class(IDENTITY_CLASS),
                PathSegment::Instance(i),
                PathSegment::Attribute(a),
            ] => (*i, Some(*a)),
            [PathSegment::Class(_), ..] => {
                return respond(status::PATH_DESTINATION_UNKNOWN, Vec::new());
            }
            _ => return respond(status::PATH_SEGMENT_ERROR, Vec::new()),
        };
        if instance != 1 {
            return respond(status::OBJECT_DOES_NOT_EXIST, Vec::new());
        }
        match (request.service, attribute) {
            (service::GET_ATTRIBUTES_ALL, None) => {
                let data = (1..=7).flat_map(|a| self.attribute(a)).flatten().collect();
                respond(status::SUCCESS, data)
            }
            (service::GET_ATTRIBUTE_SINGLE, Some(a)) => match self.attribute(a) {
                Some(data) => respond(status::SUCCESS, data),
                None => respond(status::ATTRIBUTE_NOT_SUPPORTED, Vec::new()),
            },
            (service::SET_ATTRIBUTE_SINGLE, Some(a)) => match self.attribute(a) {
                Some(_) => respond(status::ATTRIBUTE_NOT_SETTABLE, Vec::new()),
                None => respond(status::ATTRIBUTE_NOT_SUPPORTED, Vec::new()),
            },
            _ => respond(status::SERVICE_NOT_SUPPORTED, Vec::new()),
        }
    }

    /// The identity object's attribute `n`, encoded, if it has one.
    fn attribute(&self, n: u16) -> Option<Vec<u8>> {
        let device = self.device.lock();
        let identity = device.identity();
        Some(match n {
            1 => self.cip.vendor_id.to_le_bytes().to_vec(),
            2 => self.cip.device_type.to_le_bytes().to_vec(),
            3 => self.cip.product_code.to_le_bytes().to_vec(),
            4 => vec![identity.firmware.major, identity.firmware.minor],
            5 => self.cip.status.to_le_bytes().to_vec(),
            6 => self.cip.serial_number.to_le_bytes().to_vec(),
            7 => {
                let name = product_name(&identity.product);
                let mut out = vec![name.len() as u8];
                out.extend_from_slice(&name);
                out
            }
            8 => vec![state_code(device.state())],
            _ => return None,
        })
    }
}

/// The product name as the identity object holds it: at most 32 bytes.
fn product_name(product: &str) -> Vec<u8> {
    product.as_bytes()[..product.len().min(MAX_PRODUCT_NAME)].to_vec()
}

/// The identity object's state attribute for `state`.
fn state_code(state: State) -> u8 {
    match state {
        State::Starting => 1,
        State::Stopped => 2,
        State::Running => 3,
        State::Faulted => 4,
    }
}

/// The bytes of a common packet format holding `items`.
fn cpf(items: Vec<CpfItem>) -> Vec<u8> {
    // At most one item of fixed small size, which always writes.
    Cpf { items }.to_bytes().unwrap_or_default()
}

/// The ListServices item for the communications service: version 1, CIP
/// over TCP and class 0 and 1 over UDP (EtherNet/IP Volume 2, 2-4.6.3).
fn communications_service() -> Vec<u8> {
    let mut out = Vec::with_capacity(20);
    out.extend_from_slice(&1u16.to_le_bytes());
    out.extend_from_slice(&0x0120u16.to_le_bytes());
    let mut name = [0u8; 16];
    name[..14].copy_from_slice(b"Communications");
    out.extend_from_slice(&name);
    out
}

impl Layer for EnipServer {
    type Lower = Framing<Frames<Packet>, Packet>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        env: &mut Env<'_, Infallible>,
        event: MessageEvent<Decoded<Frames<Packet>>>,
    ) -> Result<Admit<MessageEvent<Decoded<Frames<Packet>>>>, Infallible> {
        if self.over {
            return Ok(Admit::Closed(event));
        }
        match event {
            MessageEvent::Message(Ok(packet)) => {
                if self.reply.is_some() {
                    return Ok(Admit::Blocked(MessageEvent::Message(Ok(packet))));
                }
                // A reply is no larger than the request's echo of the
                // header plus a few hundred bytes of identity or CIP data.
                let Some(charge) = env.budget().charge(REPLY_BOUND) else {
                    self.over = true;
                    return Ok(Admit::Closed(MessageEvent::Message(Ok(packet))));
                };
                let (packet, _held) = packet.into_parts();
                if let Some(reply) = self.answer(&packet) {
                    self.reply = Some(Owned::new(reply, charge));
                }
            }
            MessageEvent::Message(Err(_)) | MessageEvent::Ended => self.over = true,
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _env: &mut Env<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Infallible>,
    ) -> Option<MessageCommand<Owned<Packet>>> {
        if let Some(reply) = self.reply.take() {
            return Some(MessageCommand::Send(reply));
        }
        if self.over && !self.end_sent {
            self.end_sent = true;
            return Some(MessageCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }
}

/// The most bytes one reply holds: the header, a SendData envelope, and a
/// response whose data is at most the identity's attributes, or a
/// RegisterSession echo of the request's data.
const REPLY_BOUND: usize = enip::HEADER_LEN + 512;

/// The EtherNet/IP view of a device, on port 44818 unless the station
/// says otherwise.
#[derive(Clone)]
pub struct EnipView {
    device: Shared<dyn Device>,
    cip: CipIdentity,
}

impl EnipView {
    /// The view of `device`, with the registry numbers `cip`.
    pub fn new(device: Shared<dyn Device>, cip: CipIdentity) -> EnipView {
        EnipView { device, cip }
    }
}

impl View for EnipView {
    fn port(&self) -> u16 {
        enip::PORT
    }

    fn serve(self: Box<Self>, port: u16, host: Host) -> Host {
        let EnipView { device, cip } = *self;
        host.tcp_stack(port, Discard, move |conn| stack(device.clone(), cip, conn))
    }
}

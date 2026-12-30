//! A payload as the message the engine takes, read by `fictionet-proto-ssh`.
//!
//! That crate leaves the fields of an authentication method to its caller, so
//! they are read here (RFC 4252 sections 7 to 9).

use fictionet_engine_ssh::{
    AuthMethod, AuthRequest, ChanReq, ChanType, GlobalReq, KexInit, Msg, number,
};
use fictionet_proto_ssh::ssh::{self, Error, authentication};
use fictionet_proto_ssh::{ssh_connection as connection, ssh_transport as exchange};
use num_bigint::BigUint;

use super::buf::Buf;
use super::fields::Reader;

type Message = Msg<Buf, BigUint>;

/// The message in `payload`.
pub fn message(payload: &Buf) -> Result<Message, Error> {
    let octets = payload.as_ref();
    match octets.first() {
        Some(1..=6 | 20 | 21) => {
            ssh::Message::parse(octets).map(|(message, _)| transport(payload, message))
        }
        Some(30 | 31) => {
            exchange::Message::parse(octets).map(|(message, _)| exchanged(payload, message))
        }
        Some(50..=52) => {
            authentication::Message::parse(octets).map(|(message, _)| login(payload, message))
        }
        Some(80..=82 | 90..=100) => {
            connection::Message::parse(octets).map(|(message, _)| connected(payload, message))
        }
        Some(_) => Ok(unrecognized(payload)),
        None => Err(Error::Length),
    }
}

/// `payload` as a message that is not looked into.
pub fn unrecognized(payload: &Buf) -> Message {
    let octets = payload.as_ref();
    Msg::Unrecognized {
        number: octets[0],
        body: Buf::new(&octets[1..]),
    }
}

fn transport(payload: &Buf, message: ssh::Message) -> Message {
    let at = |span| payload.at(span);
    match message {
        ssh::Message::Disconnect(body) => Msg::Disconnect {
            reason: body.reason.code(),
            description: at(body.description),
            lang: at(body.language),
        },
        ssh::Message::Ignore(body) => Msg::Ignore {
            data: at(body.data),
        },
        ssh::Message::Unimplemented(body) => Msg::Unimplemented {
            sequence: body.sequence.get(),
        },
        ssh::Message::Debug(body) => Msg::Debug {
            always: body.always_display.is_true(),
            text: at(body.message),
            lang: at(body.language),
        },
        ssh::Message::ServiceRequest(body) => Msg::ServiceRequest {
            label: at(body.name),
        },
        ssh::Message::ServiceAccept(body) => Msg::ServiceAccept {
            label: at(body.name),
        },
        ssh::Message::KexInit(body) => Msg::Kexinit(Box::new(offer(payload, &body))),
        ssh::Message::NewKeys => Msg::Newkeys,
        ssh::Message::Other(..) => unrecognized(payload),
    }
}

fn offer(payload: &Buf, body: &ssh::KexInit) -> KexInit<Buf> {
    let names = |span| payload.names(span);
    KexInit {
        cookie: Buf::new(&body.cookie),
        kex: names(body.kex_algorithms),
        host_key: names(body.server_host_key_algorithms),
        enc_c2s: names(body.encryption_client_to_server),
        enc_s2c: names(body.encryption_server_to_client),
        mac_c2s: names(body.mac_client_to_server),
        mac_s2c: names(body.mac_server_to_client),
        comp_c2s: names(body.compression_client_to_server),
        comp_s2c: names(body.compression_server_to_client),
        lang_c2s: names(body.languages_client_to_server),
        lang_s2c: names(body.languages_server_to_client),
        first_kex_follows: body.first_kex_packet_follows.is_true(),
        reserved: body.reserved,
    }
}

fn exchanged(payload: &Buf, message: exchange::Message) -> Message {
    let integer = |span| BigUint::from_bytes_be(payload.at(span).as_ref());
    match message {
        exchange::Message::Init(body) => Msg::KexdhInit { e: integer(body.e) },
        exchange::Message::Reply(body) => Msg::KexdhReply {
            host_key: payload.at(body.host_key),
            f: integer(body.f),
            signature: payload.at(body.signature),
        },
    }
}

fn login(payload: &Buf, message: authentication::Message) -> Message {
    let at = |span| payload.at(span);
    match message {
        authentication::Message::Request(body) => {
            let (label, fields) = (at(body.method), at(body.data));
            let method = method(label.as_ref(), fields.as_ref());
            Msg::UserauthRequest(Box::new(AuthRequest {
                user: at(body.user),
                service: at(body.service),
                method: method.unwrap_or(AuthMethod::Other { label, fields }),
            }))
        }
        authentication::Message::Failure(body) => Msg::UserauthFailure {
            names: payload.names(body.methods),
            partial_success: body.partial.is_true(),
        },
        authentication::Message::Success => Msg::UserauthSuccess,
    }
}

/// The method `label`; `None` when it is another or its fields are not right.
fn method(label: &[u8], fields: &[u8]) -> Option<AuthMethod<Buf>> {
    let mut fields = Reader(fields);
    Some(match label {
        b"none" if fields.0.is_empty() => AuthMethod::None,
        b"publickey" => {
            let signed = fields.boolean()?;
            let alg = Buf::new(fields.string()?);
            if signed {
                AuthMethod::PublickeySigned {
                    alg,
                    key: Buf::new(fields.string()?),
                    sig: Buf::new(fields.last()?),
                }
            } else {
                AuthMethod::PublickeyQuery {
                    alg,
                    blob: Buf::new(fields.last()?),
                }
            }
        }
        b"password" => {
            if fields.boolean()? {
                AuthMethod::PasswordChange {
                    old: Buf::new(fields.string()?),
                    new: Buf::new(fields.last()?),
                }
            } else {
                AuthMethod::Password {
                    password: Buf::new(fields.last()?),
                }
            }
        }
        b"hostbased" => AuthMethod::Hostbased {
            alg: Buf::new(fields.string()?),
            key: Buf::new(fields.string()?),
            host: Buf::new(fields.string()?),
            client_user: Buf::new(fields.string()?),
            sig: Buf::new(fields.last()?),
        },
        _ => return None,
    })
}

fn connected(payload: &Buf, message: connection::Message) -> Message {
    use connection::Message as M;
    let at = |span| payload.at(span);
    match message {
        M::GlobalRequest(body) => Msg::GlobalRequest {
            want_reply: body.head.want_reply.is_true(),
            request: Box::new(global(payload, body.request)),
        },
        M::RequestSuccess(body) => Msg::RequestSuccess {
            data: at(body.data),
        },
        M::RequestFailure => Msg::RequestFailure,
        M::ChannelOpen(body) => Msg::ChannelOpen {
            sender: body.head.sender.get(),
            window: body.head.window.get(),
            max_packet: body.head.max_packet.get(),
            kind: Box::new(kind(payload, body.request)),
        },
        M::ChannelOpenConfirmation(body) => Msg::ChannelOpenConfirmation {
            recipient: body.recipient,
            sender: body.head.sender.get(),
            window: body.head.window.get(),
            max_packet: body.head.max_packet.get(),
            data: at(body.data),
        },
        M::ChannelOpenFailure(body) => Msg::ChannelOpenFailure {
            recipient: body.recipient,
            reason: body.reason,
            description: at(body.description),
            lang: at(body.language),
        },
        M::WindowAdjust(body) => Msg::ChannelWindowAdjust {
            recipient: body.recipient.get(),
            bytes: body.bytes_to_add.get(),
        },
        M::Data(body) => Msg::ChannelData {
            recipient: body.recipient,
            data: at(body.data),
        },
        M::ExtendedData(body) => Msg::ChannelExtendedData {
            recipient: body.recipient,
            code: body.kind,
            data: at(body.data),
        },
        M::ChannelRequest(body) => Msg::ChannelRequest {
            recipient: body.recipient,
            want_reply: body.request.head.want_reply.is_true(),
            request: Box::new(request(payload, body.request.request)),
        },
        M::Eof(body) => channel(number::CHANNEL_EOF, body.recipient.get()),
        M::Close(body) => channel(number::CHANNEL_CLOSE, body.recipient.get()),
        M::ChannelSuccess(body) => channel(number::CHANNEL_SUCCESS, body.recipient.get()),
        M::ChannelFailure(body) => channel(number::CHANNEL_FAILURE, body.recipient.get()),
    }
}

/// The messages that hold a channel's number alone.
const fn channel(number: u8, recipient: u32) -> Message {
    match number {
        number::CHANNEL_EOF => Msg::ChannelEof { recipient },
        number::CHANNEL_CLOSE => Msg::ChannelClose { recipient },
        number::CHANNEL_SUCCESS => Msg::ChannelSuccess { recipient },
        _ => Msg::ChannelFailure { recipient },
    }
}

fn global(payload: &Buf, request: connection::GlobalRequest) -> GlobalReq<Buf> {
    use connection::GlobalRequest as R;
    match request {
        R::TcpIpForward(body) => GlobalReq::TcpipForward {
            addr: payload.at(body.address),
            port: body.port,
        },
        R::CancelTcpIpForward(body) => GlobalReq::CancelTcpipForward {
            addr: payload.at(body.address),
            port: body.port,
        },
        R::Other { name, data } => GlobalReq::Other {
            label: payload.at(name),
            data: payload.at(data),
        },
    }
}

fn kind(payload: &Buf, kind: connection::OpenKind) -> ChanType<Buf> {
    use connection::OpenKind as K;
    let at = |span| payload.at(span);
    match kind {
        K::Session => ChanType::Session,
        K::DirectTcpIp(body) => ChanType::DirectTcpip {
            host: at(body.host),
            port: body.port,
            orig_addr: at(body.originator),
            orig_port: body.originator_port,
        },
        K::ForwardedTcpIp(body) => ChanType::ForwardedTcpip {
            conn_addr: at(body.host),
            conn_port: body.port,
            orig_addr: at(body.originator),
            orig_port: body.originator_port,
        },
        K::X11(body) => ChanType::X11 {
            addr: at(body.originator),
            port: body.originator_port,
        },
        K::Other { name, data } => ChanType::Other {
            label: at(name),
            data: at(data),
        },
    }
}

fn request(payload: &Buf, request: connection::SessionRequest) -> ChanReq<Buf> {
    use connection::SessionRequest as R;
    let at = |span| payload.at(span);
    match request {
        R::Pty(body) => ChanReq::PtyReq {
            term: at(body.terminal),
            cols: body.dimensions.columns.get(),
            rows: body.dimensions.rows.get(),
            width: body.dimensions.pixel_width.get(),
            height: body.dimensions.pixel_height.get(),
            modes: at(body.modes),
        },
        R::Shell => ChanReq::Shell,
        R::Exec(body) => ChanReq::Exec {
            command: at(body.command),
        },
        R::Env(body) => ChanReq::Env {
            label: at(body.name),
            value: at(body.value),
        },
        R::Subsystem(body) => ChanReq::Subsystem {
            label: at(body.name),
        },
        R::X11(body) => ChanReq::X11Req {
            single: body.single.is_true(),
            protocol: at(body.protocol),
            cookie: at(body.cookie),
            screen: body.screen,
        },
        R::WindowChange(size) => ChanReq::WindowChange {
            cols: size.columns.get(),
            rows: size.rows.get(),
            width: size.pixel_width.get(),
            height: size.pixel_height.get(),
        },
        R::Signal(body) => ChanReq::Signal {
            label: at(body.name),
        },
        R::XonXoff(body) => ChanReq::XonXoff {
            can_do: body.client.is_true(),
        },
        R::ExitStatus(body) => ChanReq::ExitStatus {
            status: body.status.get(),
        },
        R::ExitSignal(body) => ChanReq::ExitSignal {
            label: at(body.signal),
            core: body.core_dumped.is_true(),
            message: at(body.message),
            lang: at(body.language),
        },
        R::Other { name, data } => ChanReq::Other {
            label: at(name),
            data: at(data),
        },
    }
}

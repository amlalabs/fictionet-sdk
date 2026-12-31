//! The payload of each message a server sends (RFC 4252 to 4254).

use fictionet_engine_ssh::{ChanReq, ChanType, GlobalReq, KexInit, Method, Msg, number};
use num_bigint::BigUint;

use super::buf::Buf;
use super::fields::Writer;

pub fn message(message: &Msg<Buf, BigUint>) -> Vec<u8> {
    let start = Writer::message(message.number());
    let written = match message {
        Msg::Disconnect {
            reason,
            description,
            lang,
        } => (start.uint32(*reason))
            .string(description.as_ref())
            .string(lang.as_ref()),
        Msg::Ignore { data } => start.string(data.as_ref()),
        Msg::Unimplemented { sequence } => start.uint32(*sequence),
        Msg::Debug { always, text, lang } => (start.boolean(*always))
            .string(text.as_ref())
            .string(lang.as_ref()),
        Msg::ServiceAccept { label } => start.string(label.as_ref()),
        Msg::Kexinit(lists) => Writer(kexinit(lists)),
        Msg::KexdhReply {
            host_key,
            f,
            signature,
        } => (start.string(host_key.as_ref()))
            .mpint(f)
            .string(signature.as_ref()),
        Msg::UserauthFailureMethods {
            methods,
            partial_success,
        } => {
            let names = methods.names.map(method);
            start.names(&names[..methods.len]).boolean(*partial_success)
        }
        Msg::UserauthBanner { text, lang } => start.string(text.as_ref()).string(lang.as_ref()),
        Msg::UserauthPkOk { alg, blob } => start.string(alg.as_ref()).string(blob.as_ref()),
        Msg::RequestSuccess { data } => start.raw(data.as_ref()),
        Msg::GlobalRequest {
            want_reply,
            request,
        } => match &**request {
            GlobalReq::Other { label, data } => (start.string(label.as_ref()))
                .boolean(*want_reply)
                .raw(data.as_ref()),
            _ => unreachable!("the harness asks its clients for no forwarding"),
        },
        Msg::Newkeys | Msg::RequestFailure | Msg::UserauthSuccess => start,
        _ => channel(start, message),
    };
    written.0
}

/// The messages of a channel (RFC 4254 sections 5 and 6.10).
fn channel(start: Writer, message: &Msg<Buf, BigUint>) -> Writer {
    match message {
        Msg::ChannelOpen {
            sender,
            window,
            max_packet,
            kind,
        } => {
            let ChanType::ForwardedTcpip {
                conn_addr,
                conn_port,
                orig_addr,
                orig_port,
            } = &**kind
            else {
                unreachable!("a server opens channels for forwarded ports alone")
            };
            let start = start.string(b"forwarded-tcpip").uint32(*sender);
            (start.uint32(*window).uint32(*max_packet))
                .string(conn_addr.as_ref())
                .uint32(*conn_port)
                .string(orig_addr.as_ref())
                .uint32(*orig_port)
        }
        Msg::ChannelOpenConfirmation {
            recipient,
            sender,
            window,
            max_packet,
            data,
        } => (start.uint32(*recipient).uint32(*sender))
            .uint32(*window)
            .uint32(*max_packet)
            .raw(data.as_ref()),
        Msg::ChannelOpenFailure {
            recipient,
            reason,
            description,
            lang,
        } => (start.uint32(*recipient).uint32(*reason))
            .string(description.as_ref())
            .string(lang.as_ref()),
        Msg::ChannelWindowAdjust { recipient, bytes } => start.uint32(*recipient).uint32(*bytes),
        Msg::ChannelData { recipient, data } => start.uint32(*recipient).string(data.as_ref()),
        Msg::ChannelExtendedData {
            recipient,
            code,
            data,
        } => (start.uint32(*recipient).uint32(*code)).string(data.as_ref()),
        Msg::ChannelEof { recipient }
        | Msg::ChannelClose { recipient }
        | Msg::ChannelSuccess { recipient }
        | Msg::ChannelFailure { recipient } => start.uint32(*recipient),
        Msg::ChannelRequest {
            recipient, request, ..
        } => exit(start.uint32(*recipient), request),
        _ => unreachable!("a server does not send message {}", message.number()),
    }
}

/// RFC 4253 section 7.1.
pub fn kexinit(lists: &KexInit<Buf>) -> Vec<u8> {
    let start = Writer::message(number::KEXINIT).raw(lists.cookie.as_ref());
    let written = [
        &lists.kex,
        &lists.host_key,
        &lists.enc_c2s,
        &lists.enc_s2c,
        &lists.mac_c2s,
        &lists.mac_s2c,
        &lists.comp_c2s,
        &lists.comp_s2c,
        &lists.lang_c2s,
        &lists.lang_s2c,
    ]
    .into_iter()
    .fold(start, |written, names| written.names(names));
    let guess = lists.first_kex_follows;
    written.boolean(guess).uint32(lists.reserved).0
}

/// The name of a method (RFC 4252 sections 7 to 9).
pub const fn method(method: Method) -> &'static str {
    match method {
        Method::Publickey => "publickey",
        Method::Password => "password",
        Method::Hostbased => "hostbased",
    }
}

/// RFC 4254 section 6.10: how a program ended.
fn exit(start: Writer, request: &ChanReq<Buf>) -> Writer {
    match request {
        ChanReq::ExitStatus { status } => (start.string(b"exit-status"))
            .boolean(false)
            .uint32(*status),
        ChanReq::ExitSignal {
            label,
            core,
            message,
            lang,
        } => (start.string(b"exit-signal").boolean(false))
            .string(label.as_ref())
            .boolean(*core)
            .string(message.as_ref())
            .string(lang.as_ref()),
        _ => unreachable!("a server tells only how a program ended"),
    }
}

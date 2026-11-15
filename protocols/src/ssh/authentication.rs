//! RFC 4252 sections 5 and 8. Method bodies are bounded by their packet.
//! Parsers retain spans, never the user's credentials.

use super::{Boolean, Error, MAX_PAYLOAD, NameList, Octets, ServiceName, Utf8};
use fictionet_codec::layout;

layout! { pub struct Request else Error {
    user: Utf8, service: ServiceName, method: ServiceName,
    data: bytes where {
        user.len().saturating_add(service.len()).saturating_add(method.len())
            .saturating_add(data.len()).saturating_add(13) <= MAX_PAYLOAD,
        else Error::Length
    },
} }

layout! { pub struct Password else Error {
    change: Boolean, password: Octets,
    extra: bytes where {
        password.len().saturating_add(extra.len()).saturating_add(5) <= MAX_PAYLOAD,
        else Error::Length
    },
} }

layout! { pub struct Failure else Error {
    methods: NameList, partial: Boolean,
} }

layout! { pub enum Message: u8 else Error {
    Request(Request) = 50, Failure(Failure) = 51,
    Success([u8; 0]) = 52,
} }

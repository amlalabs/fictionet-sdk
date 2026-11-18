//! RFC 4252 sections 5 and 8. Method bodies are bounded by their packet.
//! Parsers retain spans, never the user's credentials.

use super::{Boolean, Error, MAX_PAYLOAD, NameList, ServiceName, Utf8};
use fictionet_codec::layout;

layout! {
    /// Request to authenticate a user for a service.
    pub struct Request else Error {
        /// User name.
        user: Utf8,
        /// SSH service to start after authentication.
        service: ServiceName,
        /// Authentication method name.
        method: ServiceName,
        /// Method-specific request body.
        data: bytes where {
        user.len().saturating_add(service.len()).saturating_add(method.len())
            .saturating_add(data.len()).saturating_add(13) <= MAX_PAYLOAD,
        else Error::Length
    },
    }
}

layout! {
    /// Body of the password authentication method.
    pub struct Password else Error {
        /// Whether the request changes the password.
        change: Boolean,
        /// Password supplied by the client.
        password: Utf8,
        /// Additional method bytes, such as a proposed new password.
        extra: bytes where {
        password.len().saturating_add(extra.len()).saturating_add(5) <= MAX_PAYLOAD,
        else Error::Length
    },
    }
}

layout! {
    /// Reports that authentication is incomplete.
    pub struct Failure else Error {
        /// Authentication methods the server can continue with.
        methods: NameList,
        /// Whether the preceding authentication step succeeded.
        partial: Boolean,
    }
}

layout! {
    /// User authentication messages.
    pub enum Message: u8 else Error {
        /// Starts an authentication step.
        Request(Request) = 50,
        /// Reports failure or partial success.
        Failure(Failure) = 51,
        /// Completes authentication successfully.
        Success([u8; 0]) = 52,
    }
}

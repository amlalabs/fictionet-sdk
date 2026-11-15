//! Curve25519 messages from RFC 8731, using the framing in RFC 5656.

use super::{Error, MAX_PAYLOAD, Octets};
use fictionet_codec::layout;

layout! { pub struct Init else Error {
    public: Octets where { public.len() == 32, else Error::Length },
} }

layout! { pub struct Reply else Error {
    host_key: Octets,
    public: Octets where { public.len() == 32, else Error::Length },
    signature: Octets where {
        host_key.len().saturating_add(signature.len()).saturating_add(45) <= MAX_PAYLOAD,
        else Error::Length
    },
} }

layout! { pub enum Message: u8 else Error {
    Init(Init) = 30, Reply(Reply) = 31,
} }

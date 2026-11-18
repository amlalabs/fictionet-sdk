//! Curve25519 messages from RFC 8731, using the framing in RFC 5656.

use super::{Error, MAX_PAYLOAD, Octets};
use fictionet_codec::layout;

layout! {
    /// Client's Curve25519 key exchange message.
    pub struct Init else Error {
        /// Client's 32-byte public key.
        public: Octets where { public.len() == 32, else Error::Length },
    }
}

layout! {
    /// Server's Curve25519 key exchange reply.
    pub struct Reply else Error {
        /// Encoded server host key.
        host_key: Octets,
        /// Server's 32-byte public key.
        public: Octets where { public.len() == 32, else Error::Length },
        /// Signature over the exchange hash.
        signature: Octets where {
        host_key.len().saturating_add(signature.len()).saturating_add(45) <= MAX_PAYLOAD,
        else Error::Length
    },
    }
}

layout! {
    /// Curve25519 key exchange messages.
    pub enum Message: u8 else Error {
        /// Carries the client's public key.
        Init(Init) = 30,
        /// Carries the server's public key, host key, and signature.
        Reply(Reply) = 31,
    }
}

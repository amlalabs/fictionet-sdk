//! Application protocols: DNS, DHCP, HTTP/1.1, HTTP/2, Modbus/TCP, and TLS,
//! which is decrypted when the world's TLS stack gave its session keys.
//!
//! A [`Conversation`](super::Conversation) is one TCP connection, both ways.
//! It guesses the protocol through the public registry, using ports or first
//! bytes, then decodes each
//! direction's byte stream as it arrives. Each message it finds becomes a
//! [`Layer`](super::Layer) of the packet that completed it. When the whole message lies
//! in that packet, its fields point at the packet's own bytes; otherwise
//! the message gets a buffer of its own, as Wireshark's "Reassembled TCP".

use super::Registry;
use super::http2 as capture;
use super::protocols;
use super::tls::TlsSession;

pub(super) fn register(registry: &mut Registry) {
    protocols::Http1::register(registry);
    let budget = capture::CaptureBudget::default();
    capture::Capture::register(registry, &budget);
    TlsSession::register(registry);
    protocols::ModbusSession::register(registry);
    protocols::Dhcp::register(registry);
    protocols::Dns::register(registry);
}


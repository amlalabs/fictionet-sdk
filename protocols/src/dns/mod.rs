//! DNS: the `hickory-proto` crate, re-exported, and the wire rules a
//! server needs that hickory leaves out.
//!
//! Use this module to read and answer DNS queries in a world that runs its
//! own DNS server. If the world is a set of websites,
//! `web::Sites` already runs one for you.
//! `net::Net` runs a recursive resolver at
//! each gateway, on UDP and TCP port 53, which answers the names the
//! network's hosts declare and has no route to the internet. Its
//! engines are in `services::dns`, and
//! the programs that run them on a host, authoritative servers among them,
//! are in `net::dns`.
//!
//! A DNS message is plain data: a [`Message`](op::Message) with public
//! `queries` and `answers` lists. hickory's `dnssec-ring` feature is on, so
//! DNSKEY, DS, RRSIG, NSEC, and NSEC3 records are typed too. Around those
//! types this module adds what a server does with a message on the wire:
//!
//! | Item | What it does |
//! | --- | --- |
//! | [`Queries`] | Frames messages, one per datagram or after a two-octet length on a stream (RFC 1035 §4.2.2). |
//! | [`Request::parse`] | Checks a query in one fixed order and gives a request, a rejection to send, or silence. |
//! | [`read_message`] | Reads a message as hickory does, and also with records whose RDATA is empty (RFC 3597 §4), and with the RDATA of NSEC3, NSEC3PARAM and DNSKEY records a validator ignores as octets: unknown hash algorithms or flags (RFC 5155 §8.1, §8.2), and a DNSKEY Protocol other than 3 (RFC 4034 §2.1.2). |
//! | [`fit`] | Writes a reply within the requestor's size: whole RRsets, needed data first, TC only when that data does not fit. |
//! | [`Ede`], [`Nsid`], [`Padding`] | EDNS options hickory carries as raw bytes or its own type (RFC 8914, 5001, 7830). |
//! | [`label_count`], [`dname_substitute`] | Counts a name's labels with a leading `*`, and makes the name a DNAME substitutes (RFC 6672 §2.2). |

pub use hickory_proto::*;

pub mod dnssec;
mod fit;
mod framing;
mod names;
mod options;
mod request;

pub use fit::{Fitted, Limit, Response, fit};
pub use framing::{Framing, Queries, StreamMessage, StreamMessageError, stream_framed};
pub use names::{dname_substitute, label_count};
pub use options::{Ede, EdeCode, Nsid, Padding};
pub use request::{EdnsIn, Parsed, Request, read_message};

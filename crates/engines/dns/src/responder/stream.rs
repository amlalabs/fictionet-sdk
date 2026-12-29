//! DNS over TCP (RFC 1035 section 4.2.2, RFC 7766): every whole frame a
//! connection has delivered, read with the codec's framing
//! (`StreamMessage::parse`), answered in order (RFC 7766 section 6.2.1.1:
//! a server "MUST expect to receive pipelined queries"), each reply framed
//! with its two-octet length (`StreamMessage::write_to_prefix`) on the same
//! connection (RFC 7766 section 5).

use super::{Ask, Memory, Outcome, Server};
use fictionet_proto_dns::dns_framing::StreamMessage;

/// What one call took and wrote.
#[derive(Clone, Copy, Debug)]
pub struct Served {
    /// Octets of the stream taken: whole frames only, each answered or
    /// dropped. The rest is for a later call.
    pub consumed: usize,
    /// Octets of reply frames written to the front of `out`.
    pub written: usize,
    /// Why the call ended at `consumed`.
    pub stop: Stop,
}

/// Why [`serve`] took no more of the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    /// The rest of the stream is not a whole frame. Call again when more of it
    /// has come.
    Incomplete,
    /// The next frame's reply needs `length` octets of `out` after those
    /// `written`. Send those first.
    OutFull { length: usize },
    /// `buffer` has no room for a server failure, which needs `length` octets.
    BufferFull { length: usize },
    /// The next frame asks about a missing name, which is in the first
    /// `length` octets of `buffer` ([`Ask::Missing`]).
    Missing { length: usize },
}

/// Answers the whole frames at the front of `stream`. `buffer` holds one
/// reply before it is framed.
///
/// With 65,535 octets of `buffer` every client gets its answer. A reply that
/// is longer than `buffer` becomes a server failure, at most 282 octets long.
/// To learn how long that reply is, ask [`Server::answer`]: its
/// [`Outcome::NoRoom`] has the `length`.
pub fn serve<M: Memory>(
    server: &mut Server<M>,
    stream: &[u8],
    out: &mut [u8],
    buffer: &mut [u8],
    ask: Ask,
) -> Served {
    let mut served = Served {
        consumed: 0,
        written: 0,
        stop: Stop::Incomplete,
    };
    let mut turn = 0;
    while turn <= stream.len() {
        let rest = &stream[served.consumed..];
        let Some((frame, _)) = StreamMessage::parse(rest) else {
            return served;
        };
        let taken = frame.message.len() + 2;
        match server.answer_or_fail(frame.message, buffer, ask) {
            Outcome::Dropped => {}
            Outcome::NoRoom { length } => {
                served.stop = Stop::BufferFull { length };
                return served;
            }
            Outcome::Missing { length } => {
                served.stop = Stop::Missing { length };
                return served;
            }
            Outcome::Reply { length } => {
                let reply = StreamMessage {
                    message: &buffer[..length],
                };
                match reply.write_to_prefix(&mut out[served.written..]) {
                    Ok(n) => served.written += n,
                    Err(_) => {
                        served.stop = Stop::OutFull { length: length + 2 };
                        return served;
                    }
                }
            }
        }
        served.consumed += taken;
        turn += 1;
    }
    served
}

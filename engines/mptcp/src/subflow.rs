//! Subflow positions supplied by the TCP service.

use fictionet_proto_tcp::tcp::{Header, flags};

const CYCLE: u128 = 4_294_967_296;
const HALF_CYCLE: u128 = 2_147_483_648;

/// The state TCP supplies for projecting an accepted arrival.
///
/// Each position and its initial sequence number use the same lifted TCP
/// frame. A frame may be shifted by a multiple of the wire sequence cycle.
pub struct Frame {
    /// Initial receive sequence number, including on the opening SYN.
    pub irs: u64,
    /// Initial send sequence number.
    pub iss: u64,
    /// Next expected TCP receive sequence number before the arrival.
    pub receive_next: u64,
    /// Next TCP send sequence number before the arrival.
    pub send_next: u64,
    /// Negotiated shift for windows advertised by the peer.
    pub send_scale: u8,
}

/// The accepted arrival's subflow coordinates for MPTCP.
pub struct Coordinates {
    /// Sequence offset from the opening peer SYN.
    pub seq: u128,
    /// Acknowledgment offset from the local SYN.
    pub sub_ack: u128,
    /// Send window offered by the peer, in bytes.
    pub window: u32,
    /// Subflow position immediately after urgent data, if present.
    pub urgent: Option<u128>,
}

#[inline]
fn relative(isn: u64, base: u64, wire: u32) -> u128 {
    let base = base as u128;
    let residue = base % CYCLE;
    let delta = (wire as u128 + CYCLE - residue) % CYCLE;
    let candidate = base + delta;
    let origin = isn as u128;
    if delta < HALF_CYCLE {
        return candidate.saturating_sub(origin);
    }
    candidate.saturating_sub(origin + CYCLE)
}

#[inline]
fn offered_window(syn: bool, raw: u16, scale: u8) -> u32 {
    if syn {
        return raw as u32;
    }
    let shift = if scale < 14 { scale } else { 14 };
    (raw as u32) << shift
}

/// Projects the sequence, acknowledgment, window and urgent pointer of an
/// arrival TCP has accepted. MPTCP still uses the original flags, ordered
/// options and owned payload alongside these coordinates.
#[inline]
pub fn project(frame: &Frame, header: &Header) -> Coordinates {
    let syn = header.flags & flags::SYN != 0;
    let base = if syn { frame.irs } else { frame.receive_next };
    let seq = relative(frame.irs, base, header.sequence);
    let sub_ack = relative(frame.iss, frame.send_next, header.acknowledgment);
    let window = offered_window(syn, header.window, frame.send_scale);
    let urgent = if header.flags & flags::URG != 0 {
        Some(seq + header.urgent_pointer as u128)
    } else {
        None
    };
    Coordinates {
        seq,
        sub_ack,
        window,
        urgent,
    }
}

/// The counters TCP supplies after processing an event on a subflow.
pub struct Counters {
    /// TCP's current initial send sequence number.
    pub iss: u64,
    /// Oldest unacknowledged TCP sequence number.
    pub send_una: u64,
    /// Next expected receive sequence number.
    pub receive_next: u64,
    /// TCP's current scaled send window, in bytes.
    pub send_window: u64,
}

/// A TCP progress report in MPTCP's subflow coordinates.
pub struct Progress {
    /// Oldest unacknowledged position relative to the local SYN.
    pub acknowledged: u64,
    /// Next expected position relative to the peer SYN.
    pub receive_next: u64,
    /// TCP's current scaled send window, in bytes.
    pub send_window: u64,
}

/// Projects the TCP counters after an event. `irs` is the peer SYN's
/// position in the same lifted receive frame as `after.receive_next`.
#[inline]
pub fn progress(irs: u64, after: &Counters) -> Progress {
    Progress {
        acknowledged: after.send_una.saturating_sub(after.iss),
        receive_next: after.receive_next.saturating_sub(irs),
        send_window: after.send_window,
    }
}

#[cfg(test)]
mod tests {
    use fictionet_codec::Parse;
    use fictionet_codec::parse::Bytewise;
    use fictionet_proto_tcp::tcp::Error;

    use super::*;

    #[test]
    fn decoded_ack_and_urgent_position_cross_wire_wrap() {
        fn decoded(parser: &mut impl Parse<Out = Header, Error = Error>) -> Header {
            parser.next().unwrap().unwrap().found()
        }

        let mut parser = Header::parser();
        for byte in [
            0x04, 0xd2, 0x01, 0xbb, 0, 0, 0, 9, 0, 0, 0, 20, 0x50, 0x30, 0x20, 0, 0, 0, 0, 64,
        ] {
            parser.byte(byte);
        }
        let header = decoded(&mut parser);
        let frame = Frame {
            irs: 8_589_934_584,
            iss: 4_294_967_280,
            receive_next: 8_589_934_601,
            send_next: 4_294_967_320,
            send_scale: 7,
        };
        let out = project(&frame, &header);
        assert_eq!(out.seq, 17);
        assert_eq!(out.sub_ack, 36);
        assert_eq!(out.window, 1_048_576);
        assert_eq!(out.urgent, Some(81));
    }

    #[test]
    fn sequence_lift_handles_machine_boundaries_and_the_tcp_tie() {
        assert_eq!(relative(0, u64::MAX, 0), 1 << 64);
        assert_eq!(relative(3, 2, u32::MAX), 0);
        assert_eq!(relative(0, 1 << 32, 1 << 31), 1 << 31);
        assert_eq!(offered_window(true, u16::MAX, 14), 65_535);
        assert_eq!(offered_window(false, u16::MAX, u8::MAX), 65_535 << 14);
    }
}

//! What a connection owes the application (`Tells`), built when it pulls
//! it.
//!
//! An event of the connection only changes its state: what it tells the
//! application is recorded as owed, a few fields, and each event is built
//! from them when the application pulls (`Tells::pull`). The fields are
//! the answer to a call (OPEN's buffers handed straight back, a refusal,
//! STATUS's answer), the reports (an ICMP error, urgent data, the peer's
//! FIN, excessive retransmission, "error: closing" for queued SENDs, the
//! end of the connection) and the buffers given back. Each field keeps the
//! moment it became owed, a count of what was owed before it, and `pull`
//! builds the oldest first: the application is told in the order things
//! happened.
//!
//! No owed event replaces another. Excessive retransmission is counted;
//! the end of the stream and of the connection come once each; the
//! connection takes a call only while no answer is owed, an ICMP error or a
//! segment with urgent data only while no report of its kind is owed, and
//! a RECEIVE, which may report urgent data, likewise
//! (`TcpConnection::room_above`, `TcpConnection::room_for`).

use fictionet_interface_streams as streams;

use crate::types::{CallError, IcmpError, Report, SocketPair, Status};

/// What the connection tells the application, over buffers `B`
/// (`ByteStream.Many.Event`, its one stream named `()`).
pub type Told<B> = streams::Event<(), SocketPair, B, Status, Report, CallError>;

/// How the connection ended (RFC 9293 section 3.6, MUST-12).
#[derive(Clone, Copy)]
enum Ended {
    /// `Report::ClosedNormally`.
    Normally,
    /// `Report::Aborted`.
    Aborted,
}

/// Which owed event `pull` builds (`Tells::oldest`).
#[derive(Clone, Copy)]
enum Kind {
    Returned,
    Refused,
    Status,
    Icmp,
    Urgent,
    Closing,
    Excessive,
    SendsClosed,
    Ended,
    Closed,
}

/// The bit of each kind of event in `Tells::owed`.
const RETURNED: u16 = 1;
const REFUSED: u16 = 1 << 1;
const STATUS: u16 = 1 << 2;
const ICMP: u16 = 1 << 3;
const URGENT: u16 = 1 << 4;
const CLOSING: u16 = 1 << 5;
const EXCESSIVE: u16 = 1 << 6;
const SENDS_CLOSED: u16 = 1 << 7;
const ENDED: u16 = 1 << 8;
const CLOSED: u16 = 1 << 9;
/// The answer to a call: OPEN's buffers back, a refusal, STATUS's answer.
const ANSWER: u16 = RETURNED | REFUSED | STATUS;
/// What a command can owe again while it is owed: an answer, a report of
/// urgent data (a RECEIVE), the buffers given back (an OPEN on a closed
/// connection).
const COMMAND_OWES: u16 = ANSWER | URGENT | CLOSED;

/// What the connection owes the application, over buffers `B`. Each
/// `*_at` is the moment its field became owed: the count of events owed
/// before it.
pub struct Tells<B> {
    /// A bit for each kind of event owed.
    owed: u16,
    /// How many events were ever owed: the next one's moment.
    moments: u64,
    /// The buffers an OPEN brought, handed straight back
    /// (`Event::Refused`).
    returned: Option<(B, B)>,
    returned_at: u64,
    /// The call refused, with its error (`Notice::Refused`).
    refused: Option<CallError>,
    refused_at: u64,
    /// STATUS's answer (`Event::Status`).
    status: Option<Status>,
    status_at: u64,
    /// An ICMP error (`Report::Icmp`).
    icmp: Option<IcmpError>,
    icmp_at: u64,
    /// Urgent data, the urgent octets still to read (`Report::Urgent`).
    urgent: Option<u64>,
    urgent_at: u64,
    /// The peer's FIN (`Report::ConnectionClosing`).
    closing: bool,
    closing_at: u64,
    /// Excessive retransmission reports (`Report::ExcessiveRetransmission`),
    /// the first of them owed at `excessive_at`.
    excessive: u64,
    excessive_at: u64,
    /// "error: closing" for queued SENDs (`Report::Closing`).
    sends_closed: bool,
    sends_closed_at: u64,
    /// How the connection ended (`Report::ClosedNormally`,
    /// `Report::Aborted`).
    ended: Option<Ended>,
    ended_at: u64,
    /// The buffers given back, receive first (`Event::Closed`).
    closed: Option<(B, B)>,
    closed_at: u64,
}

impl<B> Tells<B> {
    /// Nothing owed.
    pub const fn nothing() -> Self {
        Self {
            owed: 0,
            moments: 0,
            returned: None,
            returned_at: 0,
            refused: None,
            refused_at: 0,
            status: None,
            status_at: 0,
            icmp: None,
            icmp_at: 0,
            urgent: None,
            urgent_at: 0,
            closing: false,
            closing_at: 0,
            excessive: 0,
            excessive_at: 0,
            sends_closed: false,
            sends_closed_at: 0,
            ended: None,
            ended_at: 0,
            closed: None,
            closed_at: 0,
        }
    }

    /// Whether anything is owed.
    #[inline(always)]
    pub const fn holds(&self) -> bool {
        self.owed != 0
    }

    /// Whether a command may be taken: nothing it can owe is owed already
    /// (`COMMAND_OWES`).
    #[inline(always)]
    pub const fn command_room(&self) -> bool {
        self.owed & COMMAND_OWES == 0
    }

    /// Whether an ICMP error's report is owed.
    #[inline(always)]
    pub const fn icmp_owed(&self) -> bool {
        self.owed & ICMP != 0
    }

    /// Whether a report of urgent data is owed.
    #[inline(always)]
    pub const fn urgent_owed(&self) -> bool {
        self.owed & URGENT != 0
    }

    /// Whether either report a segment or an ICMP error can owe again is
    /// owed: an ICMP error's, or urgent data's.
    #[inline(always)]
    pub const fn below_owed(&self) -> bool {
        self.owed & (ICMP | URGENT) != 0
    }

    /// The moment of an event of the kind `bit` owed now, when `fresh`: its
    /// field was empty. A field already owed keeps its moment `kept`.
    #[inline(always)]
    const fn moment(&mut self, fresh: bool, kept: u64, bit: u16) -> u64 {
        if !fresh {
            return kept;
        }
        let at = self.moments;
        self.moments += 1;
        self.owed |= bit;
        at
    }

    /// The buffers an OPEN brought, handed straight back.
    pub fn returned(&mut self, receive: B, send: B) {
        let fresh = self.returned.is_none();
        self.returned = Some((receive, send));
        self.returned_at = self.moment(fresh, self.returned_at, RETURNED);
    }

    /// The call refused with `error`.
    pub const fn refused(&mut self, error: CallError) {
        let fresh = self.refused.is_none();
        self.refused = Some(error);
        self.refused_at = self.moment(fresh, self.refused_at, REFUSED);
    }

    /// STATUS's answer `info`.
    pub const fn status(&mut self, info: Status) {
        let fresh = self.status.is_none();
        self.status = Some(info);
        self.status_at = self.moment(fresh, self.status_at, STATUS);
    }

    /// The report `report`, in its field.
    pub const fn report(&mut self, report: Report) {
        match report {
            Report::Icmp(e) => {
                let fresh = self.icmp.is_none();
                self.icmp = Some(e);
                self.icmp_at = self.moment(fresh, self.icmp_at, ICMP);
            }
            Report::Urgent(left) => {
                let fresh = self.urgent.is_none();
                self.urgent = Some(left);
                self.urgent_at = self.moment(fresh, self.urgent_at, URGENT);
            }
            Report::ConnectionClosing => {
                let fresh = !self.closing;
                self.closing = true;
                self.closing_at = self.moment(fresh, self.closing_at, CLOSING);
            }
            Report::ExcessiveRetransmission => {
                let fresh = self.excessive == 0;
                self.excessive_at = self.moment(fresh, self.excessive_at, EXCESSIVE);
                self.excessive += 1;
            }
            Report::Closing => {
                let fresh = !self.sends_closed;
                self.sends_closed = true;
                self.sends_closed_at = self.moment(fresh, self.sends_closed_at, SENDS_CLOSED);
            }
            Report::ClosedNormally => self.end(Ended::Normally),
            Report::Aborted => self.end(Ended::Aborted),
        }
    }

    /// The connection ended `how`.
    const fn end(&mut self, how: Ended) {
        let fresh = self.ended.is_none();
        self.ended = Some(how);
        self.ended_at = self.moment(fresh, self.ended_at, ENDED);
    }

    /// The buffers given back.
    pub fn closed(&mut self, receive: B, send: B) {
        let fresh = self.closed.is_none();
        self.closed = Some((receive, send));
        self.closed_at = self.moment(fresh, self.closed_at, CLOSED);
    }

    /// The oldest owed event, built now; `None` when nothing is owed.
    pub fn pull(&mut self) -> Option<Told<B>> {
        if self.owed == 0 {
            return None;
        }
        let kind = self.oldest();
        let built = self.build(kind);
        self.owed &= !self.done(kind);
        built
    }

    /// The bit of `kind`, once `build` took its event: no longer owed,
    /// unless excessive retransmission reports are left.
    const fn done(&self, kind: Kind) -> u16 {
        match kind {
            Kind::Returned => RETURNED,
            Kind::Refused => REFUSED,
            Kind::Status => STATUS,
            Kind::Icmp => ICMP,
            Kind::Urgent => URGENT,
            Kind::Closing => CLOSING,
            Kind::Excessive => {
                if self.excessive == 0 {
                    EXCESSIVE
                } else {
                    0
                }
            }
            Kind::SendsClosed => SENDS_CLOSED,
            Kind::Ended => ENDED,
            Kind::Closed => CLOSED,
        }
    }

    /// Which owed event became owed first.
    const fn oldest(&self) -> Kind {
        let mut kind = Kind::Closed;
        let mut at = u64::MAX;
        if self.returned.is_some() {
            kind = Kind::Returned;
            at = self.returned_at;
        }
        if self.refused.is_some() & (self.refused_at < at) {
            kind = Kind::Refused;
            at = self.refused_at;
        }
        if self.status.is_some() & (self.status_at < at) {
            kind = Kind::Status;
            at = self.status_at;
        }
        if self.icmp.is_some() & (self.icmp_at < at) {
            kind = Kind::Icmp;
            at = self.icmp_at;
        }
        if self.urgent.is_some() & (self.urgent_at < at) {
            kind = Kind::Urgent;
            at = self.urgent_at;
        }
        self.oldest_after(kind, at)
    }

    /// `oldest` on from the closing report, given the oldest `kind` so
    /// far, owed at `at`.
    const fn oldest_after(&self, kind: Kind, at: u64) -> Kind {
        let mut kind = kind;
        let mut at = at;
        if self.closing & (self.closing_at < at) {
            kind = Kind::Closing;
            at = self.closing_at;
        }
        if (self.excessive > 0) & (self.excessive_at < at) {
            kind = Kind::Excessive;
            at = self.excessive_at;
        }
        if self.sends_closed & (self.sends_closed_at < at) {
            kind = Kind::SendsClosed;
            at = self.sends_closed_at;
        }
        if self.ended.is_some() & (self.ended_at < at) {
            kind = Kind::Ended;
            at = self.ended_at;
        }
        if self.closed.is_some() & (self.closed_at < at) {
            kind = Kind::Closed;
        }
        kind
    }

    /// The owed event `kind`, taken out of its field.
    fn build(&mut self, kind: Kind) -> Option<Told<B>> {
        match kind {
            Kind::Returned => match self.returned.take() {
                Some((receive, send)) => Some(streams::Event::Refused { receive, send }),
                None => None,
            },
            Kind::Refused => match self.refused.take() {
                Some(error) => Some(stream(streams::Notice::Refused(error))),
                None => None,
            },
            Kind::Status => match self.status.take() {
                Some(info) => Some(streams::Event::Status { slot: (), info }),
                None => None,
            },
            Kind::Closed => match self.closed.take() {
                Some((receive, send)) => Some(streams::Event::Closed {
                    slot: (),
                    receive,
                    send,
                }),
                None => None,
            },
            _ => self.build_report(kind),
        }
    }

    /// The owed report `kind`, taken out of its field.
    fn build_report(&mut self, kind: Kind) -> Option<Told<B>> {
        let r = match kind {
            Kind::Icmp => match self.icmp.take() {
                Some(e) => Report::Icmp(e),
                None => return None,
            },
            Kind::Urgent => match self.urgent.take() {
                Some(left) => Report::Urgent(left),
                None => return None,
            },
            Kind::Closing => {
                self.closing = false;
                Report::ConnectionClosing
            }
            Kind::Excessive => {
                self.excessive -= 1;
                Report::ExcessiveRetransmission
            }
            Kind::SendsClosed => {
                self.sends_closed = false;
                Report::Closing
            }
            _ => match self.ended.take() {
                Some(Ended::Normally) => Report::ClosedNormally,
                Some(Ended::Aborted) => Report::Aborted,
                None => return None,
            },
        };
        Some(report(r))
    }
}

/// The notice `notice` of the connection's stream.
const fn stream<B>(notice: streams::Notice<Report, CallError>) -> Told<B> {
    streams::Event::Stream { slot: (), notice }
}

/// The report `r`.
const fn report<B>(r: Report) -> Told<B> {
    stream(streams::Notice::Report(r))
}

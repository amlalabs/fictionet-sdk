//! RFC 9113's rules for an endpoint that ends a connection: GOAWAY and what
//! may follow it (sections 4.1, 5.4.1, 6.8 and 7), written from the RFC's
//! text, apart from the code: nothing here asks an implementation what is
//! allowed.
//!
//! An implementation is seen as an [`Ending`]: what it emitted, in order
//! (the frames written, those the transport holds and those still queued),
//! why the connection ends, if it does, the streams it acted on, the
//! stream of a header block it began to read and never read whole, and the
//! streams still open in it. [`check`] judges one step, from the view
//! before it to the view after it, against every rule at once; each rule
//! is a [`Rule`] of its own, so a broken rule names itself.
//!
//! What was emitted is read as frames by section 4.1 alone ([`Emitted`]):
//! a nine-byte header whose first three bytes are the payload's length,
//! then the type, the flags and the stream, then the payload. A GOAWAY's
//! payload begins with its last stream (31 bits) and its error code
//! (section 6.8). Only what the rules read of the frames is kept, so a
//! long run's record stays small.

use std::collections::BTreeSet;

/// The frame type of GOAWAY (section 6.8).
const GOAWAY: u8 = 7;
/// NO_ERROR (section 7).
const NO_ERROR: u32 = 0;
/// ENHANCE_YOUR_CALM (section 7).
const ENHANCE_YOUR_CALM: u32 = 0xb;
/// The length of a frame header (section 4.1).
const HEADER: usize = 9;

/// Why a connection ends, from the endpoint's own account.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cause {
    /// It goes on, or ends without an error (a graceful shutdown, the
    /// peer's end).
    None,
    /// The endpoint refuses load it cannot hold (section 10.5).
    Budget,
    /// A protocol error, the peer's or a limit the peer broke.
    Error,
}

/// What the rules read of everything an endpoint emitted, read as frames
/// one after another: whether it is whole so far, the frame being read if
/// one is begun, and of the frames read whole only what the rules judge.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Emitted {
    /// The bytes of a header not yet whole.
    header: Vec<u8>,
    /// The frame whose payload is being read: its type, the payload bytes
    /// still to come, and the first eight payload bytes of a GOAWAY.
    payload: Option<(u8, usize, Vec<u8>)>,
    /// A GOAWAY's payload was too short to carry its fields.
    short: bool,
    /// The first GOAWAY for an error: its last stream and code.
    terminal: Option<(u32, u32)>,
    /// A frame came after it.
    after_terminal: bool,
    /// The last stream of the latest GOAWAY.
    last: Option<u32>,
    /// A GOAWAY's last stream was above the one before.
    grew: bool,
}

impl Emitted {
    /// Reads `bytes`, the next bytes emitted.
    pub fn push(&mut self, mut bytes: &[u8]) {
        while !bytes.is_empty() {
            match &mut self.payload {
                None => {
                    let take = (HEADER - self.header.len()).min(bytes.len());
                    self.header.extend_from_slice(&bytes[..take]);
                    bytes = &bytes[take..];
                    if self.header.len() == HEADER {
                        let h = std::mem::take(&mut self.header);
                        let length =
                            usize::from(h[0]) << 16 | usize::from(h[1]) << 8 | usize::from(h[2]);
                        self.payload = Some((h[3], length, Vec::new()));
                        self.close();
                    }
                }
                Some((kind, left, first)) => {
                    let take = (*left).min(bytes.len());
                    if *kind == GOAWAY {
                        let keep = (8 - first.len()).min(take);
                        first.extend_from_slice(&bytes[..keep]);
                    }
                    *left -= take;
                    bytes = &bytes[take..];
                    self.close();
                }
            }
        }
    }

    /// Ends the frame being read if its payload is all read.
    fn close(&mut self) {
        let Some((kind, 0, first)) = &self.payload else {
            return;
        };
        if self.terminal.is_some() {
            self.after_terminal = true;
        }
        if *kind == GOAWAY {
            match first.as_slice() {
                [l0, l1, l2, l3, c0, c1, c2, c3] => {
                    let last = u32::from_be_bytes([*l0, *l1, *l2, *l3]) & 0x7fff_ffff;
                    let code = u32::from_be_bytes([*c0, *c1, *c2, *c3]);
                    self.grew |= self.last.is_some_and(|before| last > before);
                    self.last = Some(last);
                    if code != NO_ERROR && self.terminal.is_none() {
                        self.terminal = Some((last, code));
                    }
                }
                _ => self.short = true,
            }
        }
        self.payload = None;
    }

    /// Whether no frame is begun and not ended.
    fn whole(&self) -> bool {
        self.header.is_empty() && self.payload.is_none()
    }

    /// The last stream of the latest GOAWAY, if any.
    pub fn goaway_last(&self) -> Option<u32> {
        self.last
    }
}

/// What an endpoint did that these rules judge.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ending {
    /// Everything the endpoint emitted, in order.
    pub out: Emitted,
    /// Why the connection ends.
    pub cause: Cause,
    /// The streams the endpoint acted on.
    pub acted: BTreeSet<u32>,
    /// The stream of a header block the endpoint began to read and never
    /// read whole, if any.
    pub unread: Option<u32>,
    /// The streams still open in the endpoint.
    pub live: BTreeSet<u32>,
}

/// One rule of RFC 9113 an ending can break.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// Section 5.4.1: after the GOAWAY for an error, the endpoint closes
    /// the connection, so no frame follows it.
    TerminalLast,
    /// Sections 5.4.1 and 7: a connection that ends for an error says so
    /// with GOAWAY, and load the endpoint refuses is ENHANCE_YOUR_CALM.
    RefusalSaysGoaway,
    /// Section 4.1: what is emitted is whole frames, one after another, so
    /// a GOAWAY begins a frame of its own and never lands inside another.
    WholeFrames,
    /// Section 6.8: the last stream of each GOAWAY is at most the one
    /// before.
    LastNeverGrows,
    /// Section 6.8: the last stream of the GOAWAY that ends the connection
    /// covers every stream the endpoint acted on, and not a stream whose
    /// header block it never read whole, which the peer may send again.
    LastCoversActed,
    /// Section 6.8: a connection that ends leaves no stream open in it.
    NoStreamCarriedOn,
    /// Section 6.8: once the connection ends, the endpoint acts on no
    /// stream.
    NothingAfterEnd,
}

impl Rule {
    /// Every rule, in the order [`check`] judges them.
    pub const ALL: [Rule; 7] = [
        Rule::WholeFrames,
        Rule::TerminalLast,
        Rule::RefusalSaysGoaway,
        Rule::LastNeverGrows,
        Rule::LastCoversActed,
        Rule::NoStreamCarriedOn,
        Rule::NothingAfterEnd,
    ];

    /// Whether the step from `before` (`None` for the first view) to
    /// `after` keeps this rule.
    pub fn holds(self, before: Option<&Ending>, after: &Ending) -> bool {
        let out = &after.out;
        match self {
            Rule::WholeFrames => out.whole() && !out.short,
            Rule::TerminalLast => !out.after_terminal,
            Rule::RefusalSaysGoaway => {
                after.cause == Cause::None
                    || out.terminal.is_some_and(|(_, code)| {
                        after.cause != Cause::Budget || code == ENHANCE_YOUR_CALM
                    })
            }
            Rule::LastNeverGrows => !out.grew,
            Rule::LastCoversActed => out.terminal.is_none_or(|(last, _)| {
                after.acted.iter().all(|&stream| stream <= last)
                    && after.unread.is_none_or(|stream| last < stream)
            }),
            Rule::NoStreamCarriedOn => after.cause == Cause::None || after.live.is_empty(),
            Rule::NothingAfterEnd => before
                .is_none_or(|before| before.cause == Cause::None || before.acted == after.acted),
        }
    }
}

/// Judges the step from `before` to `after`. `before` is `None` for the
/// first view, which has no step behind it. Every rule is judged; the
/// first broken one, in the order of [`Rule::ALL`], is returned.
pub fn check(before: Option<&Ending>, after: &Ending) -> Result<(), Rule> {
    match Rule::ALL
        .into_iter()
        .find(|rule| !rule.holds(before, after))
    {
        Some(rule) => Err(rule),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(kind: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
        let len = payload.len();
        let mut bytes = vec![(len >> 16) as u8, (len >> 8) as u8, len as u8, kind, 0];
        bytes.extend(stream.to_be_bytes());
        bytes.extend(payload);
        bytes
    }

    fn goaway(last: u32, code: u32) -> Vec<u8> {
        let mut payload = last.to_be_bytes().to_vec();
        payload.extend(code.to_be_bytes());
        frame(GOAWAY, 0, &payload)
    }

    fn ending(bytes: &[u8], cause: Cause) -> Ending {
        let mut out = Emitted::default();
        // In two pieces, cut inside the first frame's header.
        let cut = bytes.len().min(4);
        out.push(&bytes[..cut]);
        out.push(&bytes[cut..]);
        Ending {
            out,
            cause,
            acted: BTreeSet::new(),
            unread: None,
            live: BTreeSet::new(),
        }
    }

    #[test]
    fn each_rule_names_itself() {
        let ping = frame(6, 0, &[0; 8]);
        let after_terminal = [goaway(0, 1), ping.clone()].concat();
        assert_eq!(
            check(None, &ending(&after_terminal, Cause::Error)),
            Err(Rule::TerminalLast)
        );
        assert_eq!(
            check(None, &ending(&ping, Cause::Error)),
            Err(Rule::RefusalSaysGoaway)
        );
        assert_eq!(
            check(None, &ending(&goaway(0, 1), Cause::Budget)),
            Err(Rule::RefusalSaysGoaway)
        );
        let cut = [frame(0, 1, &[0; 40])[..HEADER].to_vec(), goaway(1, 0xb)].concat();
        assert_eq!(
            check(None, &ending(&cut, Cause::Budget)),
            Err(Rule::WholeFrames)
        );
        let grows = [goaway(1, 0), goaway(3, 0)].concat();
        assert_eq!(
            check(None, &ending(&grows, Cause::None)),
            Err(Rule::LastNeverGrows)
        );
        let mut acted = ending(&goaway(1, 1), Cause::Error);
        acted.acted.insert(3);
        assert_eq!(check(None, &acted), Err(Rule::LastCoversActed));
        let mut unread = ending(&goaway(3, 1), Cause::Error);
        unread.unread = Some(3);
        assert_eq!(check(None, &unread), Err(Rule::LastCoversActed));
        let mut live = ending(&goaway(3, 1), Cause::Error);
        live.live.insert(1);
        assert_eq!(check(None, &live), Err(Rule::NoStreamCarriedOn));
        let before = ending(&goaway(3, 1), Cause::Error);
        let mut after = before.clone();
        after.acted.insert(1);
        assert_eq!(check(Some(&before), &after), Err(Rule::NothingAfterEnd));
        assert_eq!(check(Some(&before), &before), Ok(()));
    }
}

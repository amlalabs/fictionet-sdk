//! Bounded peer schedules over the production directional HTTP/2 session.
//!
//! Keys include every retained production field, allocation capacities, and
//! the independent peer ledger. The ledger counts stream credit as a balance
//! plus the largest initial window that the sender may still be using.

use crate::{Model, StateKey};
use fictionet::stdlib::protocols::http2::{
    self as h2, Credit, ErrorCode, Event, Limits, Session, SessionKey, Setting, Settings,
    WindowUpdate,
};

/// A caller routing mistake, expressed only through the public session API.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Routing {
    Correct,
    OmitSettings,
    OmitAcknowledgment,
    OmitCredit,
    RemovePadding,
}

/// The negotiated window schedules to explore.
pub struct Flow {
    pub routing: Routing,
    pub steps: u8,
    /// Start with only two connection bytes left, to reach connection exhaustion.
    pub drained: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FlowChoice {
    Settings(u32),
    RiseThenFall,
    Ack,
    Credit {
        stream: u32,
        amount: u32,
    },
    Data {
        stream: u32,
        padded: bool,
        end: bool,
    },
    ZeroUpdate(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Ledger {
    connection: i64,
    balance: [i64; 2],
    closed: [bool; 2],
    frozen: [i64; 2],
    acknowledged: u32,
    latest: u32,
    pending: Vec<(u32, u32)>,
}

impl Ledger {
    fn envelope(&self) -> i64 {
        i64::from(
            self.pending
                .iter()
                .map(|entry| entry.1)
                .fold(self.acknowledged, u32::max),
        )
    }
    fn window(&self, index: usize) -> i64 {
        if self.closed[index] {
            self.frozen[index]
        } else {
            self.balance[index] + self.envelope()
        }
    }
}

pub struct FlowState {
    session: Session,
    ledger: Ledger,
    remaining: u8,
    violation: Option<FlowViolation>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FlowKey {
    session: SessionKey,
    ledger: Ledger,
    remaining: u8,
    violation: Option<FlowViolation>,
}

impl StateKey for FlowState {
    type Key = FlowKey;
    type Clock = u8;
    fn key(&self) -> FlowKey {
        FlowKey {
            session: self.session.exploration_key(),
            ledger: self.ledger.clone(),
            remaining: self.remaining,
            violation: self.violation,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FlowViolation {
    SettingsApplied,
    AcknowledgmentOrder,
    ConnectionCredit,
    StreamCredit,
    DataDebit,
    ErrorScope,
}

fn wire(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
    let n = payload.len();
    let mut bytes = vec![(n >> 16) as u8, (n >> 8) as u8, n as u8, kind, flags];
    bytes.extend_from_slice(&stream.to_be_bytes());
    bytes.extend_from_slice(payload);
    bytes
}

fn feed(session: &mut Session, bytes: &[u8]) -> Vec<Result<Event, h2::Error>> {
    let mut events = Vec::new();
    let mut unread = bytes;
    while !unread.is_empty() {
        let n = session.push(unread);
        while let Some(event) = session.next() {
            events.push(event);
        }
        assert!(n != 0, "the bounded fixture must make input progress");
        unread = &unread[n..];
    }
    events
}

fn ready(streams: usize) -> Session {
    let mut session = Session::client_side(Limits {
        streams,
        ..Limits::default()
    });
    assert!(matches!(
        feed(&mut session, h2::PREFACE).as_slice(),
        [Ok(Event::Preface)]
    ));
    assert!(matches!(
        feed(&mut session, &wire(4, 0, 0, &[])).as_slice(),
        [Ok(Event::Settings(_))]
    ));
    session
}

impl Model for Flow {
    type State = FlowState;
    type Choice = FlowChoice;
    type Violation = FlowViolation;
    fn start(&self) -> FlowState {
        let mut session = ready(2);
        for stream in [1, 3] {
            assert!(matches!(
                feed(&mut session, &wire(1, 4, stream, &[0x82])).as_slice(),
                [Ok(Event::Headers { .. })]
            ));
        }
        let mut ledger = Ledger {
            connection: 65_535,
            balance: [0; 2],
            closed: [false; 2],
            frozen: [0; 2],
            acknowledged: 65_535,
            latest: 65_535,
            pending: Vec::new(),
        };
        if self.drained {
            for n in [16_384, 16_384, 16_384, 16_381] {
                assert!(matches!(
                    feed(&mut session, &wire(0, 0, 1, &vec![0; n])).as_slice(),
                    [Ok(Event::Data { .. })]
                ));
                ledger.connection -= n as i64;
                ledger.balance[0] -= n as i64;
            }
        }
        FlowState {
            session,
            ledger,
            remaining: self.steps,
            violation: None,
        }
    }
    fn choices(&self, s: &FlowState, out: &mut Vec<FlowChoice>) {
        if s.remaining == 0 || s.session.is_done() {
            return;
        }
        out.extend([
            FlowChoice::Settings(0),
            FlowChoice::Settings(2),
            FlowChoice::Settings(h2::MAX_WINDOW),
            FlowChoice::RiseThenFall,
            FlowChoice::Ack,
        ]);
        for stream in [0, 1, 3] {
            for amount in [1, h2::MAX_WINDOW - 65_535, h2::MAX_WINDOW] {
                out.push(FlowChoice::Credit { stream, amount });
            }
            out.push(FlowChoice::ZeroUpdate(stream));
        }
        for stream in [1, 3] {
            for padded in [false, true] {
                for end in [false, true] {
                    out.push(FlowChoice::Data {
                        stream,
                        padded,
                        end,
                    });
                }
            }
        }
    }
    fn apply(&self, s: &mut FlowState, choice: FlowChoice) {
        s.remaining -= 1;
        let fault = match choice {
            FlowChoice::Settings(_) | FlowChoice::RiseThenFall => {
                let values = match choice {
                    FlowChoice::Settings(n) => vec![n],
                    _ => vec![h2::MAX_WINDOW, 0],
                };
                let most = *values.iter().max().unwrap();
                let final_value = *values.last().unwrap();
                let fits = (0..2).all(|i| {
                    s.ledger.closed[i]
                        || s.ledger.balance[i] + i64::from(most) <= i64::from(h2::MAX_WINDOW)
                });
                let result = if self.routing == Routing::OmitSettings {
                    None
                } else {
                    Some(
                        s.session.peer_settings(&Settings {
                            flags: 0,
                            entries: values
                                .into_iter()
                                .map(|value| Setting { id: 4, value })
                                .collect(),
                        }),
                    )
                };
                if fits {
                    s.ledger.latest = final_value;
                    s.ledger.pending.push((final_value, most));
                }
                if s.session.is_done() == fits
                    || result.is_some_and(|r| {
                        r.is_ok() != fits || r.is_err_and(|e| e.code != ErrorCode::FlowControlError)
                    })
                {
                    Some(FlowViolation::SettingsApplied)
                } else {
                    None
                }
            }
            FlowChoice::Ack => {
                let delivered = if self.routing != Routing::OmitAcknowledgment {
                    Some(feed(&mut s.session, &wire(4, 1, 0, &[])))
                } else {
                    None
                };
                if !s.ledger.pending.is_empty() {
                    s.ledger.acknowledged = s.ledger.pending.remove(0).0;
                }
                delivered.is_some_and(|events| !matches!(events.as_slice(),
                    [Ok(Event::Settings(settings))] if settings.flags & 1 != 0 && settings.entries.is_empty()))
                    .then_some(FlowViolation::AcknowledgmentOrder)
            }
            FlowChoice::Credit { stream, amount } => {
                let expected = if stream == 0 {
                    if s.ledger.connection + i64::from(amount) > i64::from(h2::MAX_WINDOW) {
                        Err(ErrorCode::FlowControlError)
                    } else {
                        s.ledger.connection += i64::from(amount);
                        Ok(Credit::Granted)
                    }
                } else {
                    let i = (stream / 2) as usize;
                    if s.ledger.closed[i] {
                        Ok(Credit::Ignored)
                    } else if s.ledger.balance[i] + i64::from(s.ledger.latest) + i64::from(amount)
                        > i64::from(h2::MAX_WINDOW)
                    {
                        Ok(Credit::StreamOverflow)
                    } else {
                        s.ledger.balance[i] += i64::from(amount);
                        Ok(Credit::Granted)
                    }
                };
                let actual = if self.routing == Routing::OmitCredit {
                    None
                } else {
                    Some(
                        s.session
                            .peer_window_update(&WindowUpdate {
                                stream,
                                flags: 0,
                                increment: amount,
                            })
                            .map_err(|e| e.code),
                    )
                };
                (actual.is_some_and(|actual| actual != expected)
                    || s.session.is_done() != expected.is_err()
                    || (stream == 0 && s.session.connection_window() != s.ledger.connection)
                    || (stream != 0
                        && s.session.stream_window(stream)
                            != Some(s.ledger.window((stream / 2) as usize))))
                .then_some(if stream == 0 {
                    FlowViolation::ConnectionCredit
                } else {
                    FlowViolation::StreamCredit
                })
            }
            FlowChoice::Data {
                stream,
                padded,
                end,
            } => {
                let i = (stream / 2) as usize;
                let cost = if padded { 3 } else { 1 };
                let expected = if s.ledger.connection < cost {
                    Some(ErrorCode::FlowControlError)
                } else if s.ledger.closed[i] {
                    Some(ErrorCode::StreamClosed)
                } else if s.ledger.window(i) < cost {
                    Some(ErrorCode::FlowControlError)
                } else {
                    None
                };
                let padding = padded && self.routing != Routing::RemovePadding;
                let payload: &[u8] = if padding { &[1, 42, 0] } else { &[42] };
                let events = feed(
                    &mut s.session,
                    &wire(
                        0,
                        u8::from(end) | if padding { 8 } else { 0 },
                        stream,
                        payload,
                    ),
                );
                let good = match expected {
                    Some(code) => matches!(events.as_slice(), [Err(e)] if e.code == code),
                    None => {
                        matches!(events.as_slice(), [Ok(Event::Data { stream: id, data, end: ended })] if *id == stream && data.as_slice() == [42] && *ended == end)
                    }
                };
                if expected.is_none() {
                    s.ledger.connection -= cost;
                    s.ledger.balance[i] -= cost;
                    if end {
                        s.ledger.frozen[i] = s.ledger.window(i);
                        s.ledger.closed[i] = true;
                    }
                }
                (!good).then_some(FlowViolation::DataDebit)
            }
            FlowChoice::ZeroUpdate(stream) => {
                let events = feed(&mut s.session, &wire(8, 0, stream, &[0; 4]));
                let good = if stream == 0 {
                    matches!(events.as_slice(), [Err(e)] if e.code == ErrorCode::ProtocolError)
                } else {
                    matches!(events.as_slice(), [Ok(Event::StreamError { stream: id, error })] if *id == stream && error.code == ErrorCode::ProtocolError)
                        && !s.session.is_done()
                };
                (!good).then_some(FlowViolation::ErrorScope)
            }
        };
        s.violation = fault;
        if s.violation.is_none() && !s.session.is_done() {
            if s.session.connection_window() != s.ledger.connection {
                s.violation = Some(FlowViolation::DataDebit);
            } else if s.session.peer().initial_window_size != s.ledger.latest {
                s.violation = Some(FlowViolation::SettingsApplied);
            } else if (0..2)
                .any(|i| s.session.stream_window(1 + 2 * i as u32) != Some(s.ledger.window(i)))
            {
                s.violation = Some(match choice {
                    FlowChoice::Ack => FlowViolation::AcknowledgmentOrder,
                    FlowChoice::Data { .. } => FlowViolation::DataDebit,
                    FlowChoice::Credit { .. } => FlowViolation::StreamCredit,
                    _ => FlowViolation::SettingsApplied,
                });
            }
        }
    }
    fn check(&self, s: &FlowState) -> Result<(), FlowViolation> {
        s.violation.map_or(Ok(()), Err)
    }
    fn settled(&self, _: &FlowState) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn directional_flow_obeys_peer_credit_and_acknowledgment_order() {
        for drained in [false, true] {
            let model = Flow {
                routing: Routing::Correct,
                steps: 4,
                drained,
            };
            let report = explore(
                &model,
                Bounds {
                    states: 600_000,
                    depth: 4,
                },
            );
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn routing_mistakes_fail_the_same_flow_contract() {
        for (routing, expected) in [
            (Routing::OmitSettings, FlowViolation::SettingsApplied),
            (
                Routing::OmitAcknowledgment,
                FlowViolation::AcknowledgmentOrder,
            ),
            (Routing::OmitCredit, FlowViolation::ConnectionCredit),
            (Routing::RemovePadding, FlowViolation::DataDebit),
        ] {
            let model = Flow {
                routing,
                steps: 3,
                drained: false,
            };
            let report = explore(
                &model,
                Bounds {
                    states: 100_000,
                    depth: 3,
                },
            );
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{report}");
            };
            assert_eq!(*violation, expected, "{report}");
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }
}

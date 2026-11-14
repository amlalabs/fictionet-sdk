//! RFC 9113's flow control and SETTINGS for one direction of DATA, written
//! from the RFC's text (sections 3.4, 5.1, 5.4.1, 6.5, 6.9, 6.9.1 and
//! 6.9.2), apart from the code: nothing here calls the code it judges.
//!
//! One endpoint, the sender, sends DATA and reads the other's
//! WINDOW_UPDATE and SETTINGS; the other, the receiver, reads DATA and
//! grants credit. An implementation is judged once per direction it takes
//! part in. Each of its steps is a list of [`Step`]s, the frames it read or
//! wrote with what it did about them, and the state it is in after them,
//! seen as this direction's [`View`]: the windows, which streams may still
//! send, the initial window in force and the SETTINGS awaiting an ACK.
//! [`Flow::check`] judges the steps against the rules, each a [`Rule`] of
//! its own, so a broken rule names itself.
//!
//! The rules are those of the TLA+ module this replaces, read from the RFC:
//! each states what a frame read or written must do, given the state before
//! it. Where a rule says what a value becomes, the value is computed here
//! and compared with the implementation's. Where none does, the
//! implementation's value is taken as it is.

/// 2^31 - 1: the largest window (RFC 9113 section 6.9.1).
pub const MAX: i64 = (1 << 31) - 1;
/// The least SETTINGS_MAX_FRAME_SIZE, the frame size before any SETTINGS
/// (section 6.5.2).
pub const FRAME_MIN: i64 = 1 << 14;
/// The largest SETTINGS_MAX_FRAME_SIZE (section 6.5.2).
pub const FRAME_LIMIT: i64 = (1 << 24) - 1;
/// The initial window before any SETTINGS (section 6.9.2).
pub const DEFAULT: i64 = 65_535;

/// The error codes these rules name (section 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Code {
    /// PROTOCOL_ERROR.
    Protocol,
    /// FLOW_CONTROL_ERROR.
    Flow,
    /// FRAME_SIZE_ERROR.
    FrameSize,
    /// STREAM_CLOSED.
    Closed,
    /// Any code these rules do not name.
    Other,
}

/// What an endpoint did about a frame it read.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Verdict {
    /// No error: the frame was acted on, or ignored.
    Taken,
    /// A stream error: RST_STREAM with this code on the frame's stream.
    Stream(Code),
    /// A connection error with this code (section 5.4.1).
    Connection(Code),
}

/// How a SETTINGS frame is malformed (section 6.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Malformed {
    /// Not on stream 0.
    Stream,
    /// A length that is not a multiple of 6.
    Length,
    /// An ACK with a payload.
    AckPayload,
}

/// A frame of this direction, read or written.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Frame {
    /// DATA read by the receiver, `length` its length field: payload, pad
    /// length byte and padding.
    Data { stream: u32, length: i64 },
    /// DATA written by the sender, of `length` bytes.
    Sent { stream: u32, length: i64 },
    /// WINDOW_UPDATE read by the sender (stream 0: the connection).
    WindowUpdate { stream: u32, increment: i64 },
    /// WINDOW_UPDATE written by the receiver.
    Grant { stream: u32, increment: i64 },
    /// A well-formed SETTINGS without ACK read by the sender, its values in
    /// order as `(identifier, value)`.
    Settings(Vec<(u16, u32)>),
    /// A malformed SETTINGS read by the sender.
    Malformed(Malformed),
    /// A SETTINGS ACK read by the receiver, for the SETTINGS it sent.
    Ack,
    /// HEADERS read by the receiver.
    Headers { stream: u32 },
    /// PING read by either endpoint: here, the receiver.
    Ping,
}

/// One frame and what the implementation did about it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Step {
    pub frame: Frame,
    /// For a frame read; [`Verdict::Taken`] for a frame written.
    pub verdict: Verdict,
    /// A SETTINGS ACK was written for it.
    pub ack: bool,
    /// The code of the GOAWAY written for it, if one was.
    pub goaway: Option<Code>,
}

/// The rules, each a property of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// Sections 4.2 and 6.9.1: DATA goes out only within both windows and
    /// the frame size the receiver set, on a stream that may still send,
    /// and takes its length off both windows.
    SendWithinWindows,
    /// Section 6.9: an increment of 0 is a connection error on stream 0
    /// and a stream error on a stream (a stream that can send no more may
    /// ignore it; one on an idle stream is a connection error).
    WindowUpdateZero,
    /// Section 5.1: WINDOW_UPDATE on an idle stream is a connection error.
    WindowUpdateIdle,
    /// Section 6.9.1: the connection window grows by the increment, and
    /// past 2^31 - 1 the connection fails with FLOW_CONTROL_ERROR.
    ConnWindowUpdate,
    /// Sections 6.9 and 6.9.1: a stream's window grows by the increment,
    /// and past 2^31 - 1 the stream, not the connection, ends with
    /// FLOW_CONTROL_ERROR. On a stream that can send no more it is no
    /// error.
    StreamWindowUpdate,
    /// Sections 6.5.2, 6.5.3 and 6.9.2: values apply in order. A value no
    /// endpoint may announce, or an initial window that takes a stream
    /// that may still send past 2^31 - 1, fails the connection with the
    /// code of one of them. Otherwise the last value of each identifier
    /// holds, every stream that may still send moves by the change of
    /// initial window, below zero included, the connection window does
    /// not move, and unknown identifiers change nothing.
    SettingsApplied,
    /// Section 6.5.3: the ACK goes out once every value is applied, and
    /// only then.
    SettingsAcked,
    /// Section 6.5: SETTINGS not on stream 0 is a connection
    /// PROTOCOL_ERROR; a length not a multiple of 6, or an ACK with a
    /// payload, a connection FRAME_SIZE_ERROR. None is acknowledged.
    SettingsFrame,
    /// Section 6.5.3: an ACK settles the oldest SETTINGS awaiting one,
    /// whose values then hold for the sender. An ACK when none is awaited
    /// is not defined by the RFC: ignoring it and failing the connection
    /// with PROTOCOL_ERROR are both allowed.
    AckHandling,
    /// Section 3.4: the first frame after the preface is SETTINGS; any
    /// other is a connection PROTOCOL_ERROR.
    FirstFrameSettings,
    /// Sections 6.9 and 6.9.1: every DATA frame, padding and pad length
    /// byte included, counts against the connection window unless it ends
    /// the connection; one taken counts against its stream's window too.
    DataDebits,
    /// Section 6.9.1: DATA past the connection window is a connection
    /// FLOW_CONTROL_ERROR.
    ConnExcess,
    /// Section 6.9.1: DATA the sender may send is never refused for flow
    /// control: a FLOW_CONTROL_ERROR for DATA within the connection window
    /// means it passed the stream's bound.
    NoFalseFlowError,
    /// Section 6.9.1 lets a receiver refuse DATA past a stream's window,
    /// with a stream or a connection error; checked where the code does.
    StreamExcessRefused,
    /// Section 6.9.1: credit is never 0 and never takes a window past
    /// 2^31 - 1.
    GrantWithinMax,
    /// Sections 6.5.3 and 6.9.2: until the sender acknowledges a smaller
    /// initial window, it may still send under the larger one; the
    /// receiver's bound covers every window the sender may hold.
    BoundCovers,
    /// Section 5.4.1: a connection error is answered with GOAWAY carrying
    /// its code.
    ConnErrorGoaway,
}

impl Rule {
    /// Every rule.
    pub const ALL: &[Rule] = &[
        Rule::SendWithinWindows,
        Rule::WindowUpdateZero,
        Rule::WindowUpdateIdle,
        Rule::ConnWindowUpdate,
        Rule::StreamWindowUpdate,
        Rule::SettingsApplied,
        Rule::SettingsAcked,
        Rule::SettingsFrame,
        Rule::AckHandling,
        Rule::FirstFrameSettings,
        Rule::DataDebits,
        Rule::ConnExcess,
        Rule::NoFalseFlowError,
        Rule::StreamExcessRefused,
        Rule::GrantWithinMax,
        Rule::BoundCovers,
        Rule::ConnErrorGoaway,
    ];
}

/// One stream as an implementation holds it, in this direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StreamView {
    /// The sender's window. `None` once the implementation holds no
    /// window for the stream: these rules then keep the last one.
    pub win: Option<i64>,
    /// The most the receiver lets the stream carry. `None` as for `win`.
    pub bound: Option<i64>,
    /// The sender may still send DATA on it.
    pub active: bool,
    /// It has left idle.
    pub known: bool,
}

/// This direction's state as an implementation holds it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct View {
    /// The connection window, as the sender keeps it.
    pub conn: i64,
    /// Every stream the exploration may name, in any order.
    pub streams: Vec<(u32, StreamView)>,
    /// SETTINGS_INITIAL_WINDOW_SIZE the sender took last.
    pub init: i64,
    /// Initial windows announced to the sender that it has not
    /// acknowledged, oldest first.
    pub pending: Vec<i64>,
    /// The initial window it acknowledged last. `None` where the
    /// implementation does not keep it: these rules then keep it.
    pub acked: Option<i64>,
    /// SETTINGS_MAX_FRAME_SIZE the sender took last.
    pub frame_max: i64,
    /// The peer's first SETTINGS was read.
    pub settled: bool,
}

/// One stream as these rules hold it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Stream {
    win: i64,
    bound: i64,
    active: bool,
    known: bool,
}

const IDLE: Stream = Stream {
    win: 0,
    bound: 0,
    active: false,
    known: false,
};

/// The rules that set a value in one step, in order: the value must then be
/// what they make it.
#[derive(Clone, Debug, Default)]
struct Set {
    by: Vec<Rule>,
}

impl Set {
    fn by(&mut self, rule: Rule) {
        self.by.push(rule);
    }
    fn free(&mut self) {
        self.by.clear();
    }
    /// The rule to blame when the value is not what they made it: the
    /// first of them that is checked.
    fn blame(&self, rules: &[Rule]) -> Option<Rule> {
        self.by.iter().copied().find(|rule| rules.contains(rule))
    }
}

/// What one step set, value by value.
#[derive(Default)]
struct Sets {
    conn: Set,
    init: Set,
    frame_max: Set,
    pending: Set,
    acked: Set,
    win: Vec<(u32, Set)>,
    bound: Vec<(u32, Set)>,
}

fn set_of(sets: &mut Vec<(u32, Set)>, stream: u32) -> &mut Set {
    let at = match sets.iter().position(|(id, _)| *id == stream) {
        Some(at) => at,
        None => {
            sets.push((stream, Set::default()));
            sets.len() - 1
        }
    };
    &mut sets[at].1
}

/// One direction of RFC 9113 flow control: the state the rules keep, which
/// follows the implementation's [`View`] after every step.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Flow {
    conn: i64,
    streams: Vec<(u32, Stream)>,
    init: i64,
    pending: Vec<i64>,
    acked: i64,
    frame_max: i64,
    settled: bool,
}

impl Flow {
    /// The rules, from the implementation's state at the start. Where it
    /// keeps no window or acknowledged initial window, the start has none
    /// sent: 0, and [`DEFAULT`].
    pub fn new(view: &View) -> Self {
        let mut flow = Flow {
            conn: view.conn,
            streams: Vec::new(),
            init: view.init,
            pending: Vec::new(),
            acked: DEFAULT,
            frame_max: view.frame_max,
            settled: view.settled,
        };
        flow.take(view);
        flow
    }

    /// Judges `steps`, in order, then takes `after`, the implementation's
    /// state behind them. Only `rules` are checked; a value one of them
    /// sets that the implementation does not hold after the steps breaks
    /// the first rule that set it.
    pub fn check(&mut self, steps: &[Step], after: &View, rules: &[Rule]) -> Result<(), Rule> {
        let mut sets = Sets::default();
        for step in steps {
            self.judge(step, after, rules, &mut sets)?;
        }
        self.compare(after, rules, &sets)?;
        self.take(after);
        if rules.contains(&Rule::BoundCovers) {
            self.covers()?;
        }
        Ok(())
    }

    fn stream(&self, id: u32) -> Stream {
        self.streams
            .iter()
            .find(|(s, _)| *s == id)
            .map_or(IDLE, |(_, stream)| *stream)
    }

    fn stream_mut(&mut self, id: u32) -> &mut Stream {
        let at = match self.streams.iter().position(|(s, _)| *s == id) {
            Some(at) => at,
            None => {
                self.streams.push((id, IDLE));
                self.streams.len() - 1
            }
        };
        &mut self.streams[at].1
    }

    /// Takes the implementation's values; keeps its own where the
    /// implementation holds none.
    fn take(&mut self, view: &View) {
        self.conn = view.conn;
        self.init = view.init;
        self.pending = view.pending.clone();
        if let Some(acked) = view.acked {
            self.acked = acked;
        }
        self.frame_max = view.frame_max;
        self.settled = view.settled;
        for &(id, seen) in &view.streams {
            let stream = self.stream_mut(id);
            stream.active = seen.active;
            stream.known = seen.known;
            if let Some(win) = seen.win {
                stream.win = win;
            }
            if let Some(bound) = seen.bound {
                stream.bound = bound;
            }
        }
        self.streams.sort_unstable_by_key(|(id, _)| *id);
    }

    /// A value no rule sets in this step takes the implementation's value
    /// after it.
    fn free_stream(&mut self, id: u32, after: &View, sets: &mut Sets) {
        set_of(&mut sets.win, id).free();
        set_of(&mut sets.bound, id).free();
        if let Some((_, seen)) = after.streams.iter().find(|(s, _)| *s == id) {
            let stream = self.stream_mut(id);
            if let Some(win) = seen.win {
                stream.win = win;
            }
            if let Some(bound) = seen.bound {
                stream.bound = bound;
            }
        }
    }

    fn judge(
        &mut self,
        step: &Step,
        after: &View,
        rules: &[Rule],
        sets: &mut Sets,
    ) -> Result<(), Rule> {
        let check = |rule: Rule, holds: bool| -> Result<(), Rule> {
            if rules.contains(&rule) && !holds {
                Err(rule)
            } else {
                Ok(())
            }
        };
        let v = step.verdict;
        let failed = matches!(v, Verdict::Connection(_));
        if let Verdict::Connection(code) = v {
            check(Rule::ConnErrorGoaway, step.goaway == Some(code))?;
        }
        match &step.frame {
            &Frame::Data { stream, length: n } => {
                if !self.settled {
                    return check(
                        Rule::FirstFrameSettings,
                        v == Verdict::Connection(Code::Protocol),
                    );
                }
                let s = self.stream(stream);
                let flow = matches!(
                    v,
                    Verdict::Stream(Code::Flow) | Verdict::Connection(Code::Flow)
                );
                check(
                    Rule::ConnExcess,
                    n <= self.conn || v == Verdict::Connection(Code::Flow),
                )?;
                check(
                    Rule::NoFalseFlowError,
                    !flow || n > self.conn || n > s.bound,
                )?;
                check(
                    Rule::StreamExcessRefused,
                    !(s.active && n <= self.conn && n > s.bound) || flow,
                )?;
                if failed {
                    return Ok(());
                }
                self.conn -= n;
                sets.conn.by(Rule::DataDebits);
                if v == Verdict::Taken {
                    let s = self.stream_mut(stream);
                    s.win -= n;
                    s.bound -= n;
                    set_of(&mut sets.win, stream).by(Rule::DataDebits);
                    set_of(&mut sets.bound, stream).by(Rule::DataDebits);
                } else {
                    self.free_stream(stream, after, sets);
                }
            }
            &Frame::Sent { stream, length: n } => {
                if n == 0 {
                    return Ok(());
                }
                let s = self.stream(stream);
                check(
                    Rule::SendWithinWindows,
                    s.active && n <= self.conn && n <= s.win && n <= self.frame_max,
                )?;
                self.conn -= n;
                self.stream_mut(stream).win -= n;
                sets.conn.by(Rule::SendWithinWindows);
                set_of(&mut sets.win, stream).by(Rule::SendWithinWindows);
            }
            &Frame::WindowUpdate {
                stream,
                increment: inc,
            } => {
                if !self.settled {
                    return check(
                        Rule::FirstFrameSettings,
                        v == Verdict::Connection(Code::Protocol),
                    );
                }
                let s = self.stream(stream);
                if inc == 0 {
                    let allowed = if stream == 0 {
                        v == Verdict::Connection(Code::Protocol)
                    } else {
                        v == Verdict::Stream(Code::Protocol)
                            || (v == Verdict::Taken && !s.active)
                            || (v == Verdict::Connection(Code::Protocol) && !s.known)
                    };
                    check(Rule::WindowUpdateZero, allowed)?;
                }
                if stream != 0 && !s.known {
                    check(
                        Rule::WindowUpdateIdle,
                        v == Verdict::Connection(Code::Protocol),
                    )?;
                }
                if stream == 0 && inc > 0 {
                    if self.conn + inc > MAX {
                        check(Rule::ConnWindowUpdate, v == Verdict::Connection(Code::Flow))?;
                    } else {
                        check(Rule::ConnWindowUpdate, v == Verdict::Taken)?;
                        self.conn += inc;
                        sets.conn.by(Rule::ConnWindowUpdate);
                    }
                }
                if stream != 0 && inc > 0 && s.known {
                    check(Rule::StreamWindowUpdate, !failed)?;
                    if s.active {
                        if s.win + inc > MAX {
                            check(Rule::StreamWindowUpdate, v == Verdict::Stream(Code::Flow))?;
                        } else {
                            check(Rule::StreamWindowUpdate, v == Verdict::Taken)?;
                            self.stream_mut(stream).win += inc;
                            set_of(&mut sets.win, stream).by(Rule::StreamWindowUpdate);
                        }
                    }
                }
                if matches!(v, Verdict::Stream(_)) {
                    self.free_stream(stream, after, sets);
                }
            }
            &Frame::Grant {
                stream,
                increment: inc,
            } => {
                check(Rule::GrantWithinMax, inc > 0)?;
                if stream == 0 {
                    self.conn += inc;
                    check(Rule::GrantWithinMax, self.conn <= MAX)?;
                    sets.conn.by(Rule::GrantWithinMax);
                } else {
                    let s = self.stream_mut(stream);
                    s.bound += inc;
                    let within = s.bound <= MAX;
                    check(Rule::GrantWithinMax, within)?;
                    set_of(&mut sets.bound, stream).by(Rule::GrantWithinMax);
                }
            }
            Frame::Settings(values) => {
                check(Rule::SettingsAcked, step.ack == (v == Verdict::Taken))?;
                let errors = self.errors(values);
                if errors.is_empty() {
                    check(Rule::SettingsApplied, v == Verdict::Taken)?;
                    let init = last(values, 4, |x| i64::from(x) <= MAX).unwrap_or(self.init);
                    let frame_max = last(values, 5, |_| true).unwrap_or(self.frame_max);
                    let change = init - self.init;
                    for (id, stream) in &mut self.streams {
                        if stream.active {
                            stream.win += change;
                            set_of(&mut sets.win, *id).by(Rule::SettingsApplied);
                        }
                    }
                    self.init = init;
                    self.frame_max = frame_max;
                    sets.init.by(Rule::SettingsApplied);
                    sets.frame_max.by(Rule::SettingsApplied);
                    sets.conn.by(Rule::SettingsApplied);
                } else {
                    let allowed = matches!(v, Verdict::Connection(code) if errors.contains(&code));
                    check(Rule::SettingsApplied, allowed)?;
                }
            }
            &Frame::Malformed(bad) => {
                let code = match bad {
                    Malformed::Stream => Code::Protocol,
                    Malformed::Length | Malformed::AckPayload => Code::FrameSize,
                };
                check(
                    Rule::SettingsFrame,
                    v == Verdict::Connection(code) && !step.ack,
                )?;
            }
            Frame::Ack => {
                if !self.settled {
                    return check(
                        Rule::FirstFrameSettings,
                        v == Verdict::Connection(Code::Protocol),
                    );
                }
                if self.pending.is_empty() {
                    check(
                        Rule::AckHandling,
                        matches!(v, Verdict::Taken | Verdict::Connection(Code::Protocol)),
                    )?;
                } else {
                    check(Rule::AckHandling, v == Verdict::Taken)?;
                    self.acked = self.pending.remove(0);
                    sets.pending.by(Rule::AckHandling);
                    sets.acked.by(Rule::AckHandling);
                }
            }
            &Frame::Headers { stream } => {
                if !self.settled {
                    return check(
                        Rule::FirstFrameSettings,
                        v == Verdict::Connection(Code::Protocol),
                    );
                }
                // A stream that opens takes its windows from the
                // implementation: no rule here sets them.
                self.free_stream(stream, after, sets);
            }
            Frame::Ping => {
                if !self.settled {
                    return check(
                        Rule::FirstFrameSettings,
                        v == Verdict::Connection(Code::Protocol),
                    );
                }
            }
        }
        Ok(())
    }

    /// Section 6.5.2: the codes of the values no endpoint may announce;
    /// section 6.9.2: FLOW_CONTROL_ERROR if an initial window takes a
    /// stream that may still send past 2^31 - 1.
    fn errors(&self, values: &[(u16, u32)]) -> Vec<Code> {
        let mut errors = Vec::new();
        for &(id, value) in values {
            let value = i64::from(value);
            let invalid = match id {
                2 if value > 1 => Some(Code::Protocol),
                4 if value > MAX => Some(Code::Flow),
                5 if !(FRAME_MIN..=FRAME_LIMIT).contains(&value) => Some(Code::Protocol),
                _ => None,
            };
            errors.extend(invalid);
            if id == 4
                && value <= MAX
                && self
                    .streams
                    .iter()
                    .any(|(_, s)| s.active && s.win + (value - self.init) > MAX)
            {
                errors.push(Code::Flow);
            }
        }
        errors
    }

    /// Values set in the step must be the implementation's after it.
    fn compare(&self, after: &View, rules: &[Rule], sets: &Sets) -> Result<(), Rule> {
        let differs = |set: &Set, same: bool| match set.blame(rules) {
            Some(rule) if !same => Err(rule),
            _ => Ok(()),
        };
        differs(&sets.conn, self.conn == after.conn)?;
        differs(&sets.init, self.init == after.init)?;
        differs(&sets.frame_max, self.frame_max == after.frame_max)?;
        differs(&sets.pending, self.pending == after.pending)?;
        differs(
            &sets.acked,
            after.acked.is_none_or(|acked| acked == self.acked),
        )?;
        for &(id, seen) in &after.streams {
            let stream = self.stream(id);
            if let Some(set) = sets.win.iter().find(|(s, _)| *s == id) {
                differs(&set.1, seen.win.is_none_or(|win| win == stream.win))?;
            }
            if let Some(set) = sets.bound.iter().find(|(s, _)| *s == id) {
                differs(&set.1, seen.bound.is_none_or(|bound| bound == stream.bound))?;
            }
        }
        Ok(())
    }

    /// [`Rule::BoundCovers`] on the state the rules now hold.
    fn covers(&self) -> Result<(), Rule> {
        let slack = self.pending.iter().copied().fold(self.acked, i64::max);
        let covered = self
            .streams
            .iter()
            .all(|(_, s)| !s.active || s.bound >= s.win + (slack - self.init));
        if covered {
            Ok(())
        } else {
            Err(Rule::BoundCovers)
        }
    }
}

/// The last value for identifier `id` in `values` that `keep` keeps.
fn last(values: &[(u16, u32)], id: u16, keep: impl Fn(u32) -> bool) -> Option<i64> {
    values
        .iter()
        .rev()
        .find(|&&(i, value)| i == id && keep(value))
        .map(|&(_, value)| i64::from(value))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn view(conn: i64, win: i64, active: bool) -> View {
        View {
            conn,
            streams: vec![(
                1,
                StreamView {
                    win: Some(win),
                    bound: Some(win),
                    active,
                    known: true,
                },
            )],
            init: DEFAULT,
            pending: Vec::new(),
            acked: None,
            frame_max: FRAME_MIN,
            settled: true,
        }
    }

    fn step(frame: Frame, verdict: Verdict) -> Step {
        Step {
            frame,
            verdict,
            ack: false,
            goaway: match verdict {
                Verdict::Connection(code) => Some(code),
                _ => None,
            },
        }
    }

    #[test]
    fn data_takes_its_length_off_both_windows() {
        let mut flow = Flow::new(&view(10, 10, true));
        let data = step(
            Frame::Data {
                stream: 1,
                length: 4,
            },
            Verdict::Taken,
        );
        assert_eq!(
            flow.clone()
                .check(std::slice::from_ref(&data), &view(6, 6, true), Rule::ALL),
            Ok(())
        );
        assert_eq!(
            flow.check(&[data], &view(7, 6, true), Rule::ALL),
            Err(Rule::DataDebits)
        );
    }

    #[test]
    fn credit_landing_on_the_maximum_is_taken_and_one_past_it_is_not() {
        let flow = Flow::new(&view(10, MAX - 5, true));
        let update = |increment, verdict| {
            step(
                Frame::WindowUpdate {
                    stream: 1,
                    increment,
                },
                verdict,
            )
        };
        assert_eq!(
            flow.clone().check(
                &[update(5, Verdict::Taken)],
                &view(10, MAX, true),
                Rule::ALL
            ),
            Ok(())
        );
        assert_eq!(
            flow.clone().check(
                &[update(6, Verdict::Taken)],
                &view(10, MAX - 5, true),
                Rule::ALL
            ),
            Err(Rule::StreamWindowUpdate)
        );
        assert_eq!(
            flow.clone().check(
                &[update(6, Verdict::Connection(Code::Flow))],
                &view(10, MAX - 5, true),
                Rule::ALL
            ),
            Err(Rule::StreamWindowUpdate)
        );
    }

    #[test]
    fn a_connection_error_without_its_goaway_breaks_the_goaway_rule() {
        let mut flow = Flow::new(&view(1, 1, true));
        let mut data = step(
            Frame::Data {
                stream: 1,
                length: 2,
            },
            Verdict::Connection(Code::Flow),
        );
        data.goaway = None;
        assert_eq!(
            flow.check(&[data], &view(1, 1, true), Rule::ALL),
            Err(Rule::ConnErrorGoaway)
        );
    }
}

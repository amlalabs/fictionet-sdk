//! What the RFCs let a server answer to a step, given what came before it.

use std::collections::{BTreeMap, BTreeSet};

use super::cipher;
use super::passages::{self as p, Passage};
use super::step::{Ask, Fault, Kind, Method, Port, Reply, Run, Share, Step, far};
use super::transcript::{Answer, Known};
use super::wire::Suite;

/// How many logins may fail in one connection. Every server is set to it.
pub const ATTEMPTS: u64 = 6;

/// What a server may do, and the passage that says so.
pub struct Rule {
    pub passage: &'static Passage,
    /// The answers it may give; a server that gives none of them must end the
    /// connection.
    pub answers: Vec<Vec<Answer>>,
    /// Whether it may end the connection.
    pub may_end: bool,
}

fn answer(passage: &'static Passage, answers: &[Answer]) -> Rule {
    Rule {
        passage,
        answers: vec![answers.to_vec()],
        may_end: false,
    }
}

const fn must_end(passage: &'static Passage) -> Rule {
    Rule {
        passage,
        answers: Vec::new(),
        may_end: true,
    }
}

/// The client breaks `passage`, and no text says what the server does then:
/// it may end the connection, say that it does not know the message, refuse
/// or be silent. To act on the message is not among them.
fn broken(passage: &'static Passage) -> Rule {
    Rule {
        passage,
        answers: vec![vec![Answer::Unimplemented], Vec::new()],
        may_end: true,
    }
}

impl Rule {
    fn or(mut self, answer: Answer) -> Self {
        self.answers.push(vec![answer]);
        self
    }

    const fn or_end(mut self) -> Self {
        self.may_end = true;
        self
    }
}

/// How far the key exchange is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exchange {
    /// No KEXINIT has come yet in this connection.
    Before,
    /// `KEXDH_INIT` is next, after a wrong guess if `skip`.
    Share {
        skip: bool,
    },
    /// NEWKEYS is next.
    Keys,
    Over,
}

/// What the client has put into a channel.
#[derive(Default)]
pub struct Channel {
    pub run: Option<Run>,
    pub input: Vec<u8>,
    eof: bool,
    closed: bool,
    /// The client broke a rule here, so what comes out is open.
    pub unclear: bool,
    /// The channel at the other end of the connection, when this is one to a
    /// port that the client had forwarded.
    pub far: Option<u32>,
}

/// The connection as the RFCs see it, from the script and the answers.
#[allow(
    clippy::struct_excessive_bools,
    reason = "each is a fact of its own about the connection"
)]
pub struct State {
    suite: Suite,
    /// Whether strict key exchange is possible until the client's first
    /// KEXINIT has come.
    may_be_strict: bool,
    exchange: Exchange,
    /// The first exchange is still going on.
    first: bool,
    /// Both sides offered strict key exchange. The servers always do.
    strict: bool,
    /// Whether a packet came before the KEXINIT.
    early: bool,
    service: bool,
    /// The user and the service of the latest login request.
    asked: Option<(bool, bool)>,
    logged_in: bool,
    /// How many logins failed: those that every server must count, and with
    /// them the requests that may be no attempts, `none` and the questions
    /// whether a key would do.
    pub failed: (u64, u64),
    /// The ports that the client had forwarded.
    forwards: BTreeSet<Port>,
    pub channels: BTreeMap<u32, Channel>,
}

/// The place of the MAC lists in KEXINIT.
const MACS: std::ops::RangeInclusive<usize> = 4..=5;

impl State {
    pub const fn new(suite: Suite, may_be_strict: bool) -> Self {
        Self {
            suite,
            may_be_strict,
            exchange: Exchange::Before,
            first: true,
            strict: false,
            early: false,
            service: false,
            asked: None,
            logged_in: false,
            failed: (0, 0),
            forwards: BTreeSet::new(),
            channels: BTreeMap::new(),
        }
    }

    /// Whether the client left the protocol with this step, so that nothing
    /// says what its later steps mean.
    pub fn astray(&self, step: Step, fault: Fault) -> bool {
        let exchange = matches!(step, Step::KexInit { .. } | Step::DhInit(_) | Step::NewKeys);
        let generic = match step {
            Step::Ignore | Step::Debug | Step::Unimplemented | Step::Disconnect => true,
            Step::Unknown(number) => number < 50,
            _ => exchange,
        };
        let guess = self.exchange == Exchange::Share { skip: true };
        fault != Fault::None
            || (step == Step::NewKeys && self.exchange != Exchange::Keys)
            || (guess && !matches!(step, Step::DhInit(_)))
            || (self.exchange != Exchange::Over && !generic)
    }

    /// Whether so many logins have failed that the server may end the
    /// connection.
    pub const fn may_refuse(&self) -> bool {
        !self.logged_in && self.failed.1 >= ATTEMPTS
    }

    /// The rule for `step`, which the client sends knowing `known` of its
    /// channel.
    pub fn rule(&self, step: Step, fault: Fault, known: Known) -> Rule {
        let exchange = matches!(step, Step::KexInit { .. } | Step::DhInit(_) | Step::NewKeys);
        let skip = self.exchange == Exchange::Share { skip: true };
        if self.first && self.strict && !exchange && !skip {
            return must_end(p::STRICT);
        }
        if self.failed.0 > ATTEMPTS {
            return must_end(p::AUTH_ATTEMPTS);
        }
        let normal = self.well_formed(step, known);
        match fault {
            Fault::None => normal,
            Fault::Cut(_) => refused(step, broken(p::PACKET)),
            // What a message holds past its fields has no meaning, and no
            // text says that the message has none then.
            Fault::Longer(_) => {
                let mut rule = refused(step, broken(p::PACKET));
                rule.answers.extend(normal.answers);
                rule
            }
        }
    }

    fn well_formed(&self, step: Step, known: Known) -> Rule {
        if self.exchange == (Exchange::Share { skip: true }) {
            return match step {
                Step::DhInit(_) => answer(p::WRONG_GUESS, &[]),
                _ => broken(p::GUESS_FOLLOWS),
            };
        }
        match step {
            Step::KexInit { strict, lacks, .. } => self.kexinit(strict, lacks),
            Step::DhInit(share) => match (self.exchange, share) {
                (Exchange::Share { .. }, Share::Good) => {
                    answer(p::SHARE_REPLY, &[Answer::DhReply, Answer::NewKeys])
                }
                (Exchange::Share { .. }, _) => must_end(p::SHARE_RANGE),
                _ => self.stray(p::STRAY),
            },
            Step::NewKeys => match self.exchange {
                Exchange::Keys => answer(p::NEW_KEYS, &[]),
                _ => self.stray(p::NEW_KEYS),
            },
            Step::Disconnect => must_end(p::DISCONNECT),
            Step::Ignore => answer(p::IGNORE, &[]),
            Step::Debug => answer(p::DEBUG, &[]),
            Step::Unimplemented => answer(p::UNIMPLEMENTED, &[]),
            // With strict key exchange the client must end the connection at
            // this answer. Our reading of the draft: a server may wait for
            // the client's first KEXINIT, which rules that out, also when it
            // never comes.
            Step::Unknown(..50) if self.exchange == Exchange::Before && self.may_be_strict => {
                answer(p::STRICT, &[]).or(Answer::Unimplemented)
            }
            Step::Unknown(..50) => answer(p::UNIMPLEMENTED, &[Answer::Unimplemented]),
            _ if self.exchange != Exchange::Over => broken(p::IN_EXCHANGE),
            Step::ServerOnly(31) => broken(p::STRAY),
            Step::ServerOnly(6) => broken(p::SERVICE_ONCE),
            Step::Service(name) => self.service(name),
            Step::Auth {
                user,
                service,
                method,
            } => self.auth(user, service, method),
            Step::Unknown(50..80) if self.logged_in => {
                answer(p::AUTH_LATE, &[]).or(Answer::Unimplemented)
            }
            Step::Unknown(50..80) => answer(p::UNIMPLEMENTED, &[Answer::Unimplemented]),
            Step::ServerOnly(_) => broken(p::AUTH_SERVER_ONLY),
            _ if !self.logged_in => must_end(p::AUTH_FIRST),
            Step::Unknown(_) => answer(p::UNIMPLEMENTED, &[Answer::Unimplemented]),
            _ => self.connection(step, known),
        }
    }

    /// A message of a key exchange that is not due.
    fn stray(&self, passage: &'static Passage) -> Rule {
        if self.first && self.strict {
            must_end(p::STRICT_ONCE)
        } else {
            broken(passage)
        }
    }

    fn kexinit(&self, strict: bool, lacks: Option<usize>) -> Rule {
        if !matches!(self.exchange, Exchange::Before | Exchange::Over) {
            return self.stray(p::IN_EXCHANGE);
        }
        if self.first && strict && self.early {
            return must_end(p::STRICT_FIRST);
        }
        // The server's own first KEXINIT may come at any time, and the judge
        // looks for it by itself.
        let begins = if self.first {
            answer(p::BOTH_KEXINIT, &[])
        } else {
            answer(p::EXCHANGE_AGAIN, &[Answer::KexInit])
        };
        match lacks {
            None => begins,
            // These ciphers have a MAC of their own, and the list for it is
            // not used.
            Some(place) if MACS.contains(&place) && self.suite.cipher != cipher::CTR => Rule {
                passage: p::NO_ALGORITHM,
                ..begins.or_end()
            },
            Some(_) => must_end(p::NO_ALGORITHM),
        }
    }

    fn service(&self, name: &str) -> Rule {
        match name {
            _ if self.service => broken(p::SERVICE_ONCE).or(Answer::Service),
            "ssh-userauth" => answer(p::SERVICE, &[Answer::Service]),
            _ => must_end(p::SERVICE_REJECTED),
        }
    }

    fn auth(&self, user: bool, service: bool, method: Method) -> Rule {
        if self.logged_in {
            return broken(p::AUTH_LATE);
        }
        if !self.service {
            return broken(p::SERVICE_ONCE).or(Answer::AuthFailure);
        }
        let refuse = |passage| answer(passage, &[Answer::AuthFailure]);
        let rule = match method {
            _ if !service => refuse(p::AUTH_SERVICE).or_end(),
            _ if !user => refuse(p::AUTH_USER).or_end(),
            Method::None => refuse(p::AUTH_NONE),
            Method::Password => refuse(p::AUTH_PASSWORD),
            Method::Query => answer(p::AUTH_QUERY, &[Answer::KeyOk]),
            Method::QueryStranger => refuse(p::AUTH_QUERY),
            Method::Signed => answer(p::AUTH_KEY, &[Answer::AuthSuccess]),
            Method::SignedWrong | Method::SignedStranger => refuse(p::AUTH_KEY),
            Method::Unknown => refuse(p::AUTH_UNKNOWN),
        };
        let changed = self.asked.is_some_and(|asked| asked != (user, service));
        if changed && !rule.may_end {
            let passage = p::AUTH_CHANGE;
            return Rule { passage, ..rule }.or_end();
        }
        if rule.answers == [[Answer::AuthFailure]] && self.failed.1 + 1 >= ATTEMPTS {
            let passage = p::AUTH_ATTEMPTS;
            return Rule { passage, ..rule }.or_end();
        }
        rule
    }

    /// RFC 4254 section 7.1.
    fn global(&self, ask: Ask) -> Rule {
        let good = Answer::Global(true);
        match ask {
            Ask::Unknown => answer(p::GLOBAL_UNKNOWN, &[Answer::Global(false)]),
            Ask::Forward(Port::Low) => answer(p::FORWARD_LOW, &[Answer::Global(false)]),
            Ask::Forward(Port::Picked) => answer(p::FORWARD_PICKED, &[Answer::Bound]),
            // No text says what a request for the same again gets.
            Ask::Forward(port) if self.forwards.contains(&port) => {
                answer(p::GLOBAL, &[good]).or(Answer::Global(false))
            }
            Ask::Forward(_) => answer(p::FORWARD, &[good]),
            Ask::Cancel(port) if self.forwards.contains(&port) => {
                answer(p::FORWARD_CANCEL, &[good])
            }
            // Nor what one to cancel nothing gets.
            Ask::Cancel(_) => answer(p::GLOBAL, &[good]).or(Answer::Global(false)),
        }
    }

    /// RFC 4254, once the client has logged in.
    fn connection(&self, step: Step, known: Known) -> Rule {
        match step {
            Step::Global {
                want_reply: false, ..
            } => answer(p::GLOBAL, &[]),
            Step::Global { ask, .. } => self.global(ask),
            Step::Open { kind, .. } => {
                if kind == Kind::Unknown {
                    return answer(p::OPEN_UNKNOWN, &[Answer::NotOpened(3)]);
                }
                if let Kind::Forward(port) = kind
                    && self.forwards.contains(&port)
                {
                    return answer(p::DIRECT, &[Answer::Opened]);
                }
                let opens = match kind {
                    // Nobody listens there.
                    Kind::Forward(_) => Rule {
                        passage: p::DIRECT,
                        answers: Vec::new(),
                        may_end: false,
                    },
                    _ => answer(p::OPEN, &[Answer::Opened]),
                };
                (1..=4).fold(opens, |rule, reason| rule.or(Answer::NotOpened(reason)))
            }
            Step::Unasked(_, Reply::Global(_)) => broken(p::GLOBAL),
            Step::Unasked(_, Reply::Open(_)) => broken(p::OPEN),
            _ => {
                let channel = step.channel().and_then(|number| self.channels.get(&number));
                match channel {
                    None => refused(step, broken(p::CHANNEL_NUMBER)),
                    Some(channel) if channel.closed => refused(step, broken(p::CLOSED)),
                    Some(channel) => in_channel(channel, step, known),
                }
            }
        }
    }

    /// Takes in that the server answered `answers` to `step`.
    pub fn apply(&mut self, step: Step, known: Known, answers: &[Answer]) {
        let due = self.exchange;
        self.early = true;
        match step {
            Step::KexInit {
                strict, follows, ..
            } if matches!(due, Exchange::Before | Exchange::Over) => {
                self.strict |= self.first && strict;
                let skip = follows && !self.suite.guesses_right();
                self.exchange = Exchange::Share { skip };
            }
            Step::DhInit(_) => match due {
                Exchange::Share { skip: true } => {
                    self.exchange = Exchange::Share { skip: false };
                }
                Exchange::Share { skip: false } => self.exchange = Exchange::Keys,
                _ => {}
            },
            Step::NewKeys if due == Exchange::Keys => {
                self.exchange = Exchange::Over;
                self.first = false;
            }
            Step::Service(_) => self.service |= answers == [Answer::Service],
            Step::Auth {
                user,
                service,
                method,
            } => {
                self.asked = Some((user, service));
                if answers == [Answer::AuthFailure] {
                    let sure = !matches!(method, Method::None | Method::QueryStranger);
                    self.failed.0 += u64::from(sure);
                    self.failed.1 += 1;
                }
                self.logged_in |= answers == [Answer::AuthSuccess];
            }
            Step::Global { ask, want_reply } => match ask {
                // Without the reply the client does not learn the port.
                Ask::Forward(Port::Low) | Ask::Unknown => {}
                Ask::Forward(Port::Picked) if !want_reply => {}
                Ask::Forward(port) => {
                    self.forwards.insert(port);
                }
                Ask::Cancel(port) => {
                    self.forwards.remove(&port);
                }
            },
            Step::Open { channel, kind, .. } if answers == [Answer::Opened] => {
                let open = |far| Channel {
                    far,
                    ..Channel::default()
                };
                let connected = matches!(kind, Kind::Forward(_));
                self.channels
                    .insert(channel, open(connected.then_some(far(channel))));
                if connected {
                    self.channels.insert(far(channel), open(Some(channel)));
                }
            }
            _ => {
                let channel = step.channel();
                if let Some(channel) = channel.and_then(|number| self.channels.get_mut(&number)) {
                    channel.apply(step, known, answers);
                }
            }
        }
    }
}

/// `rule`, and the answer that refuses what `step` asks for.
fn refused(step: Step, rule: Rule) -> Rule {
    match step {
        Step::Auth { .. } => rule.or(Answer::AuthFailure),
        Step::Global { .. } => rule.or(Answer::Global(false)),
        Step::Open { .. } => (1..=4).fold(rule, |rule, reason| rule.or(Answer::NotOpened(reason))),
        Step::Run(..) | Step::Request { .. } | Step::Env(_) => rule.or(Answer::Request(false)),
        _ => rule,
    }
}

/// The rule for a step on a channel that is open.
fn in_channel(channel: &Channel, step: Step, known: Known) -> Rule {
    let asks = |passage, good| answer(passage, &[Answer::Request(good)]);
    let rule = match step {
        Step::Run(..) | Step::Env(_) if channel.far.is_some() => asks(p::REQUEST_UNKNOWN, false),
        Step::Run(_, Run::NoSubsystem) => asks(p::REQUEST_UNKNOWN, false),
        Step::Run(..) if channel.run.is_some() => asks(p::ONE_PROGRAM, false),
        Step::Run(..) => asks(p::REQUEST, true),
        Step::Env(_) => asks(p::REQUEST, true).or(Answer::Request(false)),
        Step::Request { want_reply, .. } if want_reply => asks(p::REQUEST_UNKNOWN, false),
        Step::Request { .. } => return answer(p::REQUEST, &[]),
        Step::WindowChange(_) => return answer(p::WINDOW_CHANGE, &[]),
        Step::Data { len, .. } => return data(channel, len, known, answer(p::WINDOW, &[])),
        // Nothing says what a client's extended data is for.
        Step::Extended { len, .. } => return data(channel, len, known, broken(p::DATA_TYPES)),
        Step::Adjust(_, octets) if known.granted + u64::from(octets) > u64::from(u32::MAX) => {
            return broken(p::WINDOW_LIMIT);
        }
        Step::Adjust(..) => return answer(p::WINDOW, &[]),
        Step::Eof(_) if channel.eof => return broken(p::EOF),
        Step::Eof(_) => return answer(p::EOF, &[]),
        Step::Close(_) => return answer(p::CLOSE, &[]),
        _ => return broken(p::REQUEST),
    };
    if known.closed {
        // The server sent its CLOSE before it had answered.
        return Rule {
            passage: p::CLOSED,
            answers: vec![
                vec![Answer::Request(false)],
                vec![Answer::Request(true)],
                Vec::new(),
            ],
            may_end: false,
        };
    }
    rule
}

fn data(channel: &Channel, len: u32, known: Known, rule: Rule) -> Rule {
    if channel.eof {
        broken(p::EOF)
    } else if u64::from(len) > known.room {
        broken(p::WINDOW)
    } else if len > known.most {
        broken(p::MOST_DATA)
    } else {
        rule
    }
}

impl Channel {
    fn apply(&mut self, step: Step, known: Known, answers: &[Answer]) {
        if !in_channel(self, step, known).may_end {
            match step {
                Step::Run(_, run) if answers == [Answer::Request(true)] => self.run = Some(run),
                Step::Data { len, fill, .. } => {
                    self.input.resize(self.input.len() + len as usize, fill);
                }
                Step::Eof(_) => self.eof = true,
                Step::Close(_) => {
                    self.closed = true;
                    self.unclear = true;
                }
                _ => {}
            }
        } else if !matches!(step, Step::Extended { .. } | Step::Unasked(..)) {
            self.unclear = true;
        }
    }
}

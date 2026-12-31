//! A client's whole connection, drawn from a seed: one that keeps to the
//! RFCs, and then, most of the time, one or two changes to it.

use super::cipher::{CIPHERS, MACS};
use super::keys::KEXES;
use super::rules::ATTEMPTS;
use super::step::{Ask, Fault, Kind, Method, Port, Reply, Run, Share, Step, far};
use super::wire::Suite;
use crate::dst::plan::Rng;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    pub suite: Suite,
    pub identification: &'static str,
    pub steps: Vec<(Step, Fault)>,
    /// Whether a step up to the login was changed.
    pub early: bool,
}

/// The identifications that are right.
pub const IDENTIFICATIONS: [&str; 2] = ["SSH-2.0-Script\r\n", "SSH-2.0-Script with a comment\r\n"];

/// The sessions a script has.
const CHANNELS: u64 = 3;

/// The numbers of the channels for connections begin after this one.
const CONNECTIONS: u32 = 100;

const fn suite(rng: &mut Rng) -> Suite {
    Suite {
        kex: rng.pick(&KEXES),
        cipher: rng.pick(&CIPHERS),
        mac: rng.pick(&MACS),
    }
}

/// A key exchange. A guess is right when it is the method that the server
/// likes best; else the server ignores it, and the client starts again.
fn exchange(rng: &mut Rng, suite: Suite) -> Vec<Step> {
    let follows = rng.chance(25);
    let init = Step::KexInit {
        strict: rng.chance(60),
        follows,
        lacks: None,
    };
    let good = Step::DhInit(Share::Good);
    if follows && !suite.guesses_right() {
        return vec![init, good, good, Step::NewKeys];
    }
    vec![init, good, Step::NewKeys]
}

/// The requests before the login: first the ones that every server has to count
/// as failed, then the ones that it may count, then one that does not fail.
const REQUESTS: [Method; 7] = [
    Method::Password,
    Method::SignedWrong,
    Method::SignedStranger,
    Method::Unknown,
    Method::None,
    Method::QueryStranger,
    Method::Query,
];

/// Logs in: most often after a few other requests, now and then after about as
/// many as may fail, and now and then only after more than that.
fn login(rng: &mut Rng) -> Vec<Step> {
    let request = |method| Step::Auth {
        user: true,
        service: true,
        method,
    };
    let (count, methods) = match rng.weighted(&[17, 1, 1, 1]) {
        0 => (rng.range(0, 2), &REQUESTS[..]),
        1 => (rng.range(ATTEMPTS - 2, ATTEMPTS), &REQUESTS[..]),
        2 => (rng.range(ATTEMPTS + 1, ATTEMPTS + 2), &REQUESTS[..6]),
        _ => (rng.range(ATTEMPTS + 1, ATTEMPTS + 3), &REQUESTS[..4]),
    };
    let mut steps = vec![Step::Service("ssh-userauth")];
    for _ in 0..count {
        steps.push(request(
            methods[rng.range(0, methods.len() as u64 - 1) as usize],
        ));
    }
    steps.push(request(Method::Signed));
    steps
}

fn run(rng: &mut Rng) -> Run {
    let count = rng.log(1, 60_000) as u32;
    let status = rng.range(0, 255) as u8;
    rng.pick(&[
        Run::Cat,
        Run::Cat,
        Run::Count,
        Run::Zeros(count),
        Run::Exit(status),
        Run::Stderr,
        Run::Kill,
        Run::Subsystem,
        Run::NoSubsystem,
    ])
}

fn open(rng: &mut Rng, channel: u32) -> Step {
    Step::Open {
        channel,
        kind: [Kind::Session, Kind::Forward(Port::Low), Kind::Unknown][rng.weighted(&[18, 1, 1])],
        window: rng.pick(&[0, 1, 100, 70_000, 2_000_000, u32::MAX]),
        most: rng.pick(&[16, 1000, 32_768, 100_000]),
    }
}

/// Something that a client may do with `channel` while that is open.
fn use_channel(rng: &mut Rng, channel: u32) -> Step {
    let want_reply = rng.chance(70);
    let len = rng.log(1, 30_000) as u32;
    match rng.weighted(&[5, 8, 2, 2, 2, 1, 1, 1, 1]) {
        0 => Step::Run(channel, run(rng)),
        1 => Step::Data {
            channel,
            len,
            fill: b'a' + rng.range(0, 25) as u8,
        },
        2 => Step::Adjust(channel, len),
        3 => Step::Eof(channel),
        4 => Step::Close(channel),
        5 => Step::Request {
            channel,
            want_reply,
        },
        6 => Step::Env(channel),
        7 => Step::WindowChange(channel),
        _ => Step::Global {
            ask: if rng.chance(30) {
                Ask::Forward(Port::First)
            } else {
                Ask::Unknown
            },
            want_reply,
        },
    }
}

/// Any message at all, sent wherever it falls.
fn any(rng: &mut Rng, suite: Suite) -> Step {
    let channel = rng.range(0, CHANNELS) as u32;
    let good = rng.chance(50);
    match rng.weighted(&[2, 3, 2, 2, 1, 1, 1, 5, 2, 3, 6, 2, 2, 3, 2, 2, 6]) {
        0 => Step::KexInit {
            strict: good,
            follows: rng.chance(20),
            lacks: rng.chance(60).then(|| rng.range(0, 7) as usize),
        },
        1 => Step::DhInit(rng.pick(&[
            Share::Good,
            Share::Zero,
            Share::One,
            Share::Last,
            Share::Prime,
        ])),
        2 => Step::NewKeys,
        3 => Step::Ignore,
        4 => Step::Debug,
        5 => Step::Unimplemented,
        6 => Step::Disconnect,
        7 => Step::Unknown(rng.pick(&[8, 15, 25, 45, 70, 101, 191, 200, 255])),
        8 => Step::ServerOnly(rng.pick(&[6, 31, 52])),
        9 => Step::Service(rng.pick(&["ssh-userauth", "ssh-connection", "nothing@fictionet.com"])),
        10 => Step::Auth {
            user: rng.chance(70),
            service: rng.chance(70),
            method: rng.pick(&[
                Method::None,
                Method::Password,
                Method::Query,
                Method::QueryStranger,
                Method::Signed,
                Method::SignedWrong,
                Method::SignedStranger,
                Method::Unknown,
            ]),
        },
        11 => Step::Extended {
            channel,
            code: rng.range(1, 2) as u32,
            len: rng.log(1, 1000) as u32,
        },
        12 => Step::Adjust(channel, u32::MAX),
        13 => Step::Unasked(
            channel,
            rng.pick(&[Reply::Global(good), Reply::Channel(good), Reply::Open(good)]),
        ),
        14 => {
            let steps = exchange(rng, suite);
            rng.pick(&steps)
        }
        15 => open(rng, channel),
        _ => use_channel(rng, channel),
    }
}

/// A channel that the client has open.
struct Live {
    channel: u32,
    /// The client gave it the largest window there is.
    full: bool,
    ended: bool,
}

/// The steps of a client that keeps to the RFCs, and what they opened.
#[derive(Default)]
struct Client {
    steps: Vec<Step>,
    live: Vec<Live>,
    forwards: Vec<Port>,
    connections: u32,
}

impl Client {
    fn open(&mut self, step: Step) {
        let Step::Open {
            channel,
            kind,
            window,
            ..
        } = step
        else {
            return;
        };
        let mut live = |channel| {
            self.live.push(Live {
                channel,
                full: window == u32::MAX,
                ended: false,
            });
        };
        match kind {
            Kind::Session => live(channel),
            Kind::Forward(port) if self.forwards.contains(&port) => {
                live(channel);
                live(far(channel));
            }
            _ => {}
        }
        self.steps.push(step);
    }

    /// Does something with an open channel, if there is one.
    fn go_on(&mut self, rng: &mut Rng) {
        if self.live.is_empty() {
            return;
        }
        let at = rng.range(0, self.live.len() as u64 - 1) as usize;
        let live = &mut self.live[at];
        let step = use_channel(rng, live.channel);
        match step {
            Step::Adjust(..) if live.full => return,
            Step::Data { .. } | Step::Eof(_) if live.ended => return,
            Step::Eof(_) => live.ended = true,
            Step::Close(_) => {
                self.live.remove(at);
            }
            _ => {}
        }
        self.steps.push(step);
    }

    fn global(&mut self, ask: Ask, want_reply: bool) {
        self.steps.push(Step::Global { ask, want_reply });
        match ask {
            Ask::Forward(Port::Low) | Ask::Unknown => {}
            // Without the reply the client does not learn the port.
            Ask::Forward(Port::Picked) if !want_reply => {}
            Ask::Forward(port) => self.forwards.push(port),
            Ask::Cancel(port) => self.forwards.retain(|&other| other != port),
        }
    }

    /// Connects to `port` through the server: `direct-tcpip` one way, and
    /// `forwarded-tcpip` back when the client had the port forwarded.
    fn connect(&mut self, rng: &mut Rng, port: Port) {
        self.connections += 1;
        self.open(Step::Open {
            channel: CONNECTIONS + self.connections,
            kind: Kind::Forward(port),
            window: rng.pick(&[0, 100, 70_000, u32::MAX]),
            most: rng.pick(&[1000, 32_768]),
        });
    }

    /// Forwards ports to the client itself and makes connections to them.
    fn forward(&mut self, rng: &mut Rng) {
        let port = |rng: &mut Rng| {
            [Port::First, Port::Second, Port::Picked, Port::Low][rng.weighted(&[6, 3, 6, 1])]
        };
        let first = port(rng);
        self.global(Ask::Forward(first), true);
        self.connect(rng, first);
        for _ in 0..rng.range(1, 12) {
            match rng.weighted(&[1, 1, 2, 8]) {
                0 => {
                    let port = port(rng);
                    self.global(Ask::Forward(port), rng.chance(80));
                }
                1 => {
                    let port = port(rng);
                    self.global(Ask::Cancel(port), rng.chance(80));
                }
                // The servers have no room for many more.
                2 if self.connections < 3 => {
                    let port = port(rng);
                    self.connect(rng, port);
                }
                _ => self.go_on(rng),
            }
        }
    }
}

/// Inserts `step`. A client gives a channel that it opens a number of its own,
/// also when it opens it twice.
fn insert(steps: &mut Vec<(Step, Fault)>, at: usize, mut step: (Step, Fault)) {
    if let Step::Open { channel, .. } = &mut step.0 {
        let used = |number| steps.iter().any(|(step, _)| step.opens() == Some(number));
        while used(*channel) {
            *channel += 1;
        }
    }
    steps.insert(at, step);
}

/// Changes one thing at the step `from` or a later one; gives at which.
fn change(rng: &mut Rng, suite: Suite, steps: &mut Vec<(Step, Fault)>, from: usize) -> usize {
    let last = steps.len() - 1;
    let at = rng.range(from.min(last) as u64, last as u64) as usize;
    match rng.weighted(&[2, 2, 2, 5, 1, 1]) {
        0 => {
            steps.remove(at);
        }
        1 => insert(steps, at, steps[at]),
        2 => {
            let step = steps.remove(at);
            steps.insert((at + 1).min(steps.len()), step);
        }
        3 => insert(steps, at, (any(rng, suite), Fault::None)),
        4 => {
            let cut = Fault::Cut(rng.range(1, 6) as usize);
            // NEWKEYS is one octet long, and that one stays.
            if steps[at].0 != Step::NewKeys {
                steps[at].1 = cut;
            }
        }
        _ => steps[at].1 = Fault::Longer(rng.range(1, 6) as usize),
    }
    at
}

impl Script {
    pub fn new(seed: u64) -> Self {
        let rng = &mut Rng::new(seed);
        let suite = suite(rng);
        let mut client = Client {
            steps: exchange(rng, suite),
            ..Client::default()
        };
        client.steps.extend(login(rng));
        let logged_in = client.steps.len();
        for channel in 0..rng.range(1, CHANNELS) as u32 {
            client.open(open(rng, channel));
            if rng.chance(80) && client.live.iter().any(|live| live.channel == channel) {
                client.steps.push(Step::Run(channel, run(rng)));
            }
        }
        for _ in 0..rng.range(0, 10) {
            client.go_on(rng);
        }
        if rng.chance(30) {
            client.forward(rng);
        }
        let mut steps = client.steps;
        if rng.chance(25) {
            let at = rng.range(steps.len() as u64 / 2, steps.len() as u64) as usize;
            steps.splice(at..at, exchange(rng, suite));
        }
        let mut steps = steps.into_iter().map(|step| (step, Fault::None)).collect();
        // A server mostly ends the connection at a change before the login, so
        // half of the scripts have few of those.
        let late = if rng.chance(50) { 0 } else { 80 };
        let mut early = false;
        for _ in 0..rng.weighted(&[3, 5, 2]) {
            let from = if rng.chance(late) { logged_in } else { 0 };
            early |= change(rng, suite, &mut steps, from) < logged_in;
        }
        let identification = if rng.chance(95) {
            IDENTIFICATIONS[0]
        } else {
            rng.pick(&[
                "SSH-2.0-Script\n",
                IDENTIFICATIONS[1],
                "SSH-1.99-Script\r\n",
                "SSH-1.5-Script\r\n",
                "SSH-2.0-Scr\0ipt\r\n",
                "Script\r\n",
            ])
        };
        Self {
            suite,
            identification,
            steps,
            early,
        }
    }

    /// Whether strict key exchange is possible until the client's first
    /// KEXINIT has come: it offers it, or never comes.
    pub fn may_be_strict(&self) -> bool {
        let first = self.steps.iter().find_map(|&(step, _)| match step {
            Step::KexInit { strict, .. } => Some(strict),
            _ => None,
        });
        first != Some(false)
    }

    /// The programs that the script asks for in `channel`, or that it is a
    /// connection.
    pub fn runs(&self, channel: u32) -> String {
        if channel > CONNECTIONS {
            return "a channel for a connection".to_owned();
        }
        let run = |(step, _): &(Step, Fault)| match *step {
            Step::Run(number, run) if number == channel => Some(run.kind()),
            _ => None,
        };
        let runs: Vec<_> = self.steps.iter().filter_map(run).collect();
        format!("a channel for {runs:?}")
    }

    /// The scripts that are this one with one step less.
    pub fn smaller(&self) -> Vec<Self> {
        let without = |at: usize| {
            let mut less = self.clone();
            less.steps.remove(at);
            less
        };
        let count = self.steps.len();
        (0..count)
            .rev()
            .filter(|_| count > 1)
            .map(without)
            .collect()
    }
}

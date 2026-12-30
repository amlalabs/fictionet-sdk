//! A client's whole connection, drawn from a seed: one that keeps to the
//! RFCs, and then, most of the time, one or two changes to it.

use super::cipher::{CIPHERS, MACS};
use super::keys::KEXES;
use super::step::{Fault, Kind, Method, Reply, Run, Share, Step};
use super::wire::Suite;
use crate::dst::plan::Rng;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Script {
    pub suite: Suite,
    pub identification: &'static str,
    pub steps: Vec<(Step, Fault)>,
}

/// The identifications that are right.
pub const IDENTIFICATIONS: [&str; 2] = ["SSH-2.0-Script\r\n", "SSH-2.0-Script with a comment\r\n"];

/// The channels a script has.
const CHANNELS: u64 = 3;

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

fn login(rng: &mut Rng) -> Vec<Step> {
    let request = |method| Step::Auth {
        user: true,
        service: true,
        method,
    };
    let mut steps = vec![Step::Service("ssh-userauth")];
    for _ in 0..rng.range(0, 2) {
        steps.push(request(rng.pick(&[
            Method::None,
            Method::Password,
            Method::Query,
            Method::QueryStranger,
            Method::SignedWrong,
            Method::SignedStranger,
            Method::Unknown,
        ])));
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
        kind: [Kind::Session, Kind::Forward, Kind::Unknown][rng.weighted(&[18, 1, 1])],
        window: rng.pick(&[0, 1, 100, 70_000, 2_000_000, u32::MAX]),
        most: rng.pick(&[16, 1000, 32_768, 100_000]),
    }
}

/// Something to do with the channels that a client may do.
fn use_channel(rng: &mut Rng) -> Step {
    let channel = rng.range(0, CHANNELS - 1) as u32;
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
            forward: rng.chance(30),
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
        _ => use_channel(rng),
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

/// Changes one thing at a place that the generator picks.
fn change(rng: &mut Rng, suite: Suite, steps: &mut Vec<(Step, Fault)>) {
    let at = rng.range(0, steps.len() as u64 - 1) as usize;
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
}

impl Script {
    pub fn new(seed: u64) -> Self {
        let rng = &mut Rng::new(seed);
        let suite = suite(rng);
        let mut steps = exchange(rng, suite);
        steps.extend(login(rng));
        for channel in 0..rng.range(1, CHANNELS) as u32 {
            steps.push(open(rng, channel));
            if rng.chance(80) {
                steps.push(Step::Run(channel, run(rng)));
            }
        }
        for _ in 0..rng.range(0, 10) {
            steps.push(use_channel(rng));
        }
        if rng.chance(25) {
            let at = rng.range(steps.len() as u64 / 2, steps.len() as u64) as usize;
            steps.splice(at..at, exchange(rng, suite));
        }
        let mut steps = steps.into_iter().map(|step| (step, Fault::None)).collect();
        for _ in 0..rng.weighted(&[3, 5, 2]) {
            change(rng, suite, &mut steps);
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

    /// The programs that the script asks for in `channel`.
    pub fn runs(&self, channel: u32) -> String {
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

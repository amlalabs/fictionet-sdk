//! The programs that the harness's server runs in its own process.
//!
//! They are written as a shell takes them, so that another server's shell
//! does the same with the same words.

use std::collections::VecDeque;

use super::cases::DEAF;

/// The code of the standard error stream (RFC 4254 section 5.2).
pub const STDERR: u32 = 1;

/// How a program ended.
#[derive(Clone, Copy)]
pub enum Exit {
    Status(u32),
    Signal(&'static str),
}

enum Job {
    /// `echo WORDS`, or `echo WORDS >&2`.
    Echo(Option<u32>, Vec<u8>),
    /// `cat`.
    Cat,
    /// `wc -c`, and what it has counted.
    Count(u64),
    /// `head -c N /dev/zero`, and what is left of it.
    Zeros(u64),
    /// `exit N`.
    Exit(u32),
    /// `kill -TERM $$`.
    Kill,
    /// `sleep infinity`.
    Sleep,
}

impl Job {
    /// The job that `words` name; a shell gives 127 for a word it does not
    /// know.
    fn new(words: &str) -> Self {
        let number = |text: &str| text.parse().unwrap_or(0);
        if let Some(rest) = words.strip_prefix("echo ") {
            return match rest.strip_suffix(" >&2") {
                Some(text) => Self::Echo(Some(STDERR), format!("{text}\n").into()),
                None => Self::Echo(None, format!("{rest}\n").into()),
            };
        }
        if let Some(rest) = words.strip_prefix("head -c ") {
            return Self::Zeros(number(rest.trim_end_matches(" /dev/zero")));
        }
        if let Some(rest) = words.strip_prefix("exit ") {
            return Self::Exit(number(rest) as u32);
        }
        match words {
            "cat" => Self::Cat,
            "wc -c" => Self::Count(0),
            "kill -TERM $$" => Self::Kill,
            DEAF => Self::Sleep,
            _ => Self::Exit(127),
        }
    }
}

/// A shell with its jobs.
pub struct Program {
    jobs: VecDeque<Job>,
    /// The line being read, when the jobs come from the input.
    line: Option<Vec<u8>>,
    /// What is still to be sent, each with the code of its stream.
    pub output: VecDeque<(Option<u32>, Vec<u8>)>,
    pub exit: Option<Exit>,
}

/// How much of a job's output is made at once.
const CHUNK: u64 = 32_768;

impl Program {
    /// `sh -c COMMAND`.
    pub fn command(command: &str) -> Self {
        Self {
            jobs: command.split("; ").map(Job::new).collect(),
            line: None,
            output: VecDeque::new(),
            exit: None,
        }
    }

    /// `sh`, with its jobs a line each on its input.
    pub const fn shell() -> Self {
        Self {
            jobs: VecDeque::new(),
            line: Some(Vec::new()),
            output: VecDeque::new(),
            exit: None,
        }
    }

    /// Whether it would read its input now.
    pub fn reads(&self) -> bool {
        let reading = match self.jobs.front() {
            Some(Job::Cat | Job::Count(_)) => true,
            Some(_) => false,
            None => self.line.is_some(),
        };
        reading && self.output.is_empty() && self.exit.is_none()
    }

    pub fn input(&mut self, octets: &[u8]) {
        match (self.jobs.front_mut(), &mut self.line) {
            (Some(Job::Cat), _) => self.output.push_back((None, octets.to_vec())),
            (Some(Job::Count(sum)), _) => *sum += octets.len() as u64,
            (_, Some(line)) => {
                line.extend_from_slice(octets);
                while let Some(end) = line.iter().position(|&octet| octet == b'\n') {
                    let words: Vec<u8> = line.drain(..=end).collect();
                    let words = String::from_utf8_lossy(&words[..end]);
                    self.jobs.push_back(Job::new(&words));
                }
            }
            _ => {}
        }
    }

    pub const fn kill(&mut self) {
        if self.exit.is_none() {
            self.exit = Some(Exit::Signal("TERM"));
        }
    }

    /// Goes on until there is output to send, input to wait for, or an end.
    pub fn run(&mut self, input_ended: bool) {
        while self.output.is_empty() && self.exit.is_none() {
            match self.jobs.front_mut() {
                None if self.line.is_some() && !input_ended => return,
                Some(Job::Sleep) => return,
                Some(Job::Cat | Job::Count(_)) if !input_ended => return,
                None => self.exit = Some(Exit::Status(0)),
                Some(Job::Exit(status)) => self.exit = Some(Exit::Status(*status & 0xff)),
                Some(Job::Kill) => self.kill(),
                Some(Job::Zeros(left)) if *left > 0 => {
                    let now = (*left).min(CHUNK);
                    *left -= now;
                    self.output.push_back((None, vec![0; now as usize]));
                    continue;
                }
                Some(Job::Echo(code, text)) => {
                    self.output.push_back((*code, std::mem::take(text)));
                }
                Some(Job::Count(sum)) => {
                    self.output.push_back((None, format!("{sum}\n").into()));
                }
                Some(Job::Cat | Job::Zeros(_)) => {}
            }
            self.jobs.pop_front();
        }
    }
}

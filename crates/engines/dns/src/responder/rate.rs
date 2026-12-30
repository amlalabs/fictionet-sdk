//! Response rate limiting for UDP replies, per source prefix, as BIND's
//! `rate-limit` does it (BIND 9 Administrator Reference Manual, "Response
//! Rate Limiting"; `lib/dns/rrl.c`).
//!
//! Each source prefix (the client's address cut to [`Builder::ipv4_prefix_bits`]
//! or [`Builder::ipv6_prefix_bits`]) has an account that "earns a
//! specified number of credits every second" and that each reply "debits
//! by one". "Responses are dropped or truncated while the account is
//! negative", and "the account cannot become more positive than the
//! per-second limit or more negative than window times the per-second
//! limit". Of the replies over the limit, every [`Builder::slip`]th is
//! sent as a small reply ([`Server::answer_truncated`]) instead of being
//! dropped, so that a client whose address was spoofed can still ask over
//! TCP.
//!
//! So the replies sent to one prefix in any `t` seconds are at most
//! `responses_per_second * (t + 1)` full ones, and the slipped ones are no
//! longer than their queries' header, question and OPT record.
//!
//! [`Server::answer_truncated`]: super::Server::answer_truncated
//!
//! The accounts live in an arena the caller hands over. A prefix with no
//! account takes a free one, or else the account used least recently, as
//! BIND recycles its oldest entry when its table is full.

use fictionet_core::{Address, Endpoint};

mod builder;
pub use builder::{BuildError, Builder};

/// The settings, as [`Builder`] checked them.
#[derive(Clone, Copy, Debug)]
struct Config {
    /// Credits each account earns per second, and the most it holds. 0
    /// turns rate limiting off.
    responses_per_second: u32,
    window_s: u32,
    slip: u32,
    ipv4_prefix_bits: u8,
    ipv6_prefix_bits: u8,
}

/// The account of one source prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Account {
    /// Whether the row holds an account.
    pub used: bool,
    /// The prefix: the source address with the bits past the prefix
    /// cleared.
    pub prefix: Address,
    /// The credits held: from minus `window_s` times the rate to the rate.
    pub balance: i64,
    /// The second of the last reply counted.
    pub second: u64,
    /// The replies over the limit since the last one sent truncated,
    /// below `slip`.
    pub slipped: u32,
}

impl Account {
    /// A row holding no account.
    pub const EMPTY: Self = Self {
        used: false,
        prefix: Address::V4([0; 4]),
        balance: 0,
        second: 0,
        slipped: 0,
    };
}

/// What becomes of one reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Send it.
    Send,
    /// Send the header, the question and OPT only
    /// ([`Server::answer_truncated`](super::Server::answer_truncated)).
    Slip,
    /// Send nothing.
    Drop,
}

/// Response rate limiting, with its accounts in `T`.
pub struct RateLimit<T: AsRef<[Account]> + AsMut<[Account]>> {
    config: Config,
    accounts: T,
}

impl<T: AsRef<[Account]> + AsMut<[Account]>> RateLimit<T> {
    /// Counts a UDP reply to `client` at `now_ms` milliseconds: whether to
    /// send it whole, truncated, or not at all.
    pub fn reply(&mut self, client: &Endpoint, now_ms: u64) -> Verdict {
        let rate = self.config.responses_per_second;
        if rate == 0 {
            return Verdict::Send;
        }
        let prefix = self.prefix_of(client);
        let now_s = now_ms / 1000;
        let row = self.row_for(prefix, now_s);
        let rows = self.accounts.as_mut();
        if row >= rows.len() {
            return Verdict::Send;
        }
        let config = self.config;
        let mut account = rows[row];
        credit(&mut account, &config, now_s);
        let verdict = debit(&mut account, &config);
        rows[row] = account;
        verdict
    }

    /// `client`'s address with the bits past its family's prefix cleared.
    fn prefix_of(&self, client: &Endpoint) -> Address {
        match client.address {
            Address::V4(octets) => Address::V4(cut(octets, self.config.ipv4_prefix_bits)),
            Address::V6(octets) => Address::V6(cut(octets, self.config.ipv6_prefix_bits)),
        }
    }

    /// The row of `prefix`'s account: its own, else a free row, else the
    /// row used least recently, made a new account at `now_s`.
    fn row_for(&mut self, prefix: Address, now_s: u64) -> usize {
        let rate = self.config.responses_per_second;
        let rows = self.accounts.as_mut();
        let mut free = rows.len();
        let mut oldest = rows.len();
        let mut oldest_second = u64::MAX;
        let mut at = 0;
        while at < rows.len() {
            let row = rows[at];
            if row.used {
                if row.prefix == prefix {
                    return at;
                }
                if (oldest == rows.len()) | (row.second < oldest_second) {
                    oldest = at;
                    oldest_second = row.second;
                }
            } else if free == rows.len() {
                free = at;
            }
            at += 1;
        }
        let row = if free < rows.len() { free } else { oldest };
        if row < rows.len() {
            rows[row] = Account {
                used: true,
                prefix,
                balance: signed(rate),
                second: now_s,
                slipped: 0,
            };
        }
        row
    }
}

/// `value` as an `i64`, which holds every `u32` exactly.
#[allow(
    clippy::cast_lossless,
    reason = "`From<u32> for i64` is an axiom in Aeneas's library; the cast translates"
)]
const fn signed(value: u32) -> i64 {
    value as i64
}

/// `octets` with the bits after the first `bits` cleared.
fn cut<const N: usize>(octets: [u8; N], bits: u8) -> [u8; N] {
    let bits = bits as usize;
    let mut out = [0; N];
    let mut at = 0;
    while at < N {
        let first = at * 8;
        if first + 8 <= bits {
            out[at] = octets[at];
        } else if first < bits {
            let mask = (0xff00_u16 >> (bits - first)) as u8;
            out[at] = octets[at] & mask;
        }
        at += 1;
    }
    out
}

/// The credits `account` earned since its last reply: the rate per
/// second, up to the rate; a full account after more than a window.
fn credit(account: &mut Account, config: &Config, now_s: u64) {
    if now_s <= account.second {
        return;
    }
    let rate = signed(config.responses_per_second);
    let age = now_s - account.second;
    account.second = now_s;
    if age > u64::from(config.window_s) {
        account.balance = rate;
        account.slipped = 0;
        return;
    }
    let earned = rate * (age as i64);
    let balance = account.balance + earned;
    if balance >= rate {
        account.balance = rate;
        account.slipped = 0;
    } else {
        account.balance = balance;
    }
}

/// One reply's debit: sent while the account is not negative; past that,
/// the account stays at least minus `window_s` times the rate, and every
/// `slip`th reply over the limit is sent truncated.
fn debit(account: &mut Account, config: &Config) -> Verdict {
    account.balance -= 1;
    if account.balance >= 0 {
        return Verdict::Send;
    }
    let floor = -(signed(config.responses_per_second) * signed(config.window_s));
    if account.balance < floor {
        account.balance = floor;
    }
    if config.slip == 0 {
        return Verdict::Drop;
    }
    let before = account.slipped;
    account.slipped += 1;
    if account.slipped >= config.slip {
        account.slipped = 0;
    }
    if before == 0 {
        Verdict::Slip
    } else {
        Verdict::Drop
    }
}

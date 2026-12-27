//! Response rate limiting for UDP replies, per source prefix, as BIND's
//! `rate-limit` does it (BIND 9 Administrator Reference Manual, "Response
//! Rate Limiting"; `lib/dns/rrl.c`).
//!
//! Each source prefix (the client's address cut to [`RateConfig::ipv4_prefix_bits`]
//! or [`RateConfig::ipv6_prefix_bits`]) has an account that "earns a
//! specified number of credits every second" and that each reply "debits
//! by one". "Responses are dropped or truncated while the account is
//! negative", and "the account cannot become more positive than the
//! per-second limit or more negative than window times the per-second
//! limit". Of the replies over the limit, every [`RateConfig::slip`]th is
//! sent as a small truncated reply (TC set) instead of being dropped, so
//! that a client whose address was spoofed can still ask over TCP.
//!
//! So the replies sent to one prefix in any `t` seconds are at most
//! `responses_per_second * (t + 1)` full ones, and the slipped ones are no
//! longer than their queries' header, question and OPT record.
//!
//! The accounts live in an arena the caller hands over. A prefix with no
//! account takes a free one, or else the account used least recently, as
//! BIND recycles its oldest entry when its table is full.

use crate::Endpoint;

/// BIND's `responses-per-second` default: 0, no limit.
pub const RESPONSES_PER_SECOND_DEFAULT: u32 = 0;
/// BIND's `window` default: 15 seconds.
pub const WINDOW_S_DEFAULT: u32 = 15;
/// The longest `window` BIND accepts: 3,600 seconds.
pub const WINDOW_S_MAX: u32 = 3600;
/// BIND's `slip` default: every second reply over the limit is sent
/// truncated.
pub const SLIP_DEFAULT: u32 = 2;
/// The largest `slip` BIND accepts.
pub const SLIP_MAX: u32 = 10;
/// BIND's `ipv4-prefix-length` default: 24 bits.
pub const IPV4_PREFIX_BITS_DEFAULT: u8 = 24;
/// BIND's `ipv6-prefix-length` default: 56 bits.
pub const IPV6_PREFIX_BITS_DEFAULT: u8 = 56;

/// The settings of response rate limiting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RateConfig {
    /// Credits each account earns per second, and the most it holds. 0
    /// turns rate limiting off.
    pub responses_per_second: u32,
    /// How far into debt an account may go, in seconds of credit: 1 to
    /// [`WINDOW_S_MAX`].
    pub window_s: u32,
    /// Every `slip`th reply over the limit is sent truncated, the others
    /// are dropped; 0 drops them all, 1 truncates them all. At most
    /// [`SLIP_MAX`].
    pub slip: u32,
    /// The bits of an IPv4 source that name its account: at most 32.
    pub ipv4_prefix_bits: u8,
    /// The bits of an IPv6 source that name its account: at most 128.
    pub ipv6_prefix_bits: u8,
}

impl RateConfig {
    /// BIND's defaults, under which nothing is limited.
    pub const DEFAULT: Self = Self {
        responses_per_second: RESPONSES_PER_SECOND_DEFAULT,
        window_s: WINDOW_S_DEFAULT,
        slip: SLIP_DEFAULT,
        ipv4_prefix_bits: IPV4_PREFIX_BITS_DEFAULT,
        ipv6_prefix_bits: IPV6_PREFIX_BITS_DEFAULT,
    };

    /// BIND's defaults, with `responses_per_second` credits per second.
    #[must_use]
    pub const fn with_rate(responses_per_second: u32) -> Self {
        Self {
            responses_per_second,
            ..Self::DEFAULT
        }
    }
}

/// The account of one source prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Account {
    /// Whether the row holds an account.
    pub used: bool,
    /// The prefix: the source address with the bits past the prefix
    /// cleared.
    pub prefix: [u8; 16],
    pub wide: bool,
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
        prefix: [0; 16],
        wide: false,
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
    /// Send it truncated: TC set, the header, the question and OPT only.
    Slip,
    /// Send nothing.
    Drop,
}

/// Response rate limiting over the accounts arena `T`.
pub struct RateLimit<T: AsRef<[Account]> + AsMut<[Account]>> {
    config: RateConfig,
    accounts: T,
}

impl<T: AsRef<[Account]> + AsMut<[Account]>> RateLimit<T> {
    /// Rate limiting with `config`, keeping its accounts in `accounts`.
    /// `None` when a setting is outside what BIND accepts (the window
    /// outside 1 to 3,600 seconds, slip above 10, a prefix longer than the
    /// address), or when the rate is not 0 and there is no account row.
    pub fn new(config: RateConfig, mut accounts: T) -> Option<Self> {
        if (config.window_s == 0) | (config.window_s > WINDOW_S_MAX) {
            return None;
        }
        if (config.slip > SLIP_MAX)
            | (config.ipv4_prefix_bits > 32)
            | (config.ipv6_prefix_bits > 128)
        {
            return None;
        }
        let rows = accounts.as_mut();
        let count = rows.len();
        if (config.responses_per_second != 0) & (count == 0) {
            return None;
        }
        let mut at = 0;
        while at < rows.len() {
            rows[at] = Account::EMPTY;
            at += 1;
        }
        Some(Self { config, accounts })
    }

    /// No rate limiting (BIND's default), with `accounts` unused.
    pub const fn unlimited(accounts: T) -> Self {
        Self {
            config: RateConfig::DEFAULT,
            accounts,
        }
    }

    /// The settings.
    pub const fn config(&self) -> RateConfig {
        self.config
    }

    /// Counts a UDP reply to `client` at `now_ms` milliseconds: whether to
    /// send it whole, truncated, or not at all.
    pub fn reply(&mut self, client: &Endpoint, now_ms: u64) -> Verdict {
        let rate = self.config.responses_per_second;
        if rate == 0 {
            return Verdict::Send;
        }
        let prefix = self.prefix_of(client);
        let now_s = now_ms / 1000;
        let row = self.row_for(&prefix, client.wide, now_s);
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
    fn prefix_of(&self, client: &Endpoint) -> [u8; 16] {
        let bits = if client.wide {
            self.config.ipv6_prefix_bits as usize
        } else {
            self.config.ipv4_prefix_bits as usize
        };
        let mut out = [0u8; 16];
        let mut at = 0;
        while at < 16 {
            let first = at * 8;
            if first + 8 <= bits {
                out[at] = client.addr[at];
            } else if first < bits {
                let kept = bits - first;
                let mask = (0xff00_u16 >> kept) as u8;
                out[at] = client.addr[at] & mask;
            }
            at += 1;
        }
        out
    }

    /// The row of `prefix`'s account: its own, else a free row, else the
    /// row used least recently, made a new account at `now_s`.
    fn row_for(&mut self, prefix: &[u8; 16], wide: bool, now_s: u64) -> usize {
        let rate = self.config.responses_per_second;
        let rows = self.accounts.as_mut();
        let mut free = rows.len();
        let mut oldest = rows.len();
        let mut oldest_second = u64::MAX;
        let mut at = 0;
        while at < rows.len() {
            let row = rows[at];
            if row.used {
                if (row.wide == wide) & same_prefix(&row.prefix, prefix) {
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
                prefix: *prefix,
                wide,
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

/// Whether two prefixes are the same octets.
fn same_prefix(a: &[u8; 16], b: &[u8; 16]) -> bool {
    let mut at = 0;
    while at < 16 {
        if a[at] != b[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// The credits `account` earned since its last reply: the rate per
/// second, up to the rate; a full account after more than a window.
fn credit(account: &mut Account, config: &RateConfig, now_s: u64) {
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
fn debit(account: &mut Account, config: &RateConfig) -> Verdict {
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

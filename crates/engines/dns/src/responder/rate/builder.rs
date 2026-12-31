//! How a [`RateLimit`] is made: [`Builder`], from [`RateLimit::builder`].

use core::error::Error;
use core::fmt;

use super::{Account, Config, RateLimit};

const WINDOW_S_LEAST: u32 = 1;
const WINDOW_S_MOST: u32 = 3600;
const SLIP_MOST: u32 = 10;
const IPV4_PREFIX_BITS_MOST: u8 = 32;
const IPV6_PREFIX_BITS_MOST: u8 = 128;

/// Response rate limiting to make, from [`RateLimit::builder`]. Each method is
/// an optional setting; the defaults are BIND's.
///
/// ```
/// use fictionet_engine_dns::responder::rate::{Account, RateLimit};
///
/// // Ten replies a second to each network of clients, 256 networks at a time.
/// let limit = RateLimit::builder(10, [Account::EMPTY; 256])
///     .slip(1)
///     .build()?;
/// # Ok::<(), fictionet_engine_dns::responder::rate::BuildError>(())
/// ```
#[must_use = "a builder makes nothing until build"]
#[derive(Debug)]
pub struct Builder<T> {
    config: Config,
    accounts: T,
}

impl<T: AsRef<[Account]> + AsMut<[Account]>> RateLimit<T> {
    /// Rate limiting that sends each network of clients
    /// `responses_per_second` replies, and as many more at once after a quiet
    /// second. 0 means no limit. Each network that asks takes one of
    /// `accounts`.
    pub const fn builder(responses_per_second: u32, accounts: T) -> Builder<T> {
        Builder {
            config: Config {
                responses_per_second,
                window_s: 15,
                slip: 2,
                ipv4_prefix_bits: 24,
                ipv6_prefix_bits: 56,
            },
            accounts,
        }
    }
}

impl<T> Builder<T> {
    /// How long a flood is held against its account, in seconds: 1 to 3,600.
    /// By default 15.
    ///
    /// An account's debt grows to at most this many seconds of credit, so once
    /// the flood is over the account is clear after more than as many seconds.
    pub const fn window_s(mut self, seconds: u32) -> Self {
        self.config.window_s = seconds;
        self
    }

    /// Which replies over the limit are sent truncated instead of dropped:
    /// each `every`th. 1 truncates them all, 0 drops them all, and the most is
    /// 10. By default 2.
    pub const fn slip(mut self, every: u32) -> Self {
        self.config.slip = every;
        self
    }

    /// The bits of an IPv4 address that name its account, at most 32. By
    /// default 24.
    pub const fn ipv4_prefix_bits(mut self, bits: u8) -> Self {
        self.config.ipv4_prefix_bits = bits;
        self
    }

    /// The bits of an IPv6 address that name its account, at most 128. By
    /// default 56.
    pub const fn ipv6_prefix_bits(mut self, bits: u8) -> Self {
        self.config.ipv6_prefix_bits = bits;
        self
    }

    /// Makes the rate limit. Whatever the accounts held is cleared.
    ///
    /// # Errors
    ///
    /// The [`BuildError`] of the first setting out of its range.
    pub fn build(mut self) -> Result<RateLimit<T>, BuildError>
    where
        T: AsRef<[Account]> + AsMut<[Account]>,
    {
        let config = self.config;
        if (config.window_s < WINDOW_S_LEAST) | (config.window_s > WINDOW_S_MOST) {
            return Err(BuildError::Window {
                seconds: config.window_s,
                least: WINDOW_S_LEAST,
                most: WINDOW_S_MOST,
            });
        }
        if config.slip > SLIP_MOST {
            return Err(BuildError::Slip {
                every: config.slip,
                most: SLIP_MOST,
            });
        }
        if config.ipv4_prefix_bits > IPV4_PREFIX_BITS_MOST {
            return Err(BuildError::Ipv4Prefix {
                bits: config.ipv4_prefix_bits,
                most: IPV4_PREFIX_BITS_MOST,
            });
        }
        if config.ipv6_prefix_bits > IPV6_PREFIX_BITS_MOST {
            return Err(BuildError::Ipv6Prefix {
                bits: config.ipv6_prefix_bits,
                most: IPV6_PREFIX_BITS_MOST,
            });
        }
        let rows = self.accounts.as_mut();
        if (config.responses_per_second != 0) & rows.is_empty() {
            return Err(BuildError::NoAccounts);
        }
        let mut at = 0;
        while at < rows.len() {
            rows[at] = Account::EMPTY;
            at += 1;
        }
        Ok(RateLimit {
            config,
            accounts: self.accounts,
            turn: 0,
        })
    }
}

/// Why [`Builder::build`] made no rate limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// [`Builder::window_s`] is out of its range.
    Window { seconds: u32, least: u32, most: u32 },
    /// [`Builder::slip`] is out of its range.
    Slip { every: u32, most: u32 },
    /// [`Builder::ipv4_prefix_bits`] is longer than an address.
    Ipv4Prefix { bits: u8, most: u8 },
    /// [`Builder::ipv6_prefix_bits`] is longer than an address.
    Ipv6Prefix { bits: u8, most: u8 },
    /// There is a limit and no room for an account.
    NoAccounts,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Window {
                seconds,
                least,
                most,
            } => write!(
                f,
                "a window of {seconds} seconds, where {least} to {most} are possible"
            ),
            Self::Slip { every, most } => {
                write!(f, "a slip of {every}, where {most} is the most")
            }
            Self::Ipv4Prefix { bits, most } => {
                write!(f, "an IPv4 prefix of {bits} bits, where {most} is the most")
            }
            Self::Ipv6Prefix { bits, most } => {
                write!(f, "an IPv6 prefix of {bits} bits, where {most} is the most")
            }
            Self::NoAccounts => f.write_str("a rate limit with no room for an account"),
        }
    }
}

impl Error for BuildError {}

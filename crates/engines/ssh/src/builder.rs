//! How a [`Server`] is made: [`Builder`], from [`Server::builder`].

use core::error::Error;
use core::fmt;
use core::marker::PhantomData;
use core::time::Duration;

use fictionet_core::Time;

use crate::engine::{Server, Settings};
use crate::world::{Accounts, Bytes, World};

/// The most places of one table, 2^20, which a server allocates when it is
/// made. With entries under 2 KiB (they are under 200 bytes for a handle-sized
/// `B`) each table stays within `isize::MAX` bytes even on a 32-bit target.
const PLACES_MOST: usize = 1_048_576;

/// The largest window: a 32-bit target allocates no more at once.
const WINDOW_MOST: usize = 0x7FFF_FFFF;

/// A server to make, from [`Server::builder`].
///
/// Each method is an optional setting; [`build`](Self::build) then makes the
/// server.
///
/// ```
/// use core::time::Duration;
/// use fictionet_core::Time;
/// use fictionet_engine_ssh::{Accounts, BuildError, Bytes, Server, World};
///
/// # fn open<B: Bytes, W: World<B>, A: Accounts<B>>(
/// #     services: W, accounts: A, now: Time,
/// # ) -> Result<Server<B, W, A>, BuildError> {
/// let server = Server::builder(services, accounts)
///     .login_time(Duration::from_secs(120))
///     .channels(4)
///     .build(now)?;
/// # Ok(server)
/// # }
/// ```
///
/// You never write the type parameter `B`: it is the type of the messages you
/// give the server.
#[must_use = "a builder makes nothing until build"]
#[derive(Debug)]
pub struct Builder<B, W, A> {
    services: W,
    accounts: A,
    login_us: u64,
    settings: Settings,
    buffer: PhantomData<B>,
}

/// A span of time, in microseconds: a part of one counts as a whole one. One
/// that does not fit ends at the largest number.
const fn microseconds(span: Duration) -> u64 {
    let part = (span.subsec_nanos() as u64).div_ceil(1_000);
    match span.as_secs().checked_mul(1_000_000) {
        Some(whole) => whole.saturating_add(part),
        None => u64::MAX,
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Server<B, W, A> {
    /// Starts a server of one connection, with the default of every optional
    /// setting. `services` does its cryptography and decides what a user may
    /// do, `accounts` knows the users.
    pub const fn builder(services: W, accounts: A) -> Builder<B, W, A> {
        Builder {
            services,
            accounts,
            login_us: 600_000_000,
            settings: Settings {
                failed_logins: 20,
                // OpenSSH's CHAN_SES_WINDOW_DEFAULT.
                window_bytes: 2_097_152,
                data_bytes: 32_755,
                channels: 10,
                channel_requests: 16,
                global_requests: 16,
                received_packets: 1_024,
                received_whole: 64,
                received_login_bytes: 1_048_576,
                notices: 1_024,
                replies: 4_096,
                messages: 64,
                transport_messages: 64,
                outputs: 64,
            },
            buffer: PhantomData,
        }
    }
}

/// Settings. Unless its text says otherwise, one that counts is 1 to
/// 1,048,576.
impl<B, W, A> Builder<B, W, A> {
    /// How long the client may take to log in, from the time given to
    /// [`build`](Self::build): more than zero, and over before the last moment
    /// of the clock. The connection ends then. A part of a microsecond counts
    /// as a whole one. By default 10 minutes (RFC 4252 section 4).
    pub const fn login_time(mut self, time: Duration) -> Self {
        self.login_us = microseconds(time);
        self
    }

    /// How many login requests may fail. The last of them ends the connection,
    /// and so does the first when this is 0. By default 20 (RFC 4252 section
    /// 4).
    ///
    /// Every request that USERAUTH_FAILURE answers counts, the method "none"
    /// too. One that completes a method while the plan asks for more does not
    /// count, nor does a query for a key that is accepted.
    pub const fn failed_logins(mut self, most: u32) -> Self {
        self.settings.failed_logins = most;
        self
    }

    /// The channels at once, with those being opened. By default 10.
    pub const fn channels(mut self, most: usize) -> Self {
        self.settings.channels = most;
        self
    }

    /// The most octets of data that a client may have sent on a channel and you
    /// have not read (RFC 4254 section 5.2): 1 to 2,147,483,647. By default
    /// 2 MiB, as OpenSSH.
    ///
    /// Reading with [`Server::recv`] makes the room free, and the server then
    /// lets the client send that much more. A client gets at most this much
    /// through in each round trip. A channel that you don't read holds up no
    /// other.
    ///
    /// Each channel takes this much memory when it opens, and keeps it for the
    /// next one when it closes. Most systems hand it out only where data has
    /// been. With every default, a client that has logged in can make its
    /// connection hold about 23 MiB: 20 MiB in ten channels that you don't read,
    /// and the rest in packets that wait and the tables.
    ///
    /// A client's extended data (RFC 4254 section 5.2), such as what a program
    /// writes to stderr, uses up window too. No channel type has such data from
    /// client to server, so the server drops it as OpenSSH's does, and counts it
    /// as read.
    pub const fn window_bytes(mut self, bytes: u32) -> Self {
        self.settings.window_bytes = bytes;
        self
    }

    /// The most octets of data in one packet from the client (RFC 4254 section
    /// 5.1): at least 1. By default 32,755, so that the packet's payload fits
    /// the 32,768 octets that every implementation takes (RFC 4253 section
    /// 6.1).
    pub const fn data_bytes(mut self, most: u32) -> Self {
        self.settings.data_bytes = most;
        self
    }

    /// The requests on one channel that wait for your answer (RFC 4254 section
    /// 5.4): at most 1,048,575, and fewer than [`replies`](Self::replies). With
    /// 0 each of them fails, so no command starts, and channels only carry
    /// data. By default 16. One more waits, with every packet behind it, those of
    /// the other channels too, until you answer.
    pub const fn channel_requests(mut self, most: usize) -> Self {
        self.settings.channel_requests = most;
        self
    }

    /// The global requests that wait for an answer (RFC 4254 section 4), as
    /// many of the client as of yours. By default 16. One more of the client
    /// waits, with every packet behind it, until you answer.
    pub const fn global_requests(mut self, most: usize) -> Self {
        self.settings.global_requests = most;
        self
    }

    /// The received packets that wait to be processed, login requests and all
    /// others. By default 1,024.
    ///
    /// DEVIATION from RFC 4253 section 7.1: during a key re-exchange a party
    /// "MUST be prepared to process an arbitrary number of messages that may
    /// be in-flight". While an authentication reply waits to be sent,
    /// processing waits (RFC 4252 section 5.1), and during the exchange the
    /// reply cannot be sent, so the client's packets in flight wait here. With
    /// this many waiting, [`received_whole`](Self::received_whole) kept whole,
    /// or [`received_login_bytes`](Self::received_login_bytes) of login
    /// requests, no further packet is taken. If the client's KEXINIT is behind
    /// them, the connection makes no progress until it is closed.
    pub const fn received_packets(mut self, most: usize) -> Self {
        self.settings.received_packets = most;
        self
    }

    /// Of [`received_packets`](Self::received_packets), those kept whole: all
    /// but login requests. By default 64.
    ///
    /// Few wait, since data goes to its channel at once. A request does when as
    /// many as [`channel_requests`](Self::channel_requests) or
    /// [`global_requests`](Self::global_requests) allow have no answer yet, and
    /// every packet behind it waits too. With this many waiting, the client's
    /// next packets stay in the connection below.
    ///
    /// RFC 4253 section 11.4 says that an unknown message MUST be answered,
    /// not when. Strict key exchange (draft-miller-sshm-strict-kex-01) allows
    /// no such answer in the first exchange. So when our first KEXINIT offers
    /// it, an unknown message that arrives before the client's KEXINIT waits
    /// here, and so do the packets behind it. If that KEXINIT rules strict
    /// exchange out, they are processed at once, in order; if it agrees to it,
    /// the connection ends. With this many waiting, the KEXINIT itself is not
    /// taken and only [`login_time`](Self::login_time) ends the connection.
    pub const fn received_whole(mut self, most: usize) -> Self {
        self.settings.received_whole = most;
        self
    }

    /// The octets of login requests that wait to be processed: at least 1. By
    /// default 1,048,576. A request waits as a small record that holds parts of
    /// its packet, so this bounds the client's octets that the records keep.
    pub const fn received_login_bytes(mut self, most: u32) -> Self {
        self.settings.received_login_bytes = most;
        self
    }

    /// The notices that wait for [`Server::give_above`]. By default 1,024.
    pub const fn notices(mut self, most: usize) -> Self {
        self.settings.notices = most;
        self
    }

    /// The messages of logins and channels that wait to be sent, twelve octets
    /// each: more than [`channel_requests`](Self::channel_requests), since a
    /// close can owe an answer to each of them and one of its own. By default
    /// 4,096.
    ///
    /// DEVIATION from RFC 4253 section 7.1: during a key re-exchange a party
    /// "MUST be prepared to process an arbitrary number of messages that may
    /// be in-flight". The answers to those messages wait here until the
    /// exchange ends, so this limits their number. With no more places free
    /// than `channel_requests`, processing waits. If the client's KEXINIT is
    /// behind the packets that wait, the connection makes no progress until it
    /// is closed.
    pub const fn replies(mut self, most: usize) -> Self {
        self.settings.replies = most;
        self
    }

    /// Of [`replies`](Self::replies), those that carry octets: your data,
    /// requests and opens, and the answers to login requests. No answer to a
    /// message about channels is one of them. By default 64.
    pub const fn messages(mut self, most: usize) -> Self {
        self.settings.messages = most;
        self
    }

    /// The transport messages that wait to be sent, such as those of a key
    /// exchange. By default 64.
    pub const fn transport_messages(mut self, most: usize) -> Self {
        self.settings.transport_messages = most;
        self
    }

    /// The outputs that wait for [`Server::give_below`]. By default 64.
    pub const fn outputs(mut self, most: usize) -> Self {
        self.settings.outputs = most;
        self
    }
}

impl<B: Bytes, W: World<B>, A: Accounts<B>> Builder<B, W, A> {
    /// Makes the server. `now` is the time in microseconds, on the clock of all
    /// later calls. It takes the memory of its tables from the global allocator
    /// here. One that refuses ends the program.
    ///
    /// # Errors
    ///
    /// The setting that is out of its bounds, before it asks for memory.
    pub fn build(self, now: Time) -> Result<Server<B, W, A>, BuildError> {
        // The login ends before the clock's last moment.
        let most = (u64::MAX - 1).saturating_sub(now.0);
        if (self.login_us == 0) | (self.login_us > most) {
            return Err(BuildError::LoginTime {
                microseconds: self.login_us,
                least: 1,
                most,
            });
        }
        checked(&self.settings)?;
        let login_ends = Time(now.0 + self.login_us);
        Ok(Server::new(
            now,
            login_ends,
            self.settings,
            self.services,
            self.accounts,
        ))
    }
}

/// Whether every setting is within its bounds.
fn checked(settings: &Settings) -> Result<(), BuildError> {
    let octets = u32::MAX as usize;
    count(Setting::Channels, settings.channels)?;
    let window = settings.window_bytes as usize;
    within(Setting::WindowBytes, window, 1, WINDOW_MOST)?;
    within(Setting::DataBytes, settings.data_bytes as usize, 1, octets)?;
    let requests = settings.channel_requests;
    within(Setting::ChannelRequests, requests, 0, PLACES_MOST - 1)?;
    count(Setting::GlobalRequests, settings.global_requests)?;
    count(Setting::ReceivedPackets, settings.received_packets)?;
    count(Setting::ReceivedWhole, settings.received_whole)?;
    let login = settings.received_login_bytes as usize;
    within(Setting::ReceivedLoginBytes, login, 1, octets)?;
    count(Setting::Notices, settings.notices)?;
    within(
        Setting::Replies,
        settings.replies,
        requests + 1,
        PLACES_MOST,
    )?;
    count(Setting::Messages, settings.messages)?;
    count(Setting::TransportMessages, settings.transport_messages)?;
    count(Setting::Outputs, settings.outputs)
}

/// Whether a table can have so many places.
const fn count(setting: Setting, places: usize) -> Result<(), BuildError> {
    within(setting, places, 1, PLACES_MOST)
}

const fn within(
    setting: Setting,
    value: usize,
    least: usize,
    most: usize,
) -> Result<(), BuildError> {
    if (value >= least) & (value <= most) {
        return Ok(());
    }
    Err(BuildError::Setting {
        setting,
        value,
        least,
        most,
    })
}

/// Why no server can have these settings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// [`Builder::login_time`] is zero, or not over before the last moment of
    /// the clock.
    LoginTime {
        microseconds: u64,
        least: u64,
        most: u64,
    },
    /// Another setting is out of its bounds.
    Setting {
        setting: Setting,
        value: usize,
        least: usize,
        most: usize,
    },
}

/// One of the settings of a [`Builder`] with bounds, by the name of its method.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Setting {
    Channels,
    WindowBytes,
    DataBytes,
    ChannelRequests,
    GlobalRequests,
    ReceivedPackets,
    ReceivedWhole,
    ReceivedLoginBytes,
    Notices,
    Replies,
    Messages,
    TransportMessages,
    Outputs,
}

impl fmt::Display for Setting {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Channels => "channels",
            Self::WindowBytes => "window_bytes",
            Self::DataBytes => "data_bytes",
            Self::ChannelRequests => "channel_requests",
            Self::GlobalRequests => "global_requests",
            Self::ReceivedPackets => "received_packets",
            Self::ReceivedWhole => "received_whole",
            Self::ReceivedLoginBytes => "received_login_bytes",
            Self::Notices => "notices",
            Self::Replies => "replies",
            Self::Messages => "messages",
            Self::TransportMessages => "transport_messages",
            Self::Outputs => "outputs",
        })
    }
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LoginTime {
                microseconds,
                least,
                most,
            } => write!(
                f,
                "login_time is {microseconds} us, not {least} to {most} us"
            ),
            Self::Setting {
                setting,
                value,
                least,
                most,
            } => write!(f, "{setting} is {value}, not {least} to {most}"),
        }
    }
}

impl Error for BuildError {}

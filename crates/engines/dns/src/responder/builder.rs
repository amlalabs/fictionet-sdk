//! How a [`Server`] is made: [`Builder`], from [`Server::builder`].

use core::alloc::Allocator;
use core::error::Error;
use core::fmt;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, DefaultAllocator};
use fictionet_proto_dns::dns_message::Scratch;

use super::{Arenas, Config, Layout, LayoutError, Limits, Memory, Owned, Server, layout, owned};

/// The least of the two sizes a UDP message is limited to (RFC 6891 section
/// 6.2.3: a smaller one counts as this many octets).
const UDP_LEAST: u16 = 512;
/// A server to make, from [`Server::builder`].
///
/// Each method is an optional setting. [`build`](Self::build) then makes the
/// server on tables from an allocator, [`build_in`](Self::build_in) in tables
/// you declare.
///
/// ```
/// use fictionet_engine_dns::responder::{Limits, Server};
///
/// # fn main() -> Result<(), fictionet_engine_dns::responder::BuildError> {
/// let limits = Limits {
///     zones: 1,
///     records: 100,
///     blocked: 0,
///     octets: 4000,
///     reply_records: 20,
/// };
/// let server = Server::builder(limits).build()?;
/// # Ok(())
/// # }
/// ```
///
/// You never write the type parameter `A`: [`allocator`](Self::allocator) sets
/// it.
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Clone, Debug)]
pub struct Builder<A = DefaultAllocator> {
    limits: Limits,
    config: Config,
    allocator: A,
}

impl Server<Owned<Borrowed<'_>>> {
    /// Starts a server that holds what `limits` say, with the default of every
    /// optional setting.
    pub const fn builder(limits: Limits) -> Builder {
        Builder {
            limits,
            config: Config {
                udp_payload: 1232,
                udp_reply_bytes: 1232,
            },
            allocator: DEFAULT_ALLOCATOR,
        }
    }
}

impl<A> Builder<A> {
    /// The longest query over UDP that the server tells clients it takes, in
    /// octets: at least 512. By default 1,232.
    ///
    /// Clients learn it from the OPT record of a reply (RFC 6891 section
    /// 6.2.4). Give the server your sockets' longest datagram.
    ///
    /// It is about queries only: [`Builder::udp_reply_bytes`] bounds the
    /// replies.
    pub const fn udp_payload_bytes(mut self, bytes: u16) -> Self {
        self.config.udp_payload = bytes;
        self
    }

    /// The longest reply over UDP, in octets: at least 512. By default 1,232,
    /// which crosses the Internet without fragments.
    ///
    /// The client bounds the reply too: it says in its query how much it takes
    /// (RFC 6891 section 6.2.3), and a client that says nothing takes 512
    /// octets. A longer reply is cut, and the client asks again over TCP. So
    /// this is also the most that a small query with a forged source address
    /// can draw to the address it names.
    pub const fn udp_reply_bytes(mut self, bytes: u16) -> Self {
        self.config.udp_reply_bytes = bytes;
        self
    }

    /// Takes the server's tables from an allocator of yours, and gives them
    /// back when the server is dropped. Without this it is the global
    /// allocator.
    ///
    /// Each table holds a clone of `allocator`. If yours is large or has state
    /// of its own, pass a reference to it.
    ///
    /// ```
    /// use fictionet_engine_dns::responder::{Owned, Server};
    /// # use fictionet_engine_dns::responder::Limits;
    /// use std::alloc::System;
    ///
    /// # fn main() -> Result<(), fictionet_engine_dns::responder::BuildError> {
    /// # let limits = Limits { zones: 1, records: 9, blocked: 0, octets: 900, reply_records: 9 };
    /// let server: Server<Owned<System>> = Server::builder(limits).allocator(System).build()?;
    /// # Ok(())
    /// # }
    /// ```
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<A2> {
        Builder {
            limits: self.limits,
            config: self.config,
            allocator,
        }
    }

    /// What the tables need, once the settings are found good.
    fn layout(&self) -> Result<Layout, BuildError> {
        if self.config.udp_payload < UDP_LEAST {
            return Err(BuildError::UdpPayload {
                bytes: self.config.udp_payload,
                least: UDP_LEAST,
            });
        }
        if self.config.udp_reply_bytes < UDP_LEAST {
            return Err(BuildError::UdpReply {
                bytes: self.config.udp_reply_bytes,
                least: UDP_LEAST,
            });
        }
        match layout(&self.limits) {
            Ok(layout) => Ok(layout),
            Err(error) => Err(BuildError::Layout(error)),
        }
    }

    /// Makes the server, with no zones. It takes all its memory here, and none
    /// later.
    ///
    /// # Errors
    ///
    /// - [`BuildError::UdpPayload`] and [`BuildError::UdpReply`]: a setting is
    ///   too small.
    /// - [`BuildError::Layout`]: one of the [`Limits`] is too small or too
    ///   large.
    /// - [`BuildError::Allocation`]: there is not enough memory. What the
    ///   allocator had granted has gone back to it.
    pub fn build(self) -> Result<Server<Owned<A>>, BuildError>
    where
        A: Allocator + Clone,
    {
        let need = self.layout()?;
        match owned::tables(&need, &self.allocator) {
            Ok(arenas) => self.build_in(arenas),
            Err(_) => Err(BuildError::Allocation),
        }
    }

    /// Makes the server in `arenas`, with no zones. It allocates nothing.
    ///
    /// Each table has the length that [`layout`] gives for the limits.
    ///
    /// ```
    /// use fictionet_engine_dns::responder::{
    ///     Arenas, BlockedRow, Layout, Limits, Memory, RecordRow, Server, ZoneRow, layout,
    /// };
    /// use fictionet_proto_dns::dns_message::Record;
    ///
    /// const LIMITS: Limits = Limits {
    ///     zones: 1,
    ///     records: 8,
    ///     blocked: 0,
    ///     octets: 512,
    ///     reply_records: 8,
    /// };
    /// const SIZE: Layout = match layout(&LIMITS) {
    ///     Ok(size) => size,
    ///     Err(_) => panic!("a server cannot have these limits"),
    /// };
    ///
    /// struct Arrays;
    /// impl Memory for Arrays {
    ///     type Zones = [ZoneRow; SIZE.zones];
    ///     type Records = [RecordRow; SIZE.records];
    ///     type Blocked = [BlockedRow; SIZE.blocked];
    ///     type Octets = [u8; SIZE.octets];
    ///     type Stage = [u8; SIZE.stage];
    ///     type Sections = [Record; SIZE.sections];
    /// }
    ///
    /// # fn main() -> Result<(), fictionet_engine_dns::responder::BuildError> {
    /// let server = Server::builder(LIMITS).build_in(Arenas::<Arrays> {
    ///     zones: [ZoneRow::EMPTY; SIZE.zones],
    ///     records: [RecordRow::EMPTY; SIZE.records],
    ///     blocked: [BlockedRow::EMPTY; SIZE.blocked],
    ///     octets: [0; SIZE.octets],
    ///     stage: [0; SIZE.stage],
    ///     sections: [Record::EMPTY; SIZE.sections],
    /// })?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`build`](Self::build), but [`BuildError::TableLength`] in place of
    /// [`Allocation`](BuildError::Allocation).
    pub fn build_in<M: Memory>(self, arenas: Arenas<M>) -> Result<Server<M>, BuildError> {
        let need = match self.layout() {
            Ok(need) => need,
            Err(error) => return Err(error),
        };
        let tables = [
            (Table::Zones, arenas.zones.as_ref().len(), need.zones),
            (Table::Records, arenas.records.as_ref().len(), need.records),
            (Table::Blocked, arenas.blocked.as_ref().len(), need.blocked),
            (Table::Octets, arenas.octets.as_ref().len(), need.octets),
            (Table::Stage, arenas.stage.as_ref().len(), need.stage),
            (
                Table::Sections,
                arenas.sections.as_ref().len(),
                need.sections,
            ),
        ];
        let mut at = 0;
        while at < tables.len() {
            let (table, length, needed) = tables[at];
            if length != needed {
                return Err(BuildError::TableLength {
                    table,
                    length,
                    needed,
                });
            }
            at += 1;
        }
        Ok(Server {
            zones_len: 0,
            records_len: 0,
            blocked_len: 0,
            octets_len: 0,
            config: self.config,
            arenas,
            scratch: Scratch::new(),
        })
    }
}

/// Why no server was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// [`Builder::udp_payload_bytes`] is too small.
    UdpPayload { bytes: u16, least: u16 },
    /// [`Builder::udp_reply_bytes`] is too small.
    UdpReply { bytes: u16, least: u16 },
    /// One of the [`Limits`] is too small or too large.
    Layout(LayoutError),
    /// There is not enough memory: the allocator refused. What it had granted
    /// for this server has gone back to it.
    Allocation,
    /// A table given to [`Builder::build_in`] does not have the length that
    /// [`layout`] gives for the [`Limits`].
    TableLength {
        table: Table,
        length: usize,
        needed: usize,
    },
}

/// One of the tables of [`Arenas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Zones,
    Records,
    Blocked,
    Octets,
    Stage,
    Sections,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UdpPayload { bytes, least } => write!(
                f,
                "UDP queries of at most {bytes} octets, where {least} is the least"
            ),
            Self::UdpReply { bytes, least } => write!(
                f,
                "UDP replies of at most {bytes} octets, where {least} is the least"
            ),
            Self::Layout(error) => error.fmt(f),
            Self::Allocation => f.write_str("the allocator refused memory for the DNS server"),
            Self::TableLength {
                table,
                length,
                needed,
            } => write!(
                f,
                "a table with {length} places for {table}, where the limits need {needed}"
            ),
        }
    }
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Zones => "zones",
            Self::Records => "records",
            Self::Blocked => "blocked names",
            Self::Octets => "octets of zone data",
            Self::Stage => "octets of a reply",
            Self::Sections => "records of a reply",
        })
    }
}

impl Error for BuildError {}

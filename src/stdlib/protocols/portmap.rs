//! Portmapper and rpcbind: reading and writing every request and result of
//! the portmapper (version 2) and rpcbind (versions 3 and 4), and universal
//! addresses, with no I/O.
//!
//! An ONC RPC server listens on whatever port it likes. A client finds the
//! port by asking the portmapper, program 100000, on TCP or UDP port 111.
//! Version 2 maps a program, version and protocol to a port. Versions 3
//! and 4, called rpcbind, map a program and version on a network (a
//! "netid" such as "tcp6") to a universal address, a string such as
//! "10.0.0.5.8.1" for 10.0.0.5 port 2049. Both can also forward a call to
//! another program on the same host (CALLIT), list what is registered
//! (DUMP), and register and remove programs (SET and UNSET). This module
//! follows RFC 1833 for the procedures and RFC 5665 for universal
//! addresses.
//!
//! Nothing here reads a socket, and nothing here frames a message. The
//! [`onc_rpc`] module reads and writes calls,
//! replies and TCP records. A world that plays a portmapper reads each
//! [`Call`] there, reads its [`Request`] here with
//! [`Request::from_call`], works out the answer, and writes it with
//! [`PmapResult::to_bytes`] or [`RpcbResult::to_bytes`] as the results of
//! a successful reply. What is registered, and what a forwarded call does,
//! is up to world code. A portmapper sends no reply at all when CALLIT
//! fails; [`silent_on_failure`]
//! says which calls those are. Check the RPC version first: a wrong version
//! gets an RPC_MISMATCH reply even for CALLIT. A successful portmap version 2
//! CALLIT result contains a port and length-prefixed forwarded results.
//!
//! Over TCP, map [`onc_rpc::messages`] with a
//! closure. [`Request::read`] also accepts version, procedure, and arguments
//! directly when the caller has already checked the RPC header.
//!
//! ```
//! use fictionet::stdlib::{codec::{Decode, Stream}, protocols::{onc_rpc, portmap}};
//!
//! let requests = onc_rpc::messages(onc_rpc::MAX_RECORD).map(|message| {
//!     message.map(|message| match message.body {
//!         onc_rpc::Body::Call(call) => {
//!             let request = portmap::Request::from_call(&call);
//!             Some((message.xid, call, request))
//!         }
//!         onc_rpc::Body::Reply(_) => None,
//!     })
//! });
//! let mut stream = Stream::new(requests);
//! assert!(stream.next().is_none());
//! ```
//!
//! Strings, opaque data and lists have limits, given below as
//! constants. Lists are read in a loop, never by recursion. Writers return
//! an [`Error`] rather than write bytes a reader would refuse.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::onc_rpc::{Accept, Body, Call, Message, Reject, Reply};
//! use fictionet::stdlib::protocols::portmap::{
//!     silent_on_failure, format_uaddr, parse_uaddr, procedure, Error, PmapRequest, PmapResult, Request, Rpcb,
//!     RpcbRequest, RpcbResult, IPPROTO_TCP,
//! };
//! use std::net::SocketAddr;
//!
//! /// A host at 10.0.0.5 with one program: NFS version 3 on TCP port 2049.
//! /// `None` means no reply at all.
//! fn answer(call: &Call) -> Option<Reply> {
//!     let nfs = |program: u32, version: u32| program == 100_003 && version == 3;
//!     let results = match Request::from_call(call) {
//!         Ok(Request::Pmap(PmapRequest::GetPort(m))) => {
//!             let found = nfs(m.program, m.version) && m.protocol == IPPROTO_TCP;
//!             PmapResult::Port(if found { 2049 } else { 0 }).to_bytes()
//!         }
//!         Ok(Request::Rpcb { request: RpcbRequest::GetAddr(b), .. }) => {
//!             // The netid is ignored: the call came in over TCP.
//!             let found = nfs(b.program, b.version);
//!             let addr = SocketAddr::from(([10, 0, 0, 5], 2049));
//!             RpcbResult::Addr(if found { format_uaddr(addr) } else { String::new() }).to_bytes()
//!         }
//!         Ok(Request::Pmap(PmapRequest::Null) | Request::Rpcb { request: RpcbRequest::Null, .. }) => {
//!             Ok(Vec::new())
//!         }
//!         // The wrong RPC version is refused, even for CALLIT.
//!         Err(e @ Error::RpcVersion(_)) => return Some(e.reply()),
//!         // Forward nothing: a CALLIT that fails gets no reply.
//!         _ if silent_on_failure(call) => return None,
//!         // Register nothing and list nothing.
//!         Ok(_) => return Some(Reply::accepted(Accept::ProcUnavail)),
//!         Err(e) => return Some(e.reply()),
//!     };
//!     // A GETPORT result and a short address always fit.
//!     Some(Reply::success(results.unwrap()))
//! }
//!
//! // A client asks rpcbind version 4 where NFS version 3 is on TCP. Call 9.
//! let ask = Rpcb {
//!     program: 100_003,
//!     version: 3,
//!     netid: "tcp".to_string(),
//!     addr: String::new(),
//!     owner: String::new(),
//! };
//! let request = Request::Rpcb { version: 4, request: RpcbRequest::GetAddr(ask) };
//! let message = Message::parse(&request.call(9).unwrap().to_bytes().unwrap()).unwrap();
//! let Body::Call(call) = &message.body else { panic!("not a call") };
//! let reply = message.reply(answer(call).unwrap());
//!
//! // The client reads the reply.
//! let Body::Reply(Reply::Accepted { status, .. }) = reply.body else { panic!("refused") };
//! let Accept::Success(results) = status else { panic!("failed") };
//! let RpcbResult::Addr(uaddr) = RpcbResult::parse(procedure::GETADDR, &results).unwrap() else {
//!     panic!("not an address")
//! };
//! assert_eq!(uaddr, "10.0.0.5.8.1");
//! assert_eq!(parse_uaddr(&uaddr), Some(SocketAddr::from(([10, 0, 0, 5], 2049))));
//!
//! // A forwarded call gets no reply, since this host forwards nothing.
//! let forward = Request::Pmap(PmapRequest::CallIt(Default::default()));
//! assert!(answer(&forward.to_call().unwrap()).is_none());
//!
//! // A wrong RPC version is refused even when the procedure is CALLIT.
//! let mut call = forward.to_call().unwrap();
//! call.rpc_version = 3;
//! assert_eq!(answer(&call), Some(Reply::Denied(Reject::RpcMismatch { low: 2, high: 2 })));
//! ```

use std::net::{IpAddr, SocketAddr};

use fictionet::stdlib::protocols::onc_rpc::{
    self, Accept, Body, Call, Message, RPC_VERSION, Reader, Reject, Reply, Writer,
};

/// The port the portmapper and rpcbind listen on, over TCP and UDP.
pub const PORT: u16 = 111;
/// The program number of the portmapper and of rpcbind.
pub const PMAP_PROGRAM: u32 = 100_000;
/// The portmapper's version (RFC 1833, section 3).
pub const PMAP_VERSION: u32 = 2;
/// The lowest rpcbind version (RFC 1833, section 2).
pub const RPCB_VERSION_LOW: u32 = 3;
/// The highest rpcbind version (RFC 1833, section 2).
pub const RPCB_VERSION_HIGH: u32 = 4;
/// The protocol number a [`Mapping`] gives for TCP.
pub const IPPROTO_TCP: u32 = 6;
/// The protocol number a [`Mapping`] gives for UDP.
pub const IPPROTO_UDP: u32 = 17;
/// The longest string in an rpcbind request or reply: a network ID, a
/// universal address or an owner.
pub const MAX_RPCB_STRING: usize = 255;

/// A portmapper mapping: a program and version, a protocol, and the port
/// it listens on (RFC 1833, section 3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Mapping {
    /// The program number.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// [`IPPROTO_TCP`] or [`IPPROTO_UDP`].
    pub protocol: u32,
    /// The port. GETPORT and UNSET ignore it.
    pub port: u32,
}

impl Mapping {
    /// Reads a mapping from the reader.
    pub fn read(r: &mut Reader<'_>) -> Result<Mapping, onc_rpc::Error> {
        Ok(Mapping {
            program: r.uint()?,
            version: r.uint()?,
            protocol: r.uint()?,
            port: r.uint()?,
        })
    }

    /// Writes the mapping.
    pub fn write(&self, w: &mut Writer) {
        w.uint(self.program)
            .uint(self.version)
            .uint(self.protocol)
            .uint(self.port);
    }
}

/// An rpcbind registration: a program and version, the network it is on,
/// its address there, and who registered it (RFC 1833, section 2.1).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Rpcb {
    /// The program number.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// The network ID, such as "tcp", "udp", "tcp6" or "udp6".
    pub netid: String,
    /// The universal address, such as "10.0.0.5.8.1" for port 2049. See
    /// [`portmap::format_uaddr`](fictionet::stdlib::protocols::portmap::format_uaddr).
    pub addr: String,
    /// Who registered it, usually a user ID as a string.
    pub owner: String,
}

impl Rpcb {
    /// Reads a registration from the reader. Each string may have at most
    /// [`MAX_RPCB_STRING`] bytes.
    pub fn read(r: &mut Reader<'_>) -> Result<Rpcb, onc_rpc::Error> {
        Ok(Rpcb {
            program: r.uint()?,
            version: r.uint()?,
            netid: r.string(MAX_RPCB_STRING)?.to_string(),
            addr: r.string(MAX_RPCB_STRING)?.to_string(),
            owner: r.string(MAX_RPCB_STRING)?.to_string(),
        })
    }

    /// Writes the registration. Strings over [`MAX_RPCB_STRING`] bytes
    /// set a writer error and return [`Error::TooLong`].
    pub fn write(&self, w: &mut Writer) -> Result<(), Error> {
        w.uint(self.program).uint(self.version);
        for s in [&self.netid, &self.addr, &self.owner] {
            if s.len() > MAX_RPCB_STRING {
                w.reject(onc_rpc::Error::TooLong(
                    u32::try_from(s.len()).unwrap_or(u32::MAX),
                ));
                return Err(Error::TooLong);
            }
            w.string(s);
        }
        Ok(())
    }
}

/// Whether a call gets no reply when it fails: the portmapper's CALLIT and
/// rpcbind's CALLIT and BCAST, all procedure 5 of program 100000 (RFC 1833,
/// sections 2.2.1, 2.2.2 and 3.2). They reply only when the call they
/// forward succeeds. rpcbind's INDIRECT replies with its errors.
pub fn silent_on_failure(call: &Call) -> bool {
    call.program == PMAP_PROGRAM
        && (PMAP_VERSION..=RPCB_VERSION_HIGH).contains(&call.version)
        && call.procedure == procedure::CALLIT
}

/// The longest string this module reads or writes: a network ID, a
/// universal address, an owner, a protocol family or a protocol name.
pub const MAX_STRING: usize = MAX_RPCB_STRING;
/// The longest universal address [`parse_uaddr`] reads.
pub const MAX_UADDR: usize = MAX_STRING;
/// The most bytes of arguments or results a forwarded call (CALLIT or
/// INDIRECT) carries.
pub const MAX_CALL_DATA: usize = 65_536;
/// The most bytes of a transport address in a [`Netbuf`].
pub const MAX_NETBUF: usize = 255;
/// The most entries in any list this module reads or writes: a DUMP, an
/// address list, or the address and call lists of one [`RpcbStat`].
pub const MAX_LIST: usize = 1024;
/// How many procedure counters one [`RpcbStat`] holds: the procedures of
/// rpcbind version 4, plus one (RPCBSTAT_HIGHPROC).
pub const STAT_PROCEDURES: usize = 13;
/// How many [`RpcbStat`]s GETSTAT returns: one for each of versions 2, 3
/// and 4, in that order (RPCBVERS_STAT).
pub const STAT_VERSIONS: usize = 3;

/// Procedure numbers of the portmapper (version 2) and rpcbind (versions
/// 3 and 4). Some numbers have two names: GETPORT is GETADDR, and in
/// version 4 CALLIT is also called BCAST.
pub mod procedure {
    /// Does nothing, in every version.
    pub const NULL: u32 = 0;
    /// Registers a mapping or an address.
    pub const SET: u32 = 1;
    /// Removes the mappings or addresses of a program and version.
    pub const UNSET: u32 = 2;
    /// Version 2: the port of a program, version and protocol.
    pub const GETPORT: u32 = 3;
    /// Versions 3 and 4: the address of a program and version.
    pub const GETADDR: u32 = 3;
    /// Lists every mapping or registration.
    pub const DUMP: u32 = 4;
    /// Forwards a call to a program on the same host.
    pub const CALLIT: u32 = 5;
    /// Version 4's name for CALLIT.
    pub const BCAST: u32 = 5;
    /// Versions 3 and 4: the server's time.
    pub const GETTIME: u32 = 6;
    /// Versions 3 and 4: a universal address in binary form.
    pub const UADDR2TADDR: u32 = 7;
    /// Versions 3 and 4: a binary address as a universal address.
    pub const TADDR2UADDR: u32 = 8;
    /// Version 4: the address of exactly one version of a program.
    pub const GETVERSADDR: u32 = 9;
    /// Version 4: like CALLIT, but it replies when the call fails.
    pub const INDIRECT: u32 = 10;
    /// Version 4: every address of a program and version.
    pub const GETADDRLIST: u32 = 11;
    /// Version 4: what rpcbind counted.
    pub const GETSTAT: u32 = 12;
}

/// Common network IDs (RFC 5665, section 3).
pub mod netid {
    /// TCP over IPv4.
    pub const TCP: &str = "tcp";
    /// UDP over IPv4.
    pub const UDP: &str = "udp";
    /// TCP over IPv6.
    pub const TCP6: &str = "tcp6";
    /// UDP over IPv6.
    pub const UDP6: &str = "udp6";
}

/// Transport semantics in an [`RpcbEntry`] (the netconfig nc_semantics).
pub mod semantics {
    /// Connectionless, such as UDP.
    pub const CLTS: u32 = 1;
    /// Connection-oriented.
    pub const COTS: u32 = 2;
    /// Connection-oriented with orderly release, such as TCP.
    pub const COTS_ORD: u32 = 3;
    /// Raw.
    pub const RAW: u32 = 4;
}

/// Why a call is not a request this module reads, results are not what
/// the procedure returns, or a writer refused a value because a reader
/// would refuse its bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The call's RPC version is not 2. A server refuses it with
    /// RPC_MISMATCH: see [`Error::reply`].
    RpcVersion(u32),
    /// The call is for another program than 100000.
    Program(u32),
    /// The call is for a version other than 2, 3 or 4.
    Version(u32),
    /// The version has no procedure with this number.
    Procedure(u32),
    /// The arguments or results do not read.
    Xdr(onc_rpc::Error),
    /// A string, opaque data or a transport address to write is over its
    /// limit.
    TooLong,
    /// A list to write has more than [`MAX_LIST`] entries.
    TooMany,
    /// An rpcbind request to write is for a version that does not have
    /// it: a version other than 3 or 4, or a version 4 procedure for
    /// version 3.
    RequestVersion(u32),
}

impl Error {
    /// The status a portmapper replies with when a call fails this way.
    /// A call with the wrong RPC version is not accepted at all, so for
    /// [`Error::RpcVersion`] this is GARBAGE_ARGS, and the reply to
    /// send is [`Error::reply`]. The errors only a writer gives are
    /// GARBAGE_ARGS too.
    pub fn status(&self) -> Accept {
        match self {
            Error::RpcVersion(_) => Accept::GarbageArgs,
            Error::Program(_) => Accept::ProgUnavail,
            Error::Version(_) => Accept::ProgMismatch {
                low: PMAP_VERSION,
                high: RPCB_VERSION_HIGH,
            },
            Error::Procedure(_) => Accept::ProcUnavail,
            Error::Xdr(_) | Error::TooLong | Error::TooMany | Error::RequestVersion(_) => {
                Accept::GarbageArgs
            }
        }
    }

    /// The reply a portmapper sends when a call fails this way: RPC_MISMATCH
    /// for the wrong RPC version (RFC 5531, section 9), and otherwise
    /// [`Error::status`].
    pub fn reply(&self) -> Reply {
        match self {
            Error::RpcVersion(_) => Reply::Denied(Reject::RpcMismatch {
                low: RPC_VERSION,
                high: RPC_VERSION,
            }),
            e => Reply::accepted(e.status()),
        }
    }
}

impl From<onc_rpc::Error> for Error {
    fn from(e: onc_rpc::Error) -> Error {
        Error::Xdr(e)
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::RpcVersion(v) => write!(f, "RPC version {v}, not 2"),
            Error::Program(p) => write!(f, "program {p}, not the portmapper (100000)"),
            Error::Version(v) => write!(f, "portmapper version {v}, not 2, 3 or 4"),
            Error::Procedure(p) => write!(f, "no portmapper procedure {p} in this version"),
            Error::Xdr(_) => f.write_str("malformed portmapper arguments or results"),
            Error::TooLong => f.write_str("a string or opaque value over its limit"),
            Error::TooMany => write!(f, "a list of more than {MAX_LIST} entries"),
            Error::RequestVersion(v) => {
                write!(f, "rpcbind version {v} does not have this procedure")
            }
        }
    }
}

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Error::Xdr(e) => Some(e),
            _ => None,
        }
    }
}

/// The arguments of a forwarded call: the portmapper's CALLIT (call_args)
/// and rpcbind's CALLIT, BCAST and INDIRECT (rpcb_rmtcallargs) have the
/// same XDR.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CallArgs {
    /// The program to call.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// The procedure to call.
    pub procedure: u32,
    /// The procedure's arguments, in XDR, at most [`MAX_CALL_DATA`] bytes.
    pub args: Vec<u8>,
}

impl CallArgs {
    fn read(r: &mut Reader<'_>) -> Result<CallArgs, onc_rpc::Error> {
        Ok(CallArgs {
            program: r.uint()?,
            version: r.uint()?,
            procedure: r.uint()?,
            args: r.opaque(MAX_CALL_DATA)?.to_vec(),
        })
    }

    fn write(&self, w: &mut Writer) -> Result<(), Error> {
        w.uint(self.program).uint(self.version).uint(self.procedure);
        w.try_opaque(&self.args, MAX_CALL_DATA)
            .map_err(|_| Error::TooLong)
    }
}

/// The results of the portmapper's CALLIT (call_result): the port of the
/// program it called, and that call's results.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CallResult {
    /// The port the called program listens on.
    pub port: u32,
    /// The called procedure's results, in XDR, at most [`MAX_CALL_DATA`]
    /// bytes.
    pub results: Vec<u8>,
}

/// The results of rpcbind's CALLIT, BCAST and INDIRECT (rpcb_rmtcallres):
/// the universal address of the program it called, and that call's
/// results.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct RmtCallResult {
    /// The called program's universal address, at most [`MAX_STRING`]
    /// bytes.
    pub addr: String,
    /// The called procedure's results, in XDR, at most [`MAX_CALL_DATA`]
    /// bytes.
    pub results: Vec<u8>,
}

/// A transport address in its binary form, such as a sockaddr (netbuf).
/// UADDR2TADDR returns one, and TADDR2UADDR takes one. Its bytes are as
/// the host lays them out, which this module does not read. A netbuf with
/// more bytes than `maxlen` is refused when read and when written.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Netbuf {
    /// The size of the buffer the bytes came from. It must be at least
    /// their length. It is only a number: nothing of that size is made.
    pub maxlen: u32,
    /// The address, at most [`MAX_NETBUF`] bytes.
    pub buf: Vec<u8>,
}

impl Netbuf {
    fn read(r: &mut Reader<'_>) -> Result<Netbuf, onc_rpc::Error> {
        let maxlen = r.uint()?;
        let max = usize::try_from(maxlen)
            .unwrap_or(usize::MAX)
            .min(MAX_NETBUF);
        Ok(Netbuf {
            maxlen,
            buf: r.opaque(max)?.to_vec(),
        })
    }

    fn write(&self, w: &mut Writer) -> Result<(), Error> {
        if !u32::try_from(self.buf.len()).is_ok_and(|n| n <= self.maxlen) {
            return Err(Error::TooLong);
        }
        w.uint(self.maxlen);
        w.try_opaque(&self.buf, MAX_NETBUF)
            .map_err(|_| Error::TooLong)
    }
}

/// One address of a program, as GETADDRLIST returns it (rpcb_entry): the
/// address and the transport it is on. Every string is at most
/// [`MAX_STRING`] bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct RpcbEntry {
    /// The universal address.
    pub maddr: String,
    /// The network ID, such as "tcp".
    pub netid: String,
    /// The transport's semantics, one of [`semantics`].
    pub semantics: u32,
    /// The protocol family, such as "inet" or "inet6".
    pub protofmly: String,
    /// The protocol, such as "tcp", "udp", or "-" for none.
    pub proto: String,
}

impl RpcbEntry {
    fn read(r: &mut Reader<'_>) -> Result<RpcbEntry, onc_rpc::Error> {
        Ok(RpcbEntry {
            maddr: r.string(MAX_STRING)?.to_string(),
            netid: r.string(MAX_STRING)?.to_string(),
            semantics: r.uint()?,
            protofmly: r.string(MAX_STRING)?.to_string(),
            proto: r.string(MAX_STRING)?.to_string(),
        })
    }

    fn write(&self, w: &mut Writer) -> Result<(), Error> {
        string(w, &self.maddr)?;
        string(w, &self.netid)?;
        w.uint(self.semantics);
        string(w, &self.protofmly)?;
        string(w, &self.proto)
    }
}

/// How often lookups of one program and version on one network went
/// (rpcbs_addrlist).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AddrStat {
    /// The program number.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// Lookups that found an address.
    pub success: i32,
    /// Lookups that did not.
    pub failure: i32,
    /// The network ID, at most [`MAX_STRING`] bytes.
    pub netid: String,
}

/// How often forwarded calls to one procedure went (rpcbs_rmtcalllist).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct RmtCallStat {
    /// The program number.
    pub program: u32,
    /// The program's version.
    pub version: u32,
    /// The procedure number.
    pub procedure: u32,
    /// Calls that succeeded.
    pub success: i32,
    /// Calls that failed.
    pub failure: i32,
    /// Calls made through INDIRECT.
    pub indirect: i32,
    /// The network ID, at most [`MAX_STRING`] bytes.
    pub netid: String,
}

/// What rpcbind counted for one version of its protocol (rpcb_stat).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct RpcbStat {
    /// Calls of each procedure, by number.
    pub info: [i32; STAT_PROCEDURES],
    /// SET calls that registered something.
    pub setinfo: i32,
    /// UNSET calls that removed something.
    pub unsetinfo: i32,
    /// Lookups, at most [`MAX_LIST`].
    pub addrinfo: Vec<AddrStat>,
    /// Forwarded calls, at most [`MAX_LIST`].
    pub rmtinfo: Vec<RmtCallStat>,
}

impl RpcbStat {
    fn read(r: &mut Reader<'_>) -> Result<RpcbStat, onc_rpc::Error> {
        let mut info = [0; STAT_PROCEDURES];
        for n in &mut info {
            *n = r.int()?;
        }
        let setinfo = r.int()?;
        let unsetinfo = r.int()?;
        let addrinfo = r.list(MAX_LIST, usize::MAX, |r| {
            Ok(AddrStat {
                program: r.uint()?,
                version: r.uint()?,
                success: r.int()?,
                failure: r.int()?,
                netid: r.string(MAX_STRING)?.to_string(),
            })
        })?;
        let rmtinfo = r.list(MAX_LIST, usize::MAX, |r| {
            Ok(RmtCallStat {
                program: r.uint()?,
                version: r.uint()?,
                procedure: r.uint()?,
                success: r.int()?,
                failure: r.int()?,
                indirect: r.int()?,
                netid: r.string(MAX_STRING)?.to_string(),
            })
        })?;
        Ok(RpcbStat {
            info,
            setinfo,
            unsetinfo,
            addrinfo,
            rmtinfo,
        })
    }

    fn write(&self, w: &mut Writer) -> Result<(), Error> {
        for n in self.info {
            w.int(n);
        }
        w.int(self.setinfo).int(self.unsetinfo);
        w.try_list(MAX_LIST, Error::TooMany, &self.addrinfo, |w, a| {
            w.uint(a.program)
                .uint(a.version)
                .int(a.success)
                .int(a.failure);
            string(w, &a.netid)
        })?;
        w.try_list(MAX_LIST, Error::TooMany, &self.rmtinfo, |w, c| {
            w.uint(c.program)
                .uint(c.version)
                .uint(c.procedure)
                .int(c.success)
                .int(c.failure)
                .int(c.indirect);
            string(w, &c.netid)
        })
    }
}

/// A call to the portmapper, version 2.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PmapRequest {
    /// Procedure 0: does nothing. Returns [`PmapResult::Null`].
    Null,
    /// Procedure 1: register a mapping. Returns [`PmapResult::Bool`].
    Set(Mapping),
    /// Procedure 2: remove the mappings of a program and version. The
    /// protocol and port are ignored. Returns [`PmapResult::Bool`].
    Unset(Mapping),
    /// Procedure 3: the port of a program, version and protocol. The port
    /// is ignored. Returns [`PmapResult::Port`], 0 if there is none.
    GetPort(Mapping),
    /// Procedure 4: every mapping. Returns [`PmapResult::Dump`].
    Dump,
    /// Procedure 5: call a procedure of a program on this host. The
    /// portmapper makes that call over UDP. Returns [`PmapResult::CallIt`],
    /// and no reply at all if the call fails.
    CallIt(CallArgs),
}

impl PmapRequest {
    /// Reads the request for `procedure` from a call's arguments, which
    /// must end where the request does.
    pub fn parse(procedure: u32, args: &[u8]) -> Result<PmapRequest, Error> {
        let mut r = Reader::new(args);
        let request = match procedure {
            procedure::NULL => PmapRequest::Null,
            procedure::SET => PmapRequest::Set(Mapping::read(&mut r)?),
            procedure::UNSET => PmapRequest::Unset(Mapping::read(&mut r)?),
            procedure::GETPORT => PmapRequest::GetPort(Mapping::read(&mut r)?),
            procedure::DUMP => PmapRequest::Dump,
            procedure::CALLIT => PmapRequest::CallIt(CallArgs::read(&mut r)?),
            p => return Err(Error::Procedure(p)),
        };
        r.finish()?;
        Ok(request)
    }

    /// The procedure number.
    pub fn procedure(&self) -> u32 {
        match self {
            PmapRequest::Null => procedure::NULL,
            PmapRequest::Set(_) => procedure::SET,
            PmapRequest::Unset(_) => procedure::UNSET,
            PmapRequest::GetPort(_) => procedure::GETPORT,
            PmapRequest::Dump => procedure::DUMP,
            PmapRequest::CallIt(_) => procedure::CALLIT,
        }
    }

    /// The call's arguments.
    pub fn to_args(&self) -> Result<Vec<u8>, Error> {
        let mut w = Writer::new();
        match self {
            PmapRequest::Null | PmapRequest::Dump => {}
            PmapRequest::Set(m) | PmapRequest::Unset(m) | PmapRequest::GetPort(m) => {
                m.write(&mut w)
            }
            PmapRequest::CallIt(c) => c.write(&mut w)?,
        }
        w.finish().map_err(|_| Error::TooLong)
    }
}

/// The results of a portmapper procedure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PmapResult {
    /// NULL returns nothing.
    Null,
    /// SET and UNSET: whether anything changed.
    Bool(bool),
    /// GETPORT: the port, or 0 for none.
    Port(u32),
    /// DUMP: every mapping, at most [`MAX_LIST`].
    Dump(Vec<Mapping>),
    /// CALLIT: the called program's port and its results.
    CallIt(CallResult),
}

impl PmapResult {
    /// Reads the results of `procedure`, which must be the whole of
    /// `results`.
    pub fn parse(procedure: u32, results: &[u8]) -> Result<PmapResult, Error> {
        let mut r = Reader::new(results);
        let result = match procedure {
            procedure::NULL => PmapResult::Null,
            procedure::SET | procedure::UNSET => PmapResult::Bool(r.bool()?),
            procedure::GETPORT => PmapResult::Port(r.uint()?),
            procedure::DUMP => PmapResult::Dump(r.list(MAX_LIST, usize::MAX, Mapping::read)?),
            procedure::CALLIT => PmapResult::CallIt(CallResult {
                port: r.uint()?,
                results: r.opaque(MAX_CALL_DATA)?.to_vec(),
            }),
            p => return Err(Error::Procedure(p)),
        };
        r.finish()?;
        Ok(result)
    }

    /// A procedure that returns results of this kind: SET for
    /// [`PmapResult::Bool`].
    pub fn procedure(&self) -> u32 {
        match self {
            PmapResult::Null => procedure::NULL,
            PmapResult::Bool(_) => procedure::SET,
            PmapResult::Port(_) => procedure::GETPORT,
            PmapResult::Dump(_) => procedure::DUMP,
            PmapResult::CallIt(_) => procedure::CALLIT,
        }
    }

    /// The results' bytes, for
    /// [`Reply::success`](fictionet::stdlib::protocols::onc_rpc::Reply::success).
    pub fn to_bytes(&self) -> Result<Vec<u8>, Error> {
        let mut w = Writer::new();
        match self {
            PmapResult::Null => {}
            PmapResult::Bool(b) => {
                w.bool(*b);
            }
            PmapResult::Port(p) => {
                w.uint(*p);
            }
            PmapResult::Dump(list) => w.try_list(MAX_LIST, Error::TooMany, list, |w, m| {
                m.write(w);
                Ok(())
            })?,
            PmapResult::CallIt(c) => {
                w.uint(c.port);
                w.try_opaque(&c.results, MAX_CALL_DATA)
                    .map_err(|_| Error::TooLong)?;
            }
        }
        w.finish().map_err(|_| Error::TooLong)
    }
}

/// A call to rpcbind, version 3 or 4. Procedures 9 to 12 are in version 4
/// only.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RpcbRequest {
    /// Procedure 0: does nothing. Returns [`RpcbResult::Null`].
    Null,
    /// Procedure 1: register an address. Returns [`RpcbResult::Bool`].
    Set(Rpcb),
    /// Procedure 2: remove the registrations of a program and version, on
    /// one network or, with an empty netid, on all. Returns
    /// [`RpcbResult::Bool`].
    Unset(Rpcb),
    /// Procedure 3: the address of a program and version. The netid in
    /// the request is ignored: the network is the one the call came in
    /// on. Returns [`RpcbResult::Addr`], empty if there is none.
    GetAddr(Rpcb),
    /// Procedure 4: every registration. Returns [`RpcbResult::Dump`].
    Dump,
    /// Procedure 5, CALLIT, called BCAST in version 4: call a procedure
    /// of a program on this host. Returns [`RpcbResult::CallIt`], and no
    /// reply at all if the call fails.
    CallIt(CallArgs),
    /// Procedure 6: the server's time, in seconds since 1970. Returns
    /// [`RpcbResult::Time`].
    GetTime,
    /// Procedure 7: a universal address in binary form. Returns
    /// [`RpcbResult::Netbuf`].
    Uaddr2Taddr(String),
    /// Procedure 8: a binary address as a universal address. Returns
    /// [`RpcbResult::Addr`].
    Taddr2Uaddr(Netbuf),
    /// Procedure 9: like GETADDR, but only for that exact version.
    /// Returns [`RpcbResult::Addr`].
    GetVersAddr(Rpcb),
    /// Procedure 10: like CALLIT, but it replies when the call fails.
    /// Returns [`RpcbResult::CallIt`].
    Indirect(CallArgs),
    /// Procedure 11: every address of a program and version, on any
    /// network. Returns [`RpcbResult::AddrList`].
    GetAddrList(Rpcb),
    /// Procedure 12: what rpcbind counted. Returns [`RpcbResult::Stat`].
    GetStat,
}

impl RpcbRequest {
    /// Reads the request for `procedure` of rpcbind `version` from a call's
    /// arguments, which must end where the request does.
    pub fn parse(version: u32, procedure: u32, args: &[u8]) -> Result<RpcbRequest, Error> {
        if !(RPCB_VERSION_LOW..=RPCB_VERSION_HIGH).contains(&version) {
            return Err(Error::Version(version));
        }
        if version == RPCB_VERSION_LOW && procedure > procedure::TADDR2UADDR {
            return Err(Error::Procedure(procedure));
        }
        let mut r = Reader::new(args);
        let request = match procedure {
            procedure::NULL => RpcbRequest::Null,
            procedure::SET => RpcbRequest::Set(Rpcb::read(&mut r)?),
            procedure::UNSET => RpcbRequest::Unset(Rpcb::read(&mut r)?),
            procedure::GETADDR => RpcbRequest::GetAddr(Rpcb::read(&mut r)?),
            procedure::DUMP => RpcbRequest::Dump,
            procedure::CALLIT => RpcbRequest::CallIt(CallArgs::read(&mut r)?),
            procedure::GETTIME => RpcbRequest::GetTime,
            procedure::UADDR2TADDR => RpcbRequest::Uaddr2Taddr(r.string(MAX_STRING)?.to_string()),
            procedure::TADDR2UADDR => RpcbRequest::Taddr2Uaddr(Netbuf::read(&mut r)?),
            procedure::GETVERSADDR => RpcbRequest::GetVersAddr(Rpcb::read(&mut r)?),
            procedure::INDIRECT => RpcbRequest::Indirect(CallArgs::read(&mut r)?),
            procedure::GETADDRLIST => RpcbRequest::GetAddrList(Rpcb::read(&mut r)?),
            procedure::GETSTAT => RpcbRequest::GetStat,
            p => return Err(Error::Procedure(p)),
        };
        r.finish()?;
        Ok(request)
    }

    /// The procedure number.
    pub fn procedure(&self) -> u32 {
        match self {
            RpcbRequest::Null => procedure::NULL,
            RpcbRequest::Set(_) => procedure::SET,
            RpcbRequest::Unset(_) => procedure::UNSET,
            RpcbRequest::GetAddr(_) => procedure::GETADDR,
            RpcbRequest::Dump => procedure::DUMP,
            RpcbRequest::CallIt(_) => procedure::CALLIT,
            RpcbRequest::GetTime => procedure::GETTIME,
            RpcbRequest::Uaddr2Taddr(_) => procedure::UADDR2TADDR,
            RpcbRequest::Taddr2Uaddr(_) => procedure::TADDR2UADDR,
            RpcbRequest::GetVersAddr(_) => procedure::GETVERSADDR,
            RpcbRequest::Indirect(_) => procedure::INDIRECT,
            RpcbRequest::GetAddrList(_) => procedure::GETADDRLIST,
            RpcbRequest::GetStat => procedure::GETSTAT,
        }
    }

    /// The lowest rpcbind version that has this procedure: 3 or 4.
    pub fn min_version(&self) -> u32 {
        if self.procedure() > procedure::TADDR2UADDR {
            RPCB_VERSION_HIGH
        } else {
            RPCB_VERSION_LOW
        }
    }

    /// The call's arguments.
    pub fn to_args(&self) -> Result<Vec<u8>, Error> {
        let mut w = Writer::new();
        match self {
            RpcbRequest::Null | RpcbRequest::Dump | RpcbRequest::GetTime | RpcbRequest::GetStat => {
            }
            RpcbRequest::Set(b)
            | RpcbRequest::Unset(b)
            | RpcbRequest::GetAddr(b)
            | RpcbRequest::GetVersAddr(b)
            | RpcbRequest::GetAddrList(b) => b.write(&mut w)?,
            RpcbRequest::CallIt(c) | RpcbRequest::Indirect(c) => c.write(&mut w)?,
            RpcbRequest::Uaddr2Taddr(s) => string(&mut w, s)?,
            RpcbRequest::Taddr2Uaddr(n) => n.write(&mut w)?,
        }
        w.finish().map_err(|_| Error::TooLong)
    }
}

/// The results of an rpcbind procedure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RpcbResult {
    /// NULL returns nothing.
    Null,
    /// SET and UNSET: whether anything changed.
    Bool(bool),
    /// GETADDR, GETVERSADDR and TADDR2UADDR: a universal address, empty
    /// for none. At most [`MAX_STRING`] bytes.
    Addr(String),
    /// DUMP: every registration, at most [`MAX_LIST`].
    Dump(Vec<Rpcb>),
    /// CALLIT, BCAST and INDIRECT: the called program's address and its
    /// results.
    CallIt(RmtCallResult),
    /// GETTIME: seconds since 1970.
    Time(u32),
    /// UADDR2TADDR: the address in binary form.
    Netbuf(Netbuf),
    /// GETADDRLIST: every address, at most [`MAX_LIST`].
    AddrList(Vec<RpcbEntry>),
    /// GETSTAT: the counts for versions 2, 3 and 4, in that order.
    Stat(Box<[RpcbStat; STAT_VERSIONS]>),
}

impl RpcbResult {
    /// Reads the results of `procedure`, which must be the whole of
    /// `results`. The procedures of version 4 are read whatever the
    /// version.
    pub fn parse(procedure: u32, results: &[u8]) -> Result<RpcbResult, Error> {
        let mut r = Reader::new(results);
        let result = match procedure {
            procedure::NULL => RpcbResult::Null,
            procedure::SET | procedure::UNSET => RpcbResult::Bool(r.bool()?),
            procedure::GETADDR | procedure::TADDR2UADDR | procedure::GETVERSADDR => {
                RpcbResult::Addr(r.string(MAX_STRING)?.to_string())
            }
            procedure::DUMP => RpcbResult::Dump(r.list(MAX_LIST, usize::MAX, Rpcb::read)?),
            procedure::CALLIT | procedure::INDIRECT => RpcbResult::CallIt(RmtCallResult {
                addr: r.string(MAX_STRING)?.to_string(),
                results: r.opaque(MAX_CALL_DATA)?.to_vec(),
            }),
            procedure::GETTIME => RpcbResult::Time(r.uint()?),
            procedure::UADDR2TADDR => RpcbResult::Netbuf(Netbuf::read(&mut r)?),
            procedure::GETADDRLIST => {
                RpcbResult::AddrList(r.list(MAX_LIST, usize::MAX, RpcbEntry::read)?)
            }
            procedure::GETSTAT => RpcbResult::Stat(Box::new([
                RpcbStat::read(&mut r)?,
                RpcbStat::read(&mut r)?,
                RpcbStat::read(&mut r)?,
            ])),
            p => return Err(Error::Procedure(p)),
        };
        r.finish()?;
        Ok(result)
    }

    /// A procedure that returns results of this kind: SET for
    /// [`RpcbResult::Bool`], GETADDR for [`RpcbResult::Addr`] and CALLIT
    /// for [`RpcbResult::CallIt`].
    pub fn procedure(&self) -> u32 {
        match self {
            RpcbResult::Null => procedure::NULL,
            RpcbResult::Bool(_) => procedure::SET,
            RpcbResult::Addr(_) => procedure::GETADDR,
            RpcbResult::Dump(_) => procedure::DUMP,
            RpcbResult::CallIt(_) => procedure::CALLIT,
            RpcbResult::Time(_) => procedure::GETTIME,
            RpcbResult::Netbuf(_) => procedure::UADDR2TADDR,
            RpcbResult::AddrList(_) => procedure::GETADDRLIST,
            RpcbResult::Stat(_) => procedure::GETSTAT,
        }
    }

    /// The results' bytes, for
    /// [`Reply::success`](fictionet::stdlib::protocols::onc_rpc::Reply::success).
    pub fn to_bytes(&self) -> Result<Vec<u8>, Error> {
        let mut w = Writer::new();
        match self {
            RpcbResult::Null => {}
            RpcbResult::Bool(b) => {
                w.bool(*b);
            }
            RpcbResult::Addr(s) => string(&mut w, s)?,
            RpcbResult::Dump(list) => {
                w.try_list(MAX_LIST, Error::TooMany, list, |w, b| b.write(w))?
            }
            RpcbResult::CallIt(c) => {
                string(&mut w, &c.addr)?;
                w.try_opaque(&c.results, MAX_CALL_DATA)
                    .map_err(|_| Error::TooLong)?;
            }
            RpcbResult::Time(t) => {
                w.uint(*t);
            }
            RpcbResult::Netbuf(n) => n.write(&mut w)?,
            RpcbResult::AddrList(list) => {
                w.try_list(MAX_LIST, Error::TooMany, list, |w, e| e.write(w))?
            }
            RpcbResult::Stat(stats) => {
                for s in stats.iter() {
                    s.write(&mut w)?;
                }
            }
        }
        w.finish().map_err(|_| Error::TooLong)
    }
}

/// A call to program 100000, the portmapper or rpcbind, by version.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Request {
    /// A call to version 2, the portmapper.
    Pmap(PmapRequest),
    /// A call to version 3 or 4, rpcbind.
    Rpcb {
        /// 3 or 4.
        version: u32,
        /// What the call asks.
        request: RpcbRequest,
    },
}

impl Request {
    /// Reads the request a call makes. When the call is not one, the
    /// error's [`Error::status`] is what a portmapper replies with,
    /// unless [`silent_on_failure`]
    /// says it sends no reply. A call whose RPC version is not 2 is
    /// [`Error::RpcVersion`], whose reply is
    /// [`Error::reply`]. The credentials are not checked.
    pub fn from_call(call: &Call) -> Result<Request, Error> {
        if call.rpc_version != RPC_VERSION {
            return Err(Error::RpcVersion(call.rpc_version));
        }
        if call.program != PMAP_PROGRAM {
            return Err(Error::Program(call.program));
        }
        Self::read(call.version, call.procedure, &call.args)
    }

    /// Reads the complete arguments for a procedure of version 2, 3, or 4.
    /// The caller checks the RPC version, program, and credentials. Use
    /// [`Self::from_call`] to check the RPC version and program as well.
    pub fn read(version: u32, procedure: u32, args: &[u8]) -> Result<Request, Error> {
        if version == PMAP_VERSION {
            return Ok(Request::Pmap(PmapRequest::parse(procedure, args)?));
        }
        let request = RpcbRequest::parse(version, procedure, args)?;
        Ok(Request::Rpcb { version, request })
    }

    /// The version the request is for.
    pub fn version(&self) -> u32 {
        match self {
            Request::Pmap(_) => PMAP_VERSION,
            Request::Rpcb { version, .. } => *version,
        }
    }

    /// The procedure number.
    pub fn procedure(&self) -> u32 {
        match self {
            Request::Pmap(p) => p.procedure(),
            Request::Rpcb { request, .. } => request.procedure(),
        }
    }

    /// The call that makes this request, with AUTH_NONE. An rpcbind
    /// version that does not have the procedure is refused.
    pub fn to_call(&self) -> Result<Call, Error> {
        let args = match self {
            Request::Pmap(p) => p.to_args()?,
            Request::Rpcb { version, request } => {
                if !(request.min_version()..=RPCB_VERSION_HIGH).contains(version) {
                    return Err(Error::RequestVersion(*version));
                }
                request.to_args()?
            }
        };
        Ok(Call::new(
            PMAP_PROGRAM,
            self.version(),
            self.procedure(),
            args,
        ))
    }

    /// A call message that makes this request, with AUTH_NONE.
    pub fn call(&self, xid: u32) -> Result<Message, Error> {
        Ok(Message {
            xid,
            body: Body::Call(self.to_call()?),
        })
    }
}

/// The universal address of an IP address and port (RFC 5665, sections
/// 5.2.3.3 and 5.2.3.4): the address as text, then the port's high and
/// low bytes in decimal, all joined by dots. 10.0.0.5 port 2049 is
/// "10.0.0.5.8.1". An IPv6 flow label and scope ID have no place in it
/// and are left out. [`parse_uaddr`] always reads it back.
pub fn format_uaddr(addr: SocketAddr) -> String {
    let [hi, lo] = addr.port().to_be_bytes();
    format!("{}.{hi}.{lo}", addr.ip())
}

/// Reads a universal address of an IPv4 or IPv6 address and a port. It
/// returns `None` for anything else, including the paths of local
/// transports, a port byte over 255, and strings over [`MAX_UADDR`]
/// bytes. As in TI-RPC, a port byte may have leading zeros ("08").
pub fn parse_uaddr(s: &str) -> Option<SocketAddr> {
    if s.len() > MAX_UADDR {
        return None;
    }
    let mut parts = s.rsplitn(3, '.');
    let lo = port_byte(parts.next()?)?;
    let hi = port_byte(parts.next()?)?;
    let ip: IpAddr = parts.next()?.parse().ok()?;
    Some(SocketAddr::new(ip, u16::from_be_bytes([hi, lo])))
}

/// A byte in decimal: one or more digits, leading zeros allowed, with a
/// value of at most 255.
fn port_byte(s: &str) -> Option<u8> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// Writes a string of at most [`MAX_STRING`] bytes.
fn string(w: &mut Writer, s: &str) -> Result<(), Error> {
    if s.len() > MAX_STRING {
        return Err(Error::TooLong);
    }
    w.string(s);
    Ok(())
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{PMAP_PROGRAM, PmapResult, Request, RpcbResult, format_uaddr, parse_uaddr};
    use fictionet::stdlib::protocols::onc_rpc::Call;

    /// Reads any bytes as the arguments of every procedure of versions 1 to
    /// 5, and as the results of every procedure. Whatever reads is written
    /// back to the same bytes, and reads back the same. Reading arguments
    /// directly and from a call gives the same answer. Text that parses as a
    /// universal address is formatted and parses back the same.
    pub fn check(data: &[u8]) {
        for p in 0..14 {
            if let Ok(r) = PmapResult::parse(p, data) {
                let b = r.to_bytes().unwrap();
                assert_eq!(b, data);
                assert_eq!(PmapResult::parse(p, &b), Ok(r));
            }
            if let Ok(r) = RpcbResult::parse(p, data) {
                let b = r.to_bytes().unwrap();
                assert_eq!(b, data);
                assert_eq!(RpcbResult::parse(p, &b), Ok(r));
            }
            for v in 1..=5 {
                let call = Call::new(PMAP_PROGRAM, v, p, data.to_vec());
                assert_eq!(Request::read(v, p, data), Request::from_call(&call));
                if let Ok(req) = Request::from_call(&call) {
                    assert_eq!(req.to_call().unwrap(), call);
                }
            }
        }
        if let Ok(s) = std::str::from_utf8(data)
            && let Some(a) = parse_uaddr(s)
        {
            assert_eq!(parse_uaddr(&format_uaddr(a)), Some(a));
        }
    }
}


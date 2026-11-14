//! NFS version 3 and MOUNT version 3: reading and writing the arguments
//! and results of every procedure, with no I/O.
//!
//! Procedure-specific readers and writers handle NFS and MOUNT arguments and
//! results. RPC envelopes and TCP stream decoding come from `onc_rpc`. This
//! module has no `Wire` or `Decode` implementation of its own, file-server
//! server layer, or storage backend.
//!
//! NFS (Network File System) lets a client read and write files that live
//! on a server as if they were local. Version 3 is the one most servers
//! still offer. A client first asks the MOUNT program for the file handle
//! of an exported directory, then calls NFS procedures with handles:
//! LOOKUP a name in a directory to get the handle of what it names, READ
//! and WRITE a file, READDIR a directory, and so on. Both programs run
//! over ONC RPC. NFS listens on TCP and UDP port 2049, and MOUNT on
//! whatever port the portmapper gives for program 100005. This module
//! follows RFC 1813, which defines both, and RFC 1833 for the portmapper.
//!
//! Nothing here reads a socket. A world that plays a file server takes RPC
//! calls from the [`onc_rpc`](fictionet::stdlib::protocols::onc_rpc) module, reads each one's
//! arguments with [`Request::parse`] or [`MountRequest::parse`], and
//! answers with the results of a [`Response`] or [`MountResponse`]. Which
//! files exist, what they hold, and which handles name them is up to world
//! code. A world that plays a client writes calls with [`Request::call`]
//! and reads results with [`Response::parse`].
//!
//! For TCP, [`onc_rpc::messages`](fictionet::stdlib::protocols::onc_rpc::messages) combines record
//! marking, bounded assembly, and RPC parsing. Read NFS arguments with a
//! closure that passes the call's procedure number:
//!
//! ```
//! use fictionet::stdlib::{codec::{Decode, Stream}, protocols::{nfs, onc_rpc}};
//!
//! let requests = onc_rpc::messages(onc_rpc::MAX_RECORD).map(|message| {
//!     message.map(|message| match message.body {
//!         onc_rpc::Body::Call(call) => {
//!             // Route by program and version, and check RPC version first.
//!             let request = nfs::Request::parse(&call);
//!             Some((message.xid, call, request))
//!         }
//!         onc_rpc::Body::Reply(_) => None,
//!     })
//! });
//! let mut stream = Stream::new(requests);
//! assert!(stream.next().is_none());
//! ```
//!
//! File handles, names, paths, data, and lists have explicit limits.
//! Writers return an error when a value exceeds those limits or would
//! parse differently. They preserve counts, optional fields, and EOF flags.
//!
//! File names and paths are bytes, not text: RFC 1813 sets no character
//! set for them, and servers such as Linux's take any bytes but NUL and
//! `/` in a name. Host and group names in MOUNT results are text.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::nfs::{procedure, DirOp, FileHandle, LookupOk, Status, Request, Response};
//! use fictionet::stdlib::protocols::onc_rpc::{Accept, Body, Message, Reply};
//!
//! /// A server whose root directory, handle [1], holds one file: notes.txt.
//! fn answer(request: &Request) -> Response {
//!     match request {
//!         Request::Lookup(op) if op.dir.0 == [1] && op.name == b"notes.txt" => Response::Lookup(Ok(LookupOk {
//!             object: FileHandle(vec![2]),
//!             object_attributes: None,
//!             dir_attributes: None,
//!         })),
//!         Request::Lookup(_) => Response::Lookup(Err((Status::NoEnt, None))),
//!         other => Response::failed(other, Status::NotSupp),
//!     }
//! }
//!
//! // A client looks up notes.txt in the root. Call 9.
//! let lookup = Request::Lookup(DirOp { dir: FileHandle(vec![1]), name: "notes.txt".into() });
//! let message = Message::parse(&lookup.call(9).unwrap().to_bytes().unwrap()).unwrap();
//! let Body::Call(call) = &message.body else { panic!("not a call") };
//! let reply = match Request::parse(call) {
//!     Ok(request) => answer(&request).reply().unwrap(),
//!     Err(status) => Reply::accepted(status),
//! };
//! let bytes = message.reply(reply).to_bytes().unwrap();
//!
//! // The client reads the results.
//! let Body::Reply(Reply::Accepted { status: Accept::Success(results), .. }) = Message::parse(&bytes).unwrap().body
//! else {
//!     panic!("not a result")
//! };
//! // NFS3_OK, a 1-byte handle and its padding, and no attributes for either.
//! assert_eq!(results, [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
//! let Ok(Response::Lookup(Ok(found))) = Response::parse(procedure::LOOKUP, &results) else { panic!("not found") };
//! assert_eq!(found.object, FileHandle(vec![2]));
//! ```

use std::num::NonZeroU32;

use fictionet::stdlib::protocols::onc_rpc::{
    Accept, Call, Error, MAX_RECORD, Message, Reader, Reply, Writer,
};

/// The port NFS listens on, over TCP and UDP.
pub const PORT: u16 = 2049;
/// The NFS program number.
pub const NFS_PROGRAM: u32 = 100_003;
/// The NFS version this module reads and writes.
pub const NFS_VERSION: u32 = 3;
/// The MOUNT program number. Clients find its port through the portmapper.
pub const MOUNT_PROGRAM: u32 = 100_005;
/// The MOUNT version this module reads and writes.
pub const MOUNT_VERSION: u32 = 3;

/// The longest file handle, in bytes (NFS3_FHSIZE and FHSIZE3).
pub const MAX_FH: usize = 64;
/// The longest MOUNT directory path, in bytes (MNTPATHLEN).
pub const MAX_PATH: usize = 1024;
/// The longest host or group name in MOUNT results, in bytes (MNTNAMLEN).
pub const MAX_MOUNT_NAME: usize = 255;
/// The most bytes one READ result or WRITE call carries.
pub const MAX_DATA: usize = 1 << 20;
/// The most entries one READDIR or READDIRPLUS result holds. The byte
/// limit, [`MAX_DIR_BYTES`], is reached first unless names are short.
pub const MAX_DIR_ENTRIES: usize = 1 << 16;
/// The most bytes the entries of one READDIR or READDIRPLUS result take,
/// each with the word before it that says an entry follows. A client asks
/// for at most a count of bytes in all, and Linux servers answer at most
/// 1 MiB. Readers and writers refuse a longer list.
pub const MAX_DIR_BYTES: usize = 1 << 20;
/// The most authentication flavors one MNT result lists.
pub const MAX_AUTH_FLAVORS: usize = 16;
/// The most exports one EXPORT result lists.
pub const MAX_EXPORTS: usize = 1024;
/// The most bytes in one EXPORT result. Readers and writers refuse a
/// longer result. Without this limit, the longest paths and group lists
/// would make results of about 70 MB.
pub const MAX_EXPORT_BYTES: usize = 1 << 20;
/// The most groups one export lists.
pub const MAX_GROUPS: usize = 256;
/// The most mounts one DUMP result lists.
pub const MAX_MOUNTS: usize = 1024;
/// The length of a cookie verifier, a create verifier and a write
/// verifier, in bytes.
pub const VERIFIER_LEN: usize = 8;

/// NFS version 3 procedure numbers.
pub mod procedure {
    #![allow(missing_docs)]
    pub const NULL: u32 = 0;
    pub const GETATTR: u32 = 1;
    pub const SETATTR: u32 = 2;
    pub const LOOKUP: u32 = 3;
    pub const ACCESS: u32 = 4;
    pub const READLINK: u32 = 5;
    pub const READ: u32 = 6;
    pub const WRITE: u32 = 7;
    pub const CREATE: u32 = 8;
    pub const MKDIR: u32 = 9;
    pub const SYMLINK: u32 = 10;
    pub const MKNOD: u32 = 11;
    pub const REMOVE: u32 = 12;
    pub const RMDIR: u32 = 13;
    pub const RENAME: u32 = 14;
    pub const LINK: u32 = 15;
    pub const READDIR: u32 = 16;
    pub const READDIRPLUS: u32 = 17;
    pub const FSSTAT: u32 = 18;
    pub const FSINFO: u32 = 19;
    pub const PATHCONF: u32 = 20;
    pub const COMMIT: u32 = 21;
}

/// MOUNT version 3 procedure numbers.
pub mod mount_procedure {
    #![allow(missing_docs)]
    pub const NULL: u32 = 0;
    pub const MNT: u32 = 1;
    pub const DUMP: u32 = 2;
    pub const UMNT: u32 = 3;
    pub const UMNTALL: u32 = 4;
    pub const EXPORT: u32 = 5;
}

/// The bits of an ACCESS call and result: which kinds of access the
/// client asks about, and which the server allows.
pub mod access {
    /// Read data from a file or read a directory.
    pub const READ: u32 = 0x01;
    /// Look up a name in a directory. It means nothing for other files.
    pub const LOOKUP: u32 = 0x02;
    /// Rewrite existing file data or modify existing directory entries.
    pub const MODIFY: u32 = 0x04;
    /// Write new data or add directory entries.
    pub const EXTEND: u32 = 0x08;
    /// Delete an existing directory entry.
    pub const DELETE: u32 = 0x10;
    /// Run a file. It means nothing for a directory.
    pub const EXECUTE: u32 = 0x20;
}

/// The bits of the `properties` field of an FSINFO result.
pub mod fsf {
    /// The file system supports hard links.
    pub const LINK: u32 = 0x01;
    /// The file system supports symbolic links.
    pub const SYMLINK: u32 = 0x02;
    /// PATHCONF gives the same answers for every file in the file system.
    pub const HOMOGENEOUS: u32 = 0x08;
    /// The server can set a file's times through SETATTR.
    pub const CANSETTIME: u32 = 0x10;
}

/// Why an NFS procedure failed: an nfsstat3 other than NFS3_OK. A
/// successful result is the `Ok` side of a [`Response`]'s `Result`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    /// Not the owner (1).
    Perm,
    /// No such file or directory (2).
    NoEnt,
    /// A hard I/O error (5).
    Io,
    /// No such device or address (6).
    Nxio,
    /// Permission denied (13).
    Acces,
    /// The file exists (17).
    Exist,
    /// A link across devices (18).
    Xdev,
    /// No such device (19).
    Nodev,
    /// Not a directory (20).
    NotDir,
    /// Is a directory (21).
    IsDir,
    /// An argument is not valid (22).
    Inval,
    /// The file is too large (27).
    Fbig,
    /// No space left on the device (28).
    Nospc,
    /// The file system is read-only (30).
    Rofs,
    /// Too many hard links (31).
    Mlink,
    /// The name is too long (63).
    NameTooLong,
    /// The directory is not empty (66).
    NotEmpty,
    /// The quota is used up (69).
    Dquot,
    /// The file handle no longer names a file (70).
    Stale,
    /// Too many levels of remote paths (71).
    Remote,
    /// The file handle is not valid (10001).
    BadHandle,
    /// SETATTR's guard did not match the file's ctime (10002).
    NotSync,
    /// A READDIR cookie is stale (10003).
    BadCookie,
    /// The operation is not supported (10004).
    NotSupp,
    /// A buffer or request is too small (10005).
    TooSmall,
    /// The server failed in a way no other code covers (10006).
    ServerFault,
    /// The server does not create objects of that type (10007).
    BadType,
    /// The server is busy; the client should try again later (10008).
    Jukebox,
    /// Any other nonzero code. A code with a named variant makes the
    /// result unwritable because it would read back as that variant.
    Other(NonZeroU32),
}

impl Status {
    /// The nfsstat3 number.
    pub fn code(self) -> u32 {
        match self {
            Status::Perm => 1,
            Status::NoEnt => 2,
            Status::Io => 5,
            Status::Nxio => 6,
            Status::Acces => 13,
            Status::Exist => 17,
            Status::Xdev => 18,
            Status::Nodev => 19,
            Status::NotDir => 20,
            Status::IsDir => 21,
            Status::Inval => 22,
            Status::Fbig => 27,
            Status::Nospc => 28,
            Status::Rofs => 30,
            Status::Mlink => 31,
            Status::NameTooLong => 63,
            Status::NotEmpty => 66,
            Status::Dquot => 69,
            Status::Stale => 70,
            Status::Remote => 71,
            Status::BadHandle => 10001,
            Status::NotSync => 10002,
            Status::BadCookie => 10003,
            Status::NotSupp => 10004,
            Status::TooSmall => 10005,
            Status::ServerFault => 10006,
            Status::BadType => 10007,
            Status::Jukebox => 10008,
            Status::Other(n) => n.get(),
        }
    }

    /// The error for nfsstat3 `code`, or `None` for 0, NFS3_OK.
    pub fn from_code(code: u32) -> Option<Status> {
        Some(match code {
            1 => Status::Perm,
            2 => Status::NoEnt,
            5 => Status::Io,
            6 => Status::Nxio,
            13 => Status::Acces,
            17 => Status::Exist,
            18 => Status::Xdev,
            19 => Status::Nodev,
            20 => Status::NotDir,
            21 => Status::IsDir,
            22 => Status::Inval,
            27 => Status::Fbig,
            28 => Status::Nospc,
            30 => Status::Rofs,
            31 => Status::Mlink,
            63 => Status::NameTooLong,
            66 => Status::NotEmpty,
            69 => Status::Dquot,
            70 => Status::Stale,
            71 => Status::Remote,
            10001 => Status::BadHandle,
            10002 => Status::NotSync,
            10003 => Status::BadCookie,
            10004 => Status::NotSupp,
            10005 => Status::TooSmall,
            10006 => Status::ServerFault,
            10007 => Status::BadType,
            10008 => Status::Jukebox,
            n => Status::Other(NonZeroU32::new(n)?),
        })
    }
}

impl std::fmt::Display for Status {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = match self {
            Status::Perm => "not the owner",
            Status::NoEnt => "no such file or directory",
            Status::Io => "I/O error",
            Status::Nxio => "no such device or address",
            Status::Acces => "permission denied",
            Status::Exist => "file exists",
            Status::Xdev => "link across devices",
            Status::Nodev => "no such device",
            Status::NotDir => "not a directory",
            Status::IsDir => "is a directory",
            Status::Inval => "invalid argument",
            Status::Fbig => "file too large",
            Status::Nospc => "no space left on device",
            Status::Rofs => "read-only file system",
            Status::Mlink => "too many hard links",
            Status::NameTooLong => "name too long",
            Status::NotEmpty => "directory not empty",
            Status::Dquot => "quota exceeded",
            Status::Stale => "stale file handle",
            Status::Remote => "too many levels of remote paths",
            Status::BadHandle => "bad file handle",
            Status::NotSync => "update synchronization mismatch",
            Status::BadCookie => "stale READDIR cookie",
            Status::NotSupp => "operation not supported",
            Status::TooSmall => "buffer or request too small",
            Status::ServerFault => "server fault",
            Status::BadType => "object type not supported",
            Status::Jukebox => "server busy, try again later",
            Status::Other(n) => return write!(f, "NFS error {n}"),
        };
        f.write_str(text)
    }
}

impl std::error::Error for Status {}

/// A file handle: bytes the server chose to name a file. The client never
/// looks inside. At most [`MAX_FH`] bytes. A longer handle makes the writer
/// return an error. It is never replaced by a different handle.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct FileHandle(pub Vec<u8>);

impl FileHandle {
    /// Reads a handle (nfs_fh3, or fhandle3 in MOUNT).
    pub fn read(r: &mut Reader<'_>) -> Result<FileHandle, Error> {
        Ok(FileHandle(r.opaque(MAX_FH)?.to_vec()))
    }

    /// Writes the handle. More than [`MAX_FH`] bytes sets a writer error.
    pub fn write(&self, w: &mut Writer) {
        w.opaque_bounded(&self.0, MAX_FH);
    }
}

/// What kind of file an object is (ftype3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FileType {
    /// A regular file (1).
    Regular,
    /// A directory (2).
    Directory,
    /// A block device (3).
    Block,
    /// A character device (4).
    Character,
    /// A symbolic link (5).
    Symlink,
    /// A socket (6).
    Socket,
    /// A named pipe (7).
    Fifo,
}

impl FileType {
    /// The ftype3 number.
    pub fn code(self) -> u32 {
        match self {
            FileType::Regular => 1,
            FileType::Directory => 2,
            FileType::Block => 3,
            FileType::Character => 4,
            FileType::Symlink => 5,
            FileType::Socket => 6,
            FileType::Fifo => 7,
        }
    }

    /// The type for ftype3 `code`, if it is one.
    pub fn from_code(code: u32) -> Option<FileType> {
        Some(match code {
            1 => FileType::Regular,
            2 => FileType::Directory,
            3 => FileType::Block,
            4 => FileType::Character,
            5 => FileType::Symlink,
            6 => FileType::Socket,
            7 => FileType::Fifo,
            _ => return None,
        })
    }

    /// Reads an ftype3. A value outside 1 to 7 is refused.
    pub fn read(r: &mut Reader<'_>) -> Result<FileType, Error> {
        let n = r.uint()?;
        FileType::from_code(n).ok_or(Error::Discriminant(n))
    }

    /// Writes the ftype3.
    pub fn write(self, w: &mut Writer) {
        w.uint(self.code());
    }
}

/// A device's major and minor numbers (specdata3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SpecData {
    /// The major number.
    pub major: u32,
    /// The minor number.
    pub minor: u32,
}

impl SpecData {
    /// Reads a specdata3.
    pub fn read(r: &mut Reader<'_>) -> Result<SpecData, Error> {
        Ok(SpecData {
            major: r.uint()?,
            minor: r.uint()?,
        })
    }

    /// Writes the specdata3.
    pub fn write(self, w: &mut Writer) {
        w.uint(self.major).uint(self.minor);
    }
}

/// A time: seconds and nanoseconds since 1970-01-01 UTC (nfstime3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Time {
    /// Seconds.
    pub seconds: u32,
    /// Nanoseconds past the second.
    pub nseconds: u32,
}

impl Time {
    /// Reads an nfstime3.
    pub fn read(r: &mut Reader<'_>) -> Result<Time, Error> {
        Ok(Time {
            seconds: r.uint()?,
            nseconds: r.uint()?,
        })
    }

    /// Writes the nfstime3.
    pub fn write(self, w: &mut Writer) {
        w.uint(self.seconds).uint(self.nseconds);
    }
}

/// A file's attributes (fattr3): 84 bytes on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fattr {
    /// What kind of file it is.
    pub kind: FileType,
    /// The permission bits, as in Unix.
    pub mode: u32,
    /// How many hard links it has.
    pub nlink: u32,
    /// The owner's user ID.
    pub uid: u32,
    /// The group ID.
    pub gid: u32,
    /// The size in bytes.
    pub size: u64,
    /// The bytes of disk it takes.
    pub used: u64,
    /// The device numbers, for a block or character device.
    pub rdev: SpecData,
    /// Which file system it is on.
    pub fsid: u64,
    /// Its number within the file system.
    pub fileid: u64,
    /// When its data was last read.
    pub atime: Time,
    /// When its data was last changed.
    pub mtime: Time,
    /// When its attributes were last changed.
    pub ctime: Time,
}

impl Fattr {
    /// Reads an fattr3.
    pub fn read(r: &mut Reader<'_>) -> Result<Fattr, Error> {
        Ok(Fattr {
            kind: FileType::read(r)?,
            mode: r.uint()?,
            nlink: r.uint()?,
            uid: r.uint()?,
            gid: r.uint()?,
            size: r.uhyper()?,
            used: r.uhyper()?,
            rdev: SpecData::read(r)?,
            fsid: r.uhyper()?,
            fileid: r.uhyper()?,
            atime: Time::read(r)?,
            mtime: Time::read(r)?,
            ctime: Time::read(r)?,
        })
    }

    /// Writes the fattr3.
    pub fn write(&self, w: &mut Writer) {
        self.kind.write(w);
        w.uint(self.mode)
            .uint(self.nlink)
            .uint(self.uid)
            .uint(self.gid);
        w.uhyper(self.size).uhyper(self.used);
        self.rdev.write(w);
        w.uhyper(self.fsid).uhyper(self.fileid);
        self.atime.write(w);
        self.mtime.write(w);
        self.ctime.write(w);
    }
}

/// The attributes a server reports from before an operation, so a client
/// can tell whether its cache is still good (wcc_attr).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct WccAttr {
    /// The size in bytes.
    pub size: u64,
    /// When the data was last changed.
    pub mtime: Time,
    /// When the attributes were last changed.
    pub ctime: Time,
}

impl WccAttr {
    /// Reads a wcc_attr.
    pub fn read(r: &mut Reader<'_>) -> Result<WccAttr, Error> {
        Ok(WccAttr {
            size: r.uhyper()?,
            mtime: Time::read(r)?,
            ctime: Time::read(r)?,
        })
    }

    /// Writes the wcc_attr.
    pub fn write(&self, w: &mut Writer) {
        w.uhyper(self.size);
        self.mtime.write(w);
        self.ctime.write(w);
    }
}

/// Weak cache consistency data: an object's attributes from before and
/// after an operation that changed it (wcc_data). Either may be missing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct WccData {
    /// Some attributes from before (pre_op_attr).
    pub before: Option<WccAttr>,
    /// All attributes from after (post_op_attr).
    pub after: Option<Fattr>,
}

impl WccData {
    /// Reads a wcc_data.
    pub fn read(r: &mut Reader<'_>) -> Result<WccData, Error> {
        Ok(WccData {
            before: r.optional(WccAttr::read)?,
            after: read_post_op(r)?,
        })
    }

    /// Writes the wcc_data.
    pub fn write(&self, w: &mut Writer) {
        w.optional(self.before.as_ref(), |w, a| a.write(w));
        write_post_op(w, &self.after);
    }
}

/// Reads a post_op_attr: attributes a server may leave out.
pub fn read_post_op(r: &mut Reader<'_>) -> Result<Option<Fattr>, Error> {
    r.optional(Fattr::read)
}

/// Writes a post_op_attr.
pub fn write_post_op(w: &mut Writer, attributes: &Option<Fattr>) {
    w.optional(attributes.as_ref(), |w, a| a.write(w));
}

/// How SETATTR, or an operation that creates an object, sets a time
/// (set_atime and set_mtime).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SetTime {
    /// Leave it as it is (DONT_CHANGE, 0).
    #[default]
    DontChange,
    /// Set it to the server's clock (SET_TO_SERVER_TIME, 1).
    ServerTime,
    /// Set it to this time (SET_TO_CLIENT_TIME, 2).
    ClientTime(Time),
}

impl SetTime {
    /// Reads a set_atime or set_mtime. A time_how outside 0 to 2 is
    /// refused.
    pub fn read(r: &mut Reader<'_>) -> Result<SetTime, Error> {
        match r.uint()? {
            0 => Ok(SetTime::DontChange),
            1 => Ok(SetTime::ServerTime),
            2 => Ok(SetTime::ClientTime(Time::read(r)?)),
            n => Err(Error::Discriminant(n)),
        }
    }

    /// Writes the set_atime or set_mtime.
    pub fn write(self, w: &mut Writer) {
        match self {
            SetTime::DontChange => {
                w.uint(0);
            }
            SetTime::ServerTime => {
                w.uint(1);
            }
            SetTime::ClientTime(t) => {
                w.uint(2);
                t.write(w);
            }
        }
    }
}

/// The attributes a client asks to set (sattr3). A field that is `None`,
/// or a time that is [`SetTime::DontChange`], is left as it is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Sattr {
    /// The permission bits.
    pub mode: Option<u32>,
    /// The owner's user ID.
    pub uid: Option<u32>,
    /// The group ID.
    pub gid: Option<u32>,
    /// The size in bytes, to cut or extend the file to.
    pub size: Option<u64>,
    /// The last access time.
    pub atime: SetTime,
    /// The last change time.
    pub mtime: SetTime,
}

impl Sattr {
    /// Reads an sattr3.
    pub fn read(r: &mut Reader<'_>) -> Result<Sattr, Error> {
        Ok(Sattr {
            mode: r.optional(Reader::uint)?,
            uid: r.optional(Reader::uint)?,
            gid: r.optional(Reader::uint)?,
            size: r.optional(Reader::uhyper)?,
            atime: SetTime::read(r)?,
            mtime: SetTime::read(r)?,
        })
    }

    /// Writes the sattr3.
    pub fn write(&self, w: &mut Writer) {
        w.optional(self.mode.as_ref(), |w, v| {
            w.uint(*v);
        });
        w.optional(self.uid.as_ref(), |w, v| {
            w.uint(*v);
        });
        w.optional(self.gid.as_ref(), |w, v| {
            w.uint(*v);
        });
        w.optional(self.size.as_ref(), |w, v| {
            w.uhyper(*v);
        });
        self.atime.write(w);
        self.mtime.write(w);
    }
}

/// A name in a directory (diropargs3).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DirOp {
    /// The directory's handle.
    pub dir: FileHandle,
    /// The name, in whatever character set the client uses. RFC 1813
    /// sets no limit on filename3: how long a name may be is the file
    /// system's choice, which [`PathConfOk::name_max`] reports.
    pub name: Vec<u8>,
}

impl DirOp {
    /// Reads a diropargs3.
    pub fn read(r: &mut Reader<'_>) -> Result<DirOp, Error> {
        Ok(DirOp {
            dir: FileHandle::read(r)?,
            name: read_bytes(r)?,
        })
    }

    /// Writes the diropargs3.
    pub fn write(&self, w: &mut Writer) {
        self.dir.write(w);
        w.opaque(&self.name);
    }
}

/// How WRITE stores data before it answers (stable_how).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StableHow {
    /// The server may keep the data in memory until COMMIT (0).
    #[default]
    Unstable,
    /// The data must be on disk, but not every attribute (1).
    DataSync,
    /// The data and attributes must be on disk (2).
    FileSync,
}

impl StableHow {
    /// Reads a stable_how. A value outside 0 to 2 is refused.
    pub fn read(r: &mut Reader<'_>) -> Result<StableHow, Error> {
        match r.uint()? {
            0 => Ok(StableHow::Unstable),
            1 => Ok(StableHow::DataSync),
            2 => Ok(StableHow::FileSync),
            n => Err(Error::Discriminant(n)),
        }
    }

    /// Writes the stable_how.
    pub fn write(self, w: &mut Writer) {
        w.uint(match self {
            StableHow::Unstable => 0,
            StableHow::DataSync => 1,
            StableHow::FileSync => 2,
        });
    }
}

/// How CREATE makes a file (createhow3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CreateHow {
    /// Make the file, or use it if it exists (UNCHECKED, 0).
    Unchecked(Sattr),
    /// Make the file, and fail if it exists (GUARDED, 1).
    Guarded(Sattr),
    /// Make the file once, marked with this verifier, so that a retried
    /// call does not fail (EXCLUSIVE, 2).
    Exclusive([u8; VERIFIER_LEN]),
}

impl CreateHow {
    /// Reads a createhow3. A mode outside 0 to 2 is refused.
    pub fn read(r: &mut Reader<'_>) -> Result<CreateHow, Error> {
        match r.uint()? {
            0 => Ok(CreateHow::Unchecked(Sattr::read(r)?)),
            1 => Ok(CreateHow::Guarded(Sattr::read(r)?)),
            2 => Ok(CreateHow::Exclusive(read_verifier(r)?)),
            n => Err(Error::Discriminant(n)),
        }
    }

    /// Writes the createhow3.
    pub fn write(&self, w: &mut Writer) {
        match self {
            CreateHow::Unchecked(a) => {
                w.uint(0);
                a.write(w);
            }
            CreateHow::Guarded(a) => {
                w.uint(1);
                a.write(w);
            }
            CreateHow::Exclusive(v) => {
                w.uint(2).opaque_fixed(v);
            }
        }
    }
}

/// What MKNOD makes (mknoddata3). Only devices, sockets and named pipes
/// carry attributes. A server answers the other types with
/// [`Status::BadType`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MknodData {
    /// A character device.
    Character {
        /// The attributes to set.
        attributes: Sattr,
        /// The device numbers.
        spec: SpecData,
    },
    /// A block device.
    Block {
        /// The attributes to set.
        attributes: Sattr,
        /// The device numbers.
        spec: SpecData,
    },
    /// A socket, with the attributes to set.
    Socket(Sattr),
    /// A named pipe, with the attributes to set.
    Fifo(Sattr),
    /// A regular file, which MKNOD does not make.
    Regular,
    /// A directory, which MKNOD does not make.
    Directory,
    /// A symbolic link, which MKNOD does not make.
    Symlink,
}

impl MknodData {
    /// The type of file it makes.
    pub fn kind(&self) -> FileType {
        match self {
            MknodData::Character { .. } => FileType::Character,
            MknodData::Block { .. } => FileType::Block,
            MknodData::Socket(_) => FileType::Socket,
            MknodData::Fifo(_) => FileType::Fifo,
            MknodData::Regular => FileType::Regular,
            MknodData::Directory => FileType::Directory,
            MknodData::Symlink => FileType::Symlink,
        }
    }

    /// Reads a mknoddata3.
    pub fn read(r: &mut Reader<'_>) -> Result<MknodData, Error> {
        Ok(match FileType::read(r)? {
            FileType::Character => MknodData::Character {
                attributes: Sattr::read(r)?,
                spec: SpecData::read(r)?,
            },
            FileType::Block => MknodData::Block {
                attributes: Sattr::read(r)?,
                spec: SpecData::read(r)?,
            },
            FileType::Socket => MknodData::Socket(Sattr::read(r)?),
            FileType::Fifo => MknodData::Fifo(Sattr::read(r)?),
            FileType::Regular => MknodData::Regular,
            FileType::Directory => MknodData::Directory,
            FileType::Symlink => MknodData::Symlink,
        })
    }

    /// Writes the mknoddata3.
    pub fn write(&self, w: &mut Writer) {
        self.kind().write(w);
        match self {
            MknodData::Character { attributes, spec } | MknodData::Block { attributes, spec } => {
                attributes.write(w);
                spec.write(w);
            }
            MknodData::Socket(a) | MknodData::Fifo(a) => a.write(w),
            MknodData::Regular | MknodData::Directory | MknodData::Symlink => {}
        }
    }
}

/// The arguments of an NFS version 3 call: what a client asks a server to
/// do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    /// Procedure 0: do nothing. Clients use it to check the server is up.
    Null,
    /// Procedure 1: get a file's attributes.
    GetAttr(FileHandle),
    /// Procedure 2: set a file's attributes.
    SetAttr {
        /// The file.
        object: FileHandle,
        /// The attributes to set.
        attributes: Sattr,
        /// If given, set them only if the file's ctime is this.
        guard: Option<Time>,
    },
    /// Procedure 3: look up a name in a directory.
    Lookup(DirOp),
    /// Procedure 4: ask which kinds of access, of the [`access`] bits
    /// given, the caller has.
    Access {
        /// The file.
        object: FileHandle,
        /// The [`access`] bits to check.
        access: u32,
    },
    /// Procedure 5: read a symbolic link's target.
    ReadLink(FileHandle),
    /// Procedure 6: read `count` bytes from `offset`.
    Read {
        /// The file.
        file: FileHandle,
        /// Where to start.
        offset: u64,
        /// How many bytes to read.
        count: u32,
    },
    /// Procedure 7: write data at `offset`.
    Write {
        /// The file.
        file: FileHandle,
        /// Where to start.
        offset: u64,
        /// How many bytes to write. Readers and writers refuse a count
        /// that differs from the data length.
        count: u32,
        /// How the server must store it before it answers.
        stable: StableHow,
        /// The data, at most [`MAX_DATA`] bytes. More data makes the
        /// request unwritable.
        data: Vec<u8>,
    },
    /// Procedure 8: make a regular file.
    Create {
        /// The directory and name.
        location: DirOp,
        /// How to make it.
        how: CreateHow,
    },
    /// Procedure 9: make a directory.
    Mkdir {
        /// The directory and name.
        location: DirOp,
        /// The attributes to set.
        attributes: Sattr,
    },
    /// Procedure 10: make a symbolic link.
    Symlink {
        /// The directory and name.
        location: DirOp,
        /// The attributes to set.
        attributes: Sattr,
        /// The link's target. RFC 1813 sets no limit on nfspath3.
        target: Vec<u8>,
    },
    /// Procedure 11: make a device, socket or named pipe.
    Mknod {
        /// The directory and name.
        location: DirOp,
        /// What to make.
        what: MknodData,
    },
    /// Procedure 12: remove a file.
    Remove(DirOp),
    /// Procedure 13: remove an empty directory.
    Rmdir(DirOp),
    /// Procedure 14: rename a file or directory.
    Rename {
        /// The old directory and name.
        from: DirOp,
        /// The new directory and name.
        to: DirOp,
    },
    /// Procedure 15: make a hard link to a file.
    Link {
        /// The file.
        file: FileHandle,
        /// Where the new link goes.
        link: DirOp,
    },
    /// Procedure 16: read names from a directory.
    ReadDir {
        /// The directory.
        dir: FileHandle,
        /// Where to go on from: 0 at the start, then the last entry's
        /// cookie.
        cookie: u64,
        /// The verifier from the last result, or zeros at the start.
        cookieverf: [u8; VERIFIER_LEN],
        /// The most bytes of results the client takes.
        count: u32,
    },
    /// Procedure 17: read names, attributes and handles from a directory.
    ReadDirPlus {
        /// The directory.
        dir: FileHandle,
        /// Where to go on from.
        cookie: u64,
        /// The verifier from the last result, or zeros at the start.
        cookieverf: [u8; VERIFIER_LEN],
        /// The most bytes of names and cookies the client takes.
        dircount: u32,
        /// The most bytes of results the client takes.
        maxcount: u32,
    },
    /// Procedure 18: get a file system's space and file counts.
    FsStat(FileHandle),
    /// Procedure 19: get a file system's limits and preferences.
    FsInfo(FileHandle),
    /// Procedure 20: get the POSIX pathconf values for a file.
    PathConf(FileHandle),
    /// Procedure 21: put data written unstably on disk.
    Commit {
        /// The file.
        file: FileHandle,
        /// Where the range starts.
        offset: u64,
        /// How many bytes, or 0 for all from `offset` on.
        count: u32,
    },
}

impl Request {
    /// Reads the request a call makes. When the call is not one, the error
    /// is the status a server replies with: the wrong program, a version
    /// other than 3, a procedure past COMMIT, or arguments that do not
    /// read or have bytes left over.
    pub fn parse(call: &Call) -> Result<Request, Accept> {
        if call.program != NFS_PROGRAM {
            return Err(Accept::ProgUnavail);
        }
        if call.version != NFS_VERSION {
            return Err(Accept::ProgMismatch {
                low: NFS_VERSION,
                high: NFS_VERSION,
            });
        }
        if call.procedure > procedure::COMMIT {
            return Err(Accept::ProcUnavail);
        }
        Request::read(call.procedure, &call.args).map_err(|_| Accept::GarbageArgs)
    }

    /// Reads the arguments `args` of procedure `procedure`. They must end
    /// where the last field does. A procedure past COMMIT is refused as
    /// [`Error::Discriminant`].
    pub fn read(procedure: u32, args: &[u8]) -> Result<Request, Error> {
        let r = &mut Reader::new(args);
        let request = match procedure {
            procedure::NULL => Request::Null,
            procedure::GETATTR => Request::GetAttr(FileHandle::read(r)?),
            procedure::SETATTR => Request::SetAttr {
                object: FileHandle::read(r)?,
                attributes: Sattr::read(r)?,
                guard: r.optional(Time::read)?,
            },
            procedure::LOOKUP => Request::Lookup(DirOp::read(r)?),
            procedure::ACCESS => Request::Access {
                object: FileHandle::read(r)?,
                access: r.uint()?,
            },
            procedure::READLINK => Request::ReadLink(FileHandle::read(r)?),
            procedure::READ => Request::Read {
                file: FileHandle::read(r)?,
                offset: r.uhyper()?,
                count: r.uint()?,
            },
            procedure::WRITE => {
                let file = FileHandle::read(r)?;
                let offset = r.uhyper()?;
                let count = r.uint()?;
                let stable = StableHow::read(r)?;
                Request::Write {
                    file,
                    offset,
                    count,
                    stable,
                    data: read_data(r, count)?,
                }
            }
            procedure::CREATE => Request::Create {
                location: DirOp::read(r)?,
                how: CreateHow::read(r)?,
            },
            procedure::MKDIR => Request::Mkdir {
                location: DirOp::read(r)?,
                attributes: Sattr::read(r)?,
            },
            procedure::SYMLINK => Request::Symlink {
                location: DirOp::read(r)?,
                attributes: Sattr::read(r)?,
                target: read_bytes(r)?,
            },
            procedure::MKNOD => Request::Mknod {
                location: DirOp::read(r)?,
                what: MknodData::read(r)?,
            },
            procedure::REMOVE => Request::Remove(DirOp::read(r)?),
            procedure::RMDIR => Request::Rmdir(DirOp::read(r)?),
            procedure::RENAME => Request::Rename {
                from: DirOp::read(r)?,
                to: DirOp::read(r)?,
            },
            procedure::LINK => Request::Link {
                file: FileHandle::read(r)?,
                link: DirOp::read(r)?,
            },
            procedure::READDIR => Request::ReadDir {
                dir: FileHandle::read(r)?,
                cookie: r.uhyper()?,
                cookieverf: read_verifier(r)?,
                count: r.uint()?,
            },
            procedure::READDIRPLUS => Request::ReadDirPlus {
                dir: FileHandle::read(r)?,
                cookie: r.uhyper()?,
                cookieverf: read_verifier(r)?,
                dircount: r.uint()?,
                maxcount: r.uint()?,
            },
            procedure::FSSTAT => Request::FsStat(FileHandle::read(r)?),
            procedure::FSINFO => Request::FsInfo(FileHandle::read(r)?),
            procedure::PATHCONF => Request::PathConf(FileHandle::read(r)?),
            procedure::COMMIT => Request::Commit {
                file: FileHandle::read(r)?,
                offset: r.uhyper()?,
                count: r.uint()?,
            },
            n => return Err(Error::Discriminant(n)),
        };
        r.finish()?;
        Ok(request)
    }

    /// The procedure number.
    pub fn procedure(&self) -> u32 {
        match self {
            Request::Null => procedure::NULL,
            Request::GetAttr(_) => procedure::GETATTR,
            Request::SetAttr { .. } => procedure::SETATTR,
            Request::Lookup(_) => procedure::LOOKUP,
            Request::Access { .. } => procedure::ACCESS,
            Request::ReadLink(_) => procedure::READLINK,
            Request::Read { .. } => procedure::READ,
            Request::Write { .. } => procedure::WRITE,
            Request::Create { .. } => procedure::CREATE,
            Request::Mkdir { .. } => procedure::MKDIR,
            Request::Symlink { .. } => procedure::SYMLINK,
            Request::Mknod { .. } => procedure::MKNOD,
            Request::Remove(_) => procedure::REMOVE,
            Request::Rmdir(_) => procedure::RMDIR,
            Request::Rename { .. } => procedure::RENAME,
            Request::Link { .. } => procedure::LINK,
            Request::ReadDir { .. } => procedure::READDIR,
            Request::ReadDirPlus { .. } => procedure::READDIRPLUS,
            Request::FsStat(_) => procedure::FSSTAT,
            Request::FsInfo(_) => procedure::FSINFO,
            Request::PathConf(_) => procedure::PATHCONF,
            Request::Commit { .. } => procedure::COMMIT,
        }
    }

    /// The call's arguments, which [`Request::read`] always reads back.
    /// Handles, names, or paths over their limits return [`Error::TooLong`].
    /// WRITE data above [`MAX_DATA`], a count that differs from the data
    /// length, or any field that would read differently returns [`Error::Unwritable`].
    pub fn to_args(&self) -> Result<Vec<u8>, Error> {
        let w = &mut Writer::new();
        match self {
            Request::Null => {}
            Request::GetAttr(fh)
            | Request::ReadLink(fh)
            | Request::FsStat(fh)
            | Request::FsInfo(fh)
            | Request::PathConf(fh) => fh.write(w),
            Request::SetAttr {
                object,
                attributes,
                guard,
            } => {
                object.write(w);
                attributes.write(w);
                w.optional(guard.as_ref(), |w, t| t.write(w));
            }
            Request::Lookup(op) | Request::Remove(op) | Request::Rmdir(op) => op.write(w),
            Request::Access { object, access } => {
                object.write(w);
                w.uint(*access);
            }
            Request::Read {
                file,
                offset,
                count,
            }
            | Request::Commit {
                file,
                offset,
                count,
            } => {
                file.write(w);
                w.uhyper(*offset).uint(*count);
            }
            Request::Write {
                file,
                offset,
                count,
                stable,
                data,
            } => {
                if data.len() > MAX_DATA || usize::try_from(*count).ok() != Some(data.len()) {
                    return Err(Error::Unwritable);
                }
                file.write(w);
                w.uhyper(*offset).uint(*count);
                stable.write(w);
                w.opaque(data);
                // Every WRITE field is validated above; avoid copying the data to read it back.
                return std::mem::take(w).finish();
            }
            Request::Create { location, how } => {
                location.write(w);
                how.write(w);
            }
            Request::Mkdir {
                location,
                attributes,
            } => {
                location.write(w);
                attributes.write(w);
            }
            Request::Symlink {
                location,
                attributes,
                target,
            } => {
                location.write(w);
                attributes.write(w);
                w.opaque(target);
            }
            Request::Mknod { location, what } => {
                location.write(w);
                what.write(w);
            }
            Request::Rename { from, to } => {
                from.write(w);
                to.write(w);
            }
            Request::Link { file, link } => {
                file.write(w);
                link.write(w);
            }
            Request::ReadDir {
                dir,
                cookie,
                cookieverf,
                count,
            } => {
                dir.write(w);
                w.uhyper(*cookie).opaque_fixed(cookieverf).uint(*count);
            }
            Request::ReadDirPlus {
                dir,
                cookie,
                cookieverf,
                dircount,
                maxcount,
            } => {
                dir.write(w);
                w.uhyper(*cookie)
                    .opaque_fixed(cookieverf)
                    .uint(*dircount)
                    .uint(*maxcount);
            }
        }
        std::mem::take(w).finish_value(self, |bytes| Self::read(self.procedure(), bytes))
    }

    /// A call message that makes this request, with AUTH_NONE. A world
    /// that needs AUTH_SYS sets the call's `cred` afterwards.
    pub fn call(&self, xid: u32) -> Result<Message, Error> {
        let call = Call::new(NFS_PROGRAM, NFS_VERSION, self.procedure(), self.to_args()?);
        Ok(Message {
            xid,
            body: fictionet::stdlib::protocols::onc_rpc::Body::Call(call),
        })
    }
}

/// What came of an NFS procedure: `Ok` with the successful results, or
/// `Err` with the error and the results a failure still carries.
pub type Outcome<T, F> = Result<T, (Status, F)>;

/// The results of a successful LOOKUP.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LookupOk {
    /// The handle of what the name names.
    pub object: FileHandle,
    /// Its attributes.
    pub object_attributes: Option<Fattr>,
    /// The directory's attributes.
    pub dir_attributes: Option<Fattr>,
}

/// The results of a successful ACCESS.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AccessOk {
    /// The file's attributes.
    pub attributes: Option<Fattr>,
    /// The [`access`] bits the caller has, of those it asked about.
    pub access: u32,
}

/// The results of a successful READLINK.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadLinkOk {
    /// The link's attributes.
    pub attributes: Option<Fattr>,
    /// The link's target. RFC 1813 sets no limit on nfspath3.
    pub target: Vec<u8>,
}

/// The results of a successful READ.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadOk {
    /// The file's attributes.
    pub attributes: Option<Fattr>,
    /// How many bytes were read. Readers and writers refuse a count
    /// that differs from the data length.
    pub count: u32,
    /// Whether the read reached the end of the file. The writer preserves it.
    pub eof: bool,
    /// The data, at most [`MAX_DATA`] bytes. More data makes the result
    /// unwritable.
    pub data: Vec<u8>,
}

/// The results of a successful WRITE.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WriteOk {
    /// The file's attributes from before and after.
    pub wcc: WccData,
    /// How many bytes were written.
    pub count: u32,
    /// How the data was stored.
    pub committed: StableHow,
    /// A value that changes when the server restarts, so a client knows
    /// to write unstable data again.
    pub verf: [u8; VERIFIER_LEN],
}

/// The results of a successful CREATE, MKDIR, SYMLINK or MKNOD.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CreateOk {
    /// The new object's handle, if the server gives it. A handle longer
    /// than [`MAX_FH`] makes the result unwritable.
    pub object: Option<FileHandle>,
    /// The new object's attributes.
    pub attributes: Option<Fattr>,
    /// The directory's attributes from before and after.
    pub dir_wcc: WccData,
}

/// The results of RENAME, whether it worked or not.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RenameWcc {
    /// The old directory's attributes from before and after.
    pub from_dir: WccData,
    /// The new directory's attributes from before and after.
    pub to_dir: WccData,
}

/// The results of LINK, whether it worked or not.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LinkWcc {
    /// The file's attributes.
    pub attributes: Option<Fattr>,
    /// The directory's attributes from before and after.
    pub dir_wcc: WccData,
}

/// One name in a READDIR result (entry3).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Entry {
    /// The file's number within the file system.
    pub fileid: u64,
    /// The name.
    pub name: Vec<u8>,
    /// Where a later READDIR goes on from after this entry.
    pub cookie: u64,
}

/// The results of a successful READDIR.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadDirOk {
    /// The directory's attributes.
    pub attributes: Option<Fattr>,
    /// The verifier to send with the next READDIR.
    pub cookieverf: [u8; VERIFIER_LEN],
    /// The names, at most [`MAX_DIR_ENTRIES`] and [`MAX_DIR_BYTES`].
    /// A longer list makes the result unwritable.
    pub entries: Vec<Entry>,
    /// Whether the list reaches the end of the directory.
    pub eof: bool,
}

/// One name in a READDIRPLUS result, with its attributes and handle
/// (entryplus3).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EntryPlus {
    /// The file's number within the file system.
    pub fileid: u64,
    /// The name.
    pub name: Vec<u8>,
    /// Where a later READDIRPLUS goes on from after this entry.
    pub cookie: u64,
    /// The file's attributes.
    pub attributes: Option<Fattr>,
    /// The file's handle. A handle longer than [`MAX_FH`] makes the
    /// result unwritable.
    pub handle: Option<FileHandle>,
}

/// The results of a successful READDIRPLUS.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReadDirPlusOk {
    /// The directory's attributes.
    pub attributes: Option<Fattr>,
    /// The verifier to send with the next READDIRPLUS.
    pub cookieverf: [u8; VERIFIER_LEN],
    /// The entries, at most [`MAX_DIR_ENTRIES`] and [`MAX_DIR_BYTES`].
    /// A longer list makes the result unwritable.
    pub entries: Vec<EntryPlus>,
    /// Whether the list reaches the end of the directory.
    pub eof: bool,
}

/// The results of a successful FSSTAT.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FsStatOk {
    /// The attributes of the file asked about.
    pub attributes: Option<Fattr>,
    /// Total bytes.
    pub tbytes: u64,
    /// Free bytes.
    pub fbytes: u64,
    /// Free bytes the caller may use.
    pub abytes: u64,
    /// Total file slots.
    pub tfiles: u64,
    /// Free file slots.
    pub ffiles: u64,
    /// Free file slots the caller may use.
    pub afiles: u64,
    /// How many seconds these numbers stay the same, or 0 if they may
    /// change at any time.
    pub invarsec: u32,
}

/// The results of a successful FSINFO.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FsInfoOk {
    /// The attributes of the file asked about.
    pub attributes: Option<Fattr>,
    /// The largest READ the server takes.
    pub rtmax: u32,
    /// The READ size the server prefers.
    pub rtpref: u32,
    /// READ sizes should be a multiple of this.
    pub rtmult: u32,
    /// The largest WRITE the server takes.
    pub wtmax: u32,
    /// The WRITE size the server prefers.
    pub wtpref: u32,
    /// WRITE sizes should be a multiple of this.
    pub wtmult: u32,
    /// The READDIR count the server prefers.
    pub dtpref: u32,
    /// The largest file size.
    pub maxfilesize: u64,
    /// How fine the server's times are.
    pub time_delta: Time,
    /// The [`fsf`] bits.
    pub properties: u32,
}

/// The results of a successful PATHCONF.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PathConfOk {
    /// The file's attributes.
    pub attributes: Option<Fattr>,
    /// The most hard links a file may have.
    pub linkmax: u32,
    /// The longest name, in bytes.
    pub name_max: u32,
    /// Whether a longer name is refused rather than cut short.
    pub no_trunc: bool,
    /// Whether only a privileged user may change a file's owner.
    pub chown_restricted: bool,
    /// Whether names ignore case.
    pub case_insensitive: bool,
    /// Whether names keep the case they were made with.
    pub case_preserving: bool,
}

/// The results of a successful COMMIT.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CommitOk {
    /// The file's attributes from before and after.
    pub wcc: WccData,
    /// The same verifier WRITE gives, so the client can tell whether the
    /// server restarted.
    pub verf: [u8; VERIFIER_LEN],
}

/// The results of an NFS version 3 procedure: what a server answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Response {
    /// To NULL: nothing.
    Null,
    /// To GETATTR: the attributes. A failure carries nothing more.
    GetAttr(Result<Fattr, Status>),
    /// To SETATTR: the file's attributes from before and after.
    SetAttr(Outcome<WccData, WccData>),
    /// To LOOKUP. A failure carries the directory's attributes.
    Lookup(Outcome<LookupOk, Option<Fattr>>),
    /// To ACCESS. A failure carries the file's attributes.
    Access(Outcome<AccessOk, Option<Fattr>>),
    /// To READLINK. A failure carries the link's attributes.
    ReadLink(Outcome<ReadLinkOk, Option<Fattr>>),
    /// To READ. A failure carries the file's attributes.
    Read(Outcome<ReadOk, Option<Fattr>>),
    /// To WRITE. A failure carries the file's attributes from before and
    /// after.
    Write(Outcome<WriteOk, WccData>),
    /// To CREATE. A failure carries the directory's attributes from
    /// before and after.
    Create(Outcome<CreateOk, WccData>),
    /// To MKDIR, like CREATE.
    Mkdir(Outcome<CreateOk, WccData>),
    /// To SYMLINK, like CREATE.
    Symlink(Outcome<CreateOk, WccData>),
    /// To MKNOD, like CREATE.
    Mknod(Outcome<CreateOk, WccData>),
    /// To REMOVE: the directory's attributes from before and after.
    Remove(Outcome<WccData, WccData>),
    /// To RMDIR: the parent directory's attributes from before and after.
    Rmdir(Outcome<WccData, WccData>),
    /// To RENAME: both directories' attributes from before and after.
    Rename(Outcome<RenameWcc, RenameWcc>),
    /// To LINK: the file's attributes and the directory's.
    Link(Outcome<LinkWcc, LinkWcc>),
    /// To READDIR. A failure carries the directory's attributes.
    ReadDir(Outcome<ReadDirOk, Option<Fattr>>),
    /// To READDIRPLUS. A failure carries the directory's attributes.
    ReadDirPlus(Outcome<ReadDirPlusOk, Option<Fattr>>),
    /// To FSSTAT. A failure carries the file's attributes.
    FsStat(Outcome<FsStatOk, Option<Fattr>>),
    /// To FSINFO. A failure carries the file's attributes.
    FsInfo(Outcome<FsInfoOk, Option<Fattr>>),
    /// To PATHCONF. A failure carries the file's attributes.
    PathConf(Outcome<PathConfOk, Option<Fattr>>),
    /// To COMMIT. A failure carries the file's attributes from before and
    /// after.
    Commit(Outcome<CommitOk, WccData>),
}

impl Response {
    /// The response that answers `request` with `error`, leaving out
    /// every attribute a failure may carry. NULL cannot fail, so it is
    /// answered with [`Response::Null`].
    pub fn failed(request: &Request, error: Status) -> Response {
        let attrs = (error, None);
        let wcc = (error, WccData::default());
        match request {
            Request::Null => Response::Null,
            Request::GetAttr(_) => Response::GetAttr(Err(error)),
            Request::SetAttr { .. } => Response::SetAttr(Err(wcc)),
            Request::Lookup(_) => Response::Lookup(Err(attrs)),
            Request::Access { .. } => Response::Access(Err(attrs)),
            Request::ReadLink(_) => Response::ReadLink(Err(attrs)),
            Request::Read { .. } => Response::Read(Err(attrs)),
            Request::Write { .. } => Response::Write(Err(wcc)),
            Request::Create { .. } => Response::Create(Err(wcc)),
            Request::Mkdir { .. } => Response::Mkdir(Err(wcc)),
            Request::Symlink { .. } => Response::Symlink(Err(wcc)),
            Request::Mknod { .. } => Response::Mknod(Err(wcc)),
            Request::Remove(_) => Response::Remove(Err(wcc)),
            Request::Rmdir(_) => Response::Rmdir(Err(wcc)),
            Request::Rename { .. } => Response::Rename(Err((error, RenameWcc::default()))),
            Request::Link { .. } => Response::Link(Err((error, LinkWcc::default()))),
            Request::ReadDir { .. } => Response::ReadDir(Err(attrs)),
            Request::ReadDirPlus { .. } => Response::ReadDirPlus(Err(attrs)),
            Request::FsStat(_) => Response::FsStat(Err(attrs)),
            Request::FsInfo(_) => Response::FsInfo(Err(attrs)),
            Request::PathConf(_) => Response::PathConf(Err(attrs)),
            Request::Commit { .. } => Response::Commit(Err(wcc)),
        }
    }

    /// Reads the results `results` of procedure `procedure`, as a client
    /// does. They must end where the last field does. A procedure past
    /// COMMIT is refused as [`Error::Discriminant`].
    pub fn parse(procedure: u32, results: &[u8]) -> Result<Response, Error> {
        let r = &mut Reader::new(results);
        let response = match procedure {
            procedure::NULL => Response::Null,
            procedure::GETATTR => Response::GetAttr(
                read_outcome(r, Fattr::read, |_| Ok(())).map(|o| o.map_err(|(e, ())| e))?,
            ),
            procedure::SETATTR => Response::SetAttr(read_outcome(r, WccData::read, WccData::read)?),
            procedure::LOOKUP => Response::Lookup(read_outcome(
                r,
                |r| {
                    Ok(LookupOk {
                        object: FileHandle::read(r)?,
                        object_attributes: read_post_op(r)?,
                        dir_attributes: read_post_op(r)?,
                    })
                },
                read_post_op,
            )?),
            procedure::ACCESS => Response::Access(read_outcome(
                r,
                |r| {
                    Ok(AccessOk {
                        attributes: read_post_op(r)?,
                        access: r.uint()?,
                    })
                },
                read_post_op,
            )?),
            procedure::READLINK => Response::ReadLink(read_outcome(
                r,
                |r| {
                    Ok(ReadLinkOk {
                        attributes: read_post_op(r)?,
                        target: read_bytes(r)?,
                    })
                },
                read_post_op,
            )?),
            procedure::READ => Response::Read(read_outcome(
                r,
                |r| {
                    let attributes = read_post_op(r)?;
                    let count = r.uint()?;
                    let eof = r.bool()?;
                    Ok(ReadOk {
                        attributes,
                        count,
                        eof,
                        data: read_data(r, count)?,
                    })
                },
                read_post_op,
            )?),
            procedure::WRITE => Response::Write(read_outcome(
                r,
                |r| {
                    Ok(WriteOk {
                        wcc: WccData::read(r)?,
                        count: r.uint()?,
                        committed: StableHow::read(r)?,
                        verf: read_verifier(r)?,
                    })
                },
                WccData::read,
            )?),
            procedure::CREATE => Response::Create(read_outcome(r, read_create_ok, WccData::read)?),
            procedure::MKDIR => Response::Mkdir(read_outcome(r, read_create_ok, WccData::read)?),
            procedure::SYMLINK => {
                Response::Symlink(read_outcome(r, read_create_ok, WccData::read)?)
            }
            procedure::MKNOD => Response::Mknod(read_outcome(r, read_create_ok, WccData::read)?),
            procedure::REMOVE => Response::Remove(read_outcome(r, WccData::read, WccData::read)?),
            procedure::RMDIR => Response::Rmdir(read_outcome(r, WccData::read, WccData::read)?),
            procedure::RENAME => {
                Response::Rename(read_outcome(r, read_rename_wcc, read_rename_wcc)?)
            }
            procedure::LINK => Response::Link(read_outcome(r, read_link_wcc, read_link_wcc)?),
            procedure::READDIR => Response::ReadDir(read_outcome(
                r,
                |r| {
                    Ok(ReadDirOk {
                        attributes: read_post_op(r)?,
                        cookieverf: read_verifier(r)?,
                        entries: r.list(MAX_DIR_ENTRIES, MAX_DIR_BYTES, |r| {
                            Ok(Entry {
                                fileid: r.uhyper()?,
                                name: read_bytes(r)?,
                                cookie: r.uhyper()?,
                            })
                        })?,
                        eof: r.bool()?,
                    })
                },
                read_post_op,
            )?),
            procedure::READDIRPLUS => Response::ReadDirPlus(read_outcome(
                r,
                |r| {
                    Ok(ReadDirPlusOk {
                        attributes: read_post_op(r)?,
                        cookieverf: read_verifier(r)?,
                        entries: r.list(MAX_DIR_ENTRIES, MAX_DIR_BYTES, |r| {
                            Ok(EntryPlus {
                                fileid: r.uhyper()?,
                                name: read_bytes(r)?,
                                cookie: r.uhyper()?,
                                attributes: read_post_op(r)?,
                                handle: r.optional(FileHandle::read)?,
                            })
                        })?,
                        eof: r.bool()?,
                    })
                },
                read_post_op,
            )?),
            procedure::FSSTAT => Response::FsStat(read_outcome(
                r,
                |r| {
                    Ok(FsStatOk {
                        attributes: read_post_op(r)?,
                        tbytes: r.uhyper()?,
                        fbytes: r.uhyper()?,
                        abytes: r.uhyper()?,
                        tfiles: r.uhyper()?,
                        ffiles: r.uhyper()?,
                        afiles: r.uhyper()?,
                        invarsec: r.uint()?,
                    })
                },
                read_post_op,
            )?),
            procedure::FSINFO => Response::FsInfo(read_outcome(
                r,
                |r| {
                    Ok(FsInfoOk {
                        attributes: read_post_op(r)?,
                        rtmax: r.uint()?,
                        rtpref: r.uint()?,
                        rtmult: r.uint()?,
                        wtmax: r.uint()?,
                        wtpref: r.uint()?,
                        wtmult: r.uint()?,
                        dtpref: r.uint()?,
                        maxfilesize: r.uhyper()?,
                        time_delta: Time::read(r)?,
                        properties: r.uint()?,
                    })
                },
                read_post_op,
            )?),
            procedure::PATHCONF => Response::PathConf(read_outcome(
                r,
                |r| {
                    Ok(PathConfOk {
                        attributes: read_post_op(r)?,
                        linkmax: r.uint()?,
                        name_max: r.uint()?,
                        no_trunc: r.bool()?,
                        chown_restricted: r.bool()?,
                        case_insensitive: r.bool()?,
                        case_preserving: r.bool()?,
                    })
                },
                read_post_op,
            )?),
            procedure::COMMIT => Response::Commit(read_outcome(
                r,
                |r| {
                    Ok(CommitOk {
                        wcc: WccData::read(r)?,
                        verf: read_verifier(r)?,
                    })
                },
                WccData::read,
            )?),
            n => return Err(Error::Discriminant(n)),
        };
        r.finish()?;
        Ok(response)
    }

    /// The procedure this answers.
    pub fn procedure(&self) -> u32 {
        match self {
            Response::Null => procedure::NULL,
            Response::GetAttr(_) => procedure::GETATTR,
            Response::SetAttr(_) => procedure::SETATTR,
            Response::Lookup(_) => procedure::LOOKUP,
            Response::Access(_) => procedure::ACCESS,
            Response::ReadLink(_) => procedure::READLINK,
            Response::Read(_) => procedure::READ,
            Response::Write(_) => procedure::WRITE,
            Response::Create(_) => procedure::CREATE,
            Response::Mkdir(_) => procedure::MKDIR,
            Response::Symlink(_) => procedure::SYMLINK,
            Response::Mknod(_) => procedure::MKNOD,
            Response::Remove(_) => procedure::REMOVE,
            Response::Rmdir(_) => procedure::RMDIR,
            Response::Rename(_) => procedure::RENAME,
            Response::Link(_) => procedure::LINK,
            Response::ReadDir(_) => procedure::READDIR,
            Response::ReadDirPlus(_) => procedure::READDIRPLUS,
            Response::FsStat(_) => procedure::FSSTAT,
            Response::FsInfo(_) => procedure::FSINFO,
            Response::PathConf(_) => procedure::PATHCONF,
            Response::Commit(_) => procedure::COMMIT,
        }
    }

    /// The results in XDR, which [`Response::parse`] always reads back.
    /// Fields or lists over their limits return [`Error::TooLong`].
    /// Counts that differ from the data length or enum variants that read
    /// differently return [`Error::Unwritable`]. EOF flags are preserved.
    pub fn to_results(&self) -> Result<Vec<u8>, Error> {
        let w = &mut Writer::new();
        match self {
            Response::Null => {}
            Response::GetAttr(res) => match res {
                Ok(a) => {
                    w.uint(0);
                    a.write(w);
                }
                Err(e) => {
                    w.uint(e.code());
                }
            },
            Response::SetAttr(res) | Response::Remove(res) | Response::Rmdir(res) => {
                write_outcome(w, res, |w, d| d.write(w), |w, d| d.write(w))
            }
            Response::Lookup(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    ok.object.write(w);
                    write_post_op(w, &ok.object_attributes);
                    write_post_op(w, &ok.dir_attributes);
                },
                write_post_op,
            ),
            Response::Access(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.uint(ok.access);
                },
                write_post_op,
            ),
            Response::ReadLink(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.opaque(&ok.target);
                },
                write_post_op,
            ),
            Response::Read(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.uint(ok.count).bool(ok.eof);
                    w.opaque_bounded(&ok.data, MAX_DATA);
                },
                write_post_op,
            ),
            Response::Write(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    ok.wcc.write(w);
                    w.uint(ok.count);
                    ok.committed.write(w);
                    w.opaque_fixed(&ok.verf);
                },
                |w, d| d.write(w),
            ),
            Response::Create(res)
            | Response::Mkdir(res)
            | Response::Symlink(res)
            | Response::Mknod(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    w.optional(ok.object.as_ref(), |w, fh| fh.write(w));
                    write_post_op(w, &ok.attributes);
                    ok.dir_wcc.write(w);
                },
                |w, d| d.write(w),
            ),
            Response::Rename(res) => {
                let both = |w: &mut Writer, d: &RenameWcc| {
                    d.from_dir.write(w);
                    d.to_dir.write(w);
                };
                write_outcome(w, res, both, both)
            }
            Response::Link(res) => {
                let both = |w: &mut Writer, d: &LinkWcc| {
                    write_post_op(w, &d.attributes);
                    d.dir_wcc.write(w);
                };
                write_outcome(w, res, both, both)
            }
            Response::ReadDir(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.opaque_fixed(&ok.cookieverf);
                    let named = ok.entries.iter();
                    w.list(named, MAX_DIR_ENTRIES, MAX_DIR_BYTES, |w, e| {
                        w.uhyper(e.fileid);
                        w.opaque(&e.name);
                        w.uhyper(e.cookie);
                    });
                    w.bool(ok.eof);
                },
                write_post_op,
            ),
            Response::ReadDirPlus(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.opaque_fixed(&ok.cookieverf);
                    let named = ok.entries.iter();
                    w.list(named, MAX_DIR_ENTRIES, MAX_DIR_BYTES, |w, e| {
                        w.uhyper(e.fileid);
                        w.opaque(&e.name);
                        w.uhyper(e.cookie);
                        write_post_op(w, &e.attributes);
                        w.optional(e.handle.as_ref(), |w, fh| fh.write(w));
                    });
                    w.bool(ok.eof);
                },
                write_post_op,
            ),
            Response::FsStat(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.uhyper(ok.tbytes).uhyper(ok.fbytes).uhyper(ok.abytes);
                    w.uhyper(ok.tfiles)
                        .uhyper(ok.ffiles)
                        .uhyper(ok.afiles)
                        .uint(ok.invarsec);
                },
                write_post_op,
            ),
            Response::FsInfo(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.uint(ok.rtmax).uint(ok.rtpref).uint(ok.rtmult);
                    w.uint(ok.wtmax).uint(ok.wtpref).uint(ok.wtmult);
                    w.uint(ok.dtpref).uhyper(ok.maxfilesize);
                    ok.time_delta.write(w);
                    w.uint(ok.properties);
                },
                write_post_op,
            ),
            Response::PathConf(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    write_post_op(w, &ok.attributes);
                    w.uint(ok.linkmax).uint(ok.name_max);
                    w.bool(ok.no_trunc)
                        .bool(ok.chown_restricted)
                        .bool(ok.case_insensitive)
                        .bool(ok.case_preserving);
                },
                write_post_op,
            ),
            Response::Commit(res) => write_outcome(
                w,
                res,
                |w, ok| {
                    ok.wcc.write(w);
                    w.opaque_fixed(&ok.verf);
                },
                |w, d| d.write(w),
            ),
        }
        std::mem::take(w).finish_value(self, |bytes| Self::parse(self.procedure(), bytes))
    }

    /// An RPC reply that carries these results, with an AUTH_NONE
    /// verifier.
    pub fn reply(&self) -> Result<Reply, Error> {
        Ok(Reply::success(self.to_results()?))
    }
}

/// Why a MOUNT procedure failed: a mountstat3 other than MNT3_OK.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MountStatus {
    /// Not the owner (1).
    Perm,
    /// No such file or directory (2).
    NoEnt,
    /// An I/O error (5).
    Io,
    /// Permission denied (13).
    Acces,
    /// Not a directory (20).
    NotDir,
    /// An argument is not valid (22).
    Inval,
    /// The path is too long (63).
    NameTooLong,
    /// The operation is not supported (10004).
    NotSupp,
    /// The server failed in a way no other code covers (10006).
    ServerFault,
    /// Any other nonzero code. A code with a named variant makes the
    /// result unwritable because it would read back as that variant.
    Other(NonZeroU32),
}

impl MountStatus {
    /// The mountstat3 number.
    pub fn code(self) -> u32 {
        match self {
            MountStatus::Perm => 1,
            MountStatus::NoEnt => 2,
            MountStatus::Io => 5,
            MountStatus::Acces => 13,
            MountStatus::NotDir => 20,
            MountStatus::Inval => 22,
            MountStatus::NameTooLong => 63,
            MountStatus::NotSupp => 10004,
            MountStatus::ServerFault => 10006,
            MountStatus::Other(n) => n.get(),
        }
    }

    /// The error for mountstat3 `code`, or `None` for 0, MNT3_OK.
    pub fn from_code(code: u32) -> Option<MountStatus> {
        Some(match code {
            1 => MountStatus::Perm,
            2 => MountStatus::NoEnt,
            5 => MountStatus::Io,
            13 => MountStatus::Acces,
            20 => MountStatus::NotDir,
            22 => MountStatus::Inval,
            63 => MountStatus::NameTooLong,
            10004 => MountStatus::NotSupp,
            10006 => MountStatus::ServerFault,
            n => MountStatus::Other(NonZeroU32::new(n)?),
        })
    }
}

impl std::fmt::Display for MountStatus {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let text = match self {
            MountStatus::Perm => "not the owner",
            MountStatus::NoEnt => "no such file or directory",
            MountStatus::Io => "I/O error",
            MountStatus::Acces => "permission denied",
            MountStatus::NotDir => "not a directory",
            MountStatus::Inval => "invalid argument",
            MountStatus::NameTooLong => "path too long",
            MountStatus::NotSupp => "operation not supported",
            MountStatus::ServerFault => "server fault",
            MountStatus::Other(n) => return write!(f, "MOUNT error {n}"),
        };
        f.write_str(text)
    }
}

impl std::error::Error for MountStatus {}

/// The arguments of a MOUNT version 3 call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MountRequest {
    /// Procedure 0: do nothing.
    Null,
    /// Procedure 1: get the handle of an exported directory, by its path
    /// on the server, at most [`MAX_PATH`] bytes. A longer path makes the
    /// request unwritable.
    Mnt(Vec<u8>),
    /// Procedure 2: list which hosts have mounted what.
    Dump,
    /// Procedure 3: say the caller no longer uses this path.
    Umnt(Vec<u8>),
    /// Procedure 4: say the caller no longer uses any path.
    UmntAll,
    /// Procedure 5: list the exported directories.
    Export,
}

impl MountRequest {
    /// Reads the request a call makes. When the call is not one, the error
    /// is the status a server replies with, as for [`Request::parse`].
    pub fn parse(call: &Call) -> Result<MountRequest, Accept> {
        if call.program != MOUNT_PROGRAM {
            return Err(Accept::ProgUnavail);
        }
        if call.version != MOUNT_VERSION {
            return Err(Accept::ProgMismatch {
                low: MOUNT_VERSION,
                high: MOUNT_VERSION,
            });
        }
        if call.procedure > mount_procedure::EXPORT {
            return Err(Accept::ProcUnavail);
        }
        MountRequest::read(call.procedure, &call.args).map_err(|_| Accept::GarbageArgs)
    }

    /// Reads the arguments `args` of MOUNT procedure `procedure`. A
    /// procedure past EXPORT is refused as [`Error::Discriminant`].
    pub fn read(procedure: u32, args: &[u8]) -> Result<MountRequest, Error> {
        let r = &mut Reader::new(args);
        let request = match procedure {
            mount_procedure::NULL => MountRequest::Null,
            mount_procedure::MNT => MountRequest::Mnt(read_path(r)?),
            mount_procedure::DUMP => MountRequest::Dump,
            mount_procedure::UMNT => MountRequest::Umnt(read_path(r)?),
            mount_procedure::UMNTALL => MountRequest::UmntAll,
            mount_procedure::EXPORT => MountRequest::Export,
            n => return Err(Error::Discriminant(n)),
        };
        r.finish()?;
        Ok(request)
    }

    /// The procedure number.
    pub fn procedure(&self) -> u32 {
        match self {
            MountRequest::Null => mount_procedure::NULL,
            MountRequest::Mnt(_) => mount_procedure::MNT,
            MountRequest::Dump => mount_procedure::DUMP,
            MountRequest::Umnt(_) => mount_procedure::UMNT,
            MountRequest::UmntAll => mount_procedure::UMNTALL,
            MountRequest::Export => mount_procedure::EXPORT,
        }
    }

    /// The call's arguments. Paths above [`MAX_PATH`] return [`Error::TooLong`].
    pub fn to_args(&self) -> Result<Vec<u8>, Error> {
        let mut w = Writer::new();
        if let MountRequest::Mnt(path) | MountRequest::Umnt(path) = self {
            w.opaque_bounded(path, MAX_PATH);
        }
        w.finish_value(self, |bytes| Self::read(self.procedure(), bytes))
    }

    /// A call message that makes this request, with AUTH_NONE.
    pub fn call(&self, xid: u32) -> Result<Message, Error> {
        let call = Call::new(
            MOUNT_PROGRAM,
            MOUNT_VERSION,
            self.procedure(),
            self.to_args()?,
        );
        Ok(Message {
            xid,
            body: fictionet::stdlib::protocols::onc_rpc::Body::Call(call),
        })
    }
}

/// The results of a successful MNT.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Mounted {
    /// The handle of the exported directory: the root of what the client
    /// sees.
    pub handle: FileHandle,
    /// The RPC authentication flavors the server takes, such as
    /// [`flavor::SYS`](fictionet::stdlib::protocols::onc_rpc::flavor::SYS). At most
    /// [`MAX_AUTH_FLAVORS`].
    pub auth_flavors: Vec<u32>,
}

/// One mount in a DUMP result (mountbody).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct MountEntry {
    /// The client's host name, at most [`MAX_MOUNT_NAME`] bytes.
    /// A longer name makes the result unwritable.
    pub hostname: String,
    /// The path it mounted, at most [`MAX_PATH`] bytes.
    /// A longer path makes the result unwritable.
    pub directory: Vec<u8>,
}

/// One exported directory in an EXPORT result (exportnode).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ExportEntry {
    /// The path, at most [`MAX_PATH`] bytes. A longer path makes the
    /// result unwritable.
    pub directory: Vec<u8>,
    /// The hosts or groups that may mount it, each at most
    /// [`MAX_MOUNT_NAME`] bytes, and at most [`MAX_GROUPS`] of them. An
    /// empty list means any host may. Longer names or lists make the
    /// result unwritable.
    pub groups: Vec<String>,
}

/// The results of a MOUNT version 3 procedure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MountResponse {
    /// To NULL: nothing.
    Null,
    /// To MNT: the handle, or why there is none.
    Mnt(Result<Mounted, MountStatus>),
    /// To DUMP: the mounts, at most [`MAX_MOUNTS`].
    Dump(Vec<MountEntry>),
    /// To UMNT: nothing.
    Umnt,
    /// To UMNTALL: nothing.
    UmntAll,
    /// To EXPORT: the exports, at most [`MAX_EXPORTS`] and [`MAX_EXPORT_BYTES`].
    /// Readers and writers refuse larger lists.
    Export(Vec<ExportEntry>),
}

impl MountResponse {
    /// Reads the results `results` of MOUNT procedure `procedure`. A
    /// procedure past EXPORT is refused as [`Error::Discriminant`].
    pub fn parse(procedure: u32, results: &[u8]) -> Result<MountResponse, Error> {
        let r = &mut Reader::new(results);
        let response = match procedure {
            mount_procedure::NULL => MountResponse::Null,
            mount_procedure::MNT => MountResponse::Mnt(match MountStatus::from_code(r.uint()?) {
                None => Ok(Mounted {
                    handle: FileHandle::read(r)?,
                    auth_flavors: r.array(MAX_AUTH_FLAVORS, Reader::uint)?,
                }),
                Some(e) => Err(e),
            }),
            mount_procedure::DUMP => MountResponse::Dump(r.list(MAX_MOUNTS, usize::MAX, |r| {
                Ok(MountEntry {
                    hostname: read_mount_name(r)?,
                    directory: read_path(r)?,
                })
            })?),
            mount_procedure::UMNT => MountResponse::Umnt,
            mount_procedure::UMNTALL => MountResponse::UmntAll,
            mount_procedure::EXPORT => {
                MountResponse::Export(r.list(MAX_EXPORTS, EXPORT_LIST_BYTES, |r| {
                    Ok(ExportEntry {
                        directory: read_path(r)?,
                        groups: r.list(MAX_GROUPS, usize::MAX, read_mount_name)?,
                    })
                })?)
            }
            n => return Err(Error::Discriminant(n)),
        };
        r.finish()?;
        Ok(response)
    }

    /// The procedure this answers.
    pub fn procedure(&self) -> u32 {
        match self {
            MountResponse::Null => mount_procedure::NULL,
            MountResponse::Mnt(_) => mount_procedure::MNT,
            MountResponse::Dump(_) => mount_procedure::DUMP,
            MountResponse::Umnt => mount_procedure::UMNT,
            MountResponse::UmntAll => mount_procedure::UMNTALL,
            MountResponse::Export(_) => mount_procedure::EXPORT,
        }
    }

    /// The results in XDR, which [`MountResponse::parse`] always reads
    /// back. Handles, names, paths, and lists over their limits return
    /// [`Error::TooLong`]. Error variants that alias a named status return
    /// [`Error::Unwritable`].
    pub fn to_results(&self) -> Result<Vec<u8>, Error> {
        let w = &mut Writer::new();
        match self {
            MountResponse::Null | MountResponse::Umnt | MountResponse::UmntAll => {}
            MountResponse::Mnt(Ok(m)) => {
                w.uint(0);
                m.handle.write(w);
                if m.auth_flavors.len() > MAX_AUTH_FLAVORS {
                    return Err(Error::TooLong(
                        u32::try_from(m.auth_flavors.len()).unwrap_or(u32::MAX),
                    ));
                }
                let flavors = &m.auth_flavors;
                w.array(flavors, |w, f| {
                    w.uint(*f);
                });
            }
            MountResponse::Mnt(Err(e)) => {
                w.uint(e.code());
            }
            MountResponse::Dump(mounts) => {
                let kept = mounts.iter();
                w.list(kept, MAX_MOUNTS, usize::MAX, |w, m| {
                    w.opaque_bounded(m.hostname.as_bytes(), MAX_MOUNT_NAME);
                    w.opaque_bounded(&m.directory, MAX_PATH);
                });
            }
            MountResponse::Export(exports) => {
                // One export is at most about 68 KB, so the first always
                // fits in EXPORT_LIST_BYTES.
                let kept = exports.iter();
                w.list(kept, MAX_EXPORTS, EXPORT_LIST_BYTES, |w, e| {
                    w.opaque_bounded(&e.directory, MAX_PATH);
                    w.list(e.groups.iter(), MAX_GROUPS, usize::MAX, |w, g| {
                        w.opaque_bounded(g.as_bytes(), MAX_MOUNT_NAME);
                    });
                });
            }
        }
        std::mem::take(w).finish_value(self, |bytes| Self::parse(self.procedure(), bytes))
    }

    /// An RPC reply that carries these results, with an AUTH_NONE
    /// verifier.
    pub fn reply(&self) -> Result<Reply, Error> {
        Ok(Reply::success(self.to_results()?))
    }
}

/// Reads a union on nfsstat3: `ok` for NFS3_OK, else the error and `fail`.
fn read_outcome<'a, T, F>(
    r: &mut Reader<'a>,
    ok: impl FnOnce(&mut Reader<'a>) -> Result<T, Error>,
    fail: impl FnOnce(&mut Reader<'a>) -> Result<F, Error>,
) -> Result<Outcome<T, F>, Error> {
    match Status::from_code(r.uint()?) {
        None => Ok(Ok(ok(r)?)),
        Some(e) => Ok(Err((e, fail(r)?))),
    }
}

/// Writes a union on nfsstat3.
fn write_outcome<T, F>(
    w: &mut Writer,
    res: &Outcome<T, F>,
    ok: impl FnOnce(&mut Writer, &T),
    fail: impl FnOnce(&mut Writer, &F),
) {
    match res {
        Ok(t) => {
            w.uint(0);
            ok(w, t);
        }
        Err((e, f)) => {
            w.uint(e.code());
            fail(w, f);
        }
    }
}

/// The most bytes the items of an EXPORT list take: all of
/// [`MAX_EXPORT_BYTES`] but the word that ends the list.
const EXPORT_LIST_BYTES: usize = MAX_EXPORT_BYTES - 4;

/// Reads variable-length data of at most [`MAX_DATA`] bytes, which must be
/// `count` bytes long.
fn read_data(r: &mut Reader<'_>, count: u32) -> Result<Vec<u8>, Error> {
    let data = r.opaque(MAX_DATA)?;
    if data.len() != count as usize {
        return Err(Error::TooLong(count.max(data.len() as u32)));
    }
    Ok(data.to_vec())
}

fn read_create_ok(r: &mut Reader<'_>) -> Result<CreateOk, Error> {
    Ok(CreateOk {
        object: r.optional(FileHandle::read)?,
        attributes: read_post_op(r)?,
        dir_wcc: WccData::read(r)?,
    })
}

fn read_rename_wcc(r: &mut Reader<'_>) -> Result<RenameWcc, Error> {
    Ok(RenameWcc {
        from_dir: WccData::read(r)?,
        to_dir: WccData::read(r)?,
    })
}

fn read_link_wcc(r: &mut Reader<'_>) -> Result<LinkWcc, Error> {
    Ok(LinkWcc {
        attributes: read_post_op(r)?,
        dir_wcc: WccData::read(r)?,
    })
}

fn read_verifier(r: &mut Reader<'_>) -> Result<[u8; VERIFIER_LEN], Error> {
    let b = r.opaque_fixed(VERIFIER_LEN)?;
    let mut v = [0; VERIFIER_LEN];
    v.copy_from_slice(b);
    Ok(v)
}

/// Variable-length bytes with no limit of their own, such as a name or a
/// link's target. They are copied only once all of them are in the input,
/// and no field longer than one RPC message, [`MAX_RECORD`], is read.
fn read_bytes(r: &mut Reader<'_>) -> Result<Vec<u8>, Error> {
    Ok(r.opaque(MAX_RECORD)?.to_vec())
}

fn read_path(r: &mut Reader<'_>) -> Result<Vec<u8>, Error> {
    Ok(r.opaque(MAX_PATH)?.to_vec())
}

fn read_mount_name(r: &mut Reader<'_>) -> Result<String, Error> {
    Ok(r.string(MAX_MOUNT_NAME)?.to_owned())
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{MountRequest, MountResponse, Request, Response};

    /// Checks procedure round trips and READ and WRITE data counts.
    pub fn check(p: u32, bytes: &[u8]) {
        if let Ok(req) = Request::read(p, bytes) {
            assert_eq!(req.to_args().unwrap(), bytes);
            if let Request::Write { count, data, .. } = &req {
                assert_eq!(*count as usize, data.len());
            }
        }
        if let Ok(resp) = Response::parse(p, bytes) {
            assert_eq!(resp.to_results().unwrap(), bytes);
            if let Response::Read(Ok(ok)) = &resp {
                assert_eq!(ok.count as usize, ok.data.len());
            }
        }
        if let Ok(req) = MountRequest::read(p, bytes) {
            assert_eq!(req.to_args().unwrap(), bytes);
        }
        if let Ok(resp) = MountResponse::parse(p, bytes) {
            assert_eq!(resp.to_results().unwrap(), bytes);
        }
    }
}


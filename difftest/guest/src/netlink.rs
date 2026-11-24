//! The two route-netlink requests the guest needs: set a link up, add an
//! address (RFC 3549 messages, as `ip link set up` and `ip addr add` send).

use std::io;
use std::os::fd::{AsRawFd, OwnedFd};

use nix::net::if_::if_nametoindex;
use nix::sys::socket::{
    AddressFamily, MsgFlags, NetlinkAddr, SockFlag, SockProtocol, SockType, bind, recv, sendto,
    socket,
};

const RTM_NEWLINK: u16 = 16;
const RTM_NEWADDR: u16 = 20;
const NLMSG_ERROR: u16 = 2;
const NLM_F_REQUEST: u16 = 0x1;
const NLM_F_ACK: u16 = 0x4;
const NLM_F_EXCL: u16 = 0x200;
const NLM_F_CREATE: u16 = 0x400;
const IFF_UP: u32 = 0x1;
const IFA_ADDRESS: u16 = 1;
const IFLA_MTU: u16 = 4;
const IFA_LOCAL: u16 = 2;
const IFA_F_NODAD: u8 = 0x02;
const AF_INET: u8 = 2;
const AF_INET6: u8 = 10;

/// A route-netlink socket.
pub struct Socket(OwnedFd);

fn index(name: &str) -> io::Result<u32> {
    if_nametoindex(name).map_err(io::Error::from)
}

fn attribute(out: &mut Vec<u8>, kind: u16, data: &[u8]) {
    let len = 4 + data.len();
    out.extend_from_slice(&(len as u16).to_ne_bytes());
    out.extend_from_slice(&kind.to_ne_bytes());
    out.extend_from_slice(data);
    while !out.len().is_multiple_of(4) {
        out.push(0);
    }
}

impl Socket {
    /// Opens and binds the socket.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn open() -> io::Result<Self> {
        let fd = socket(
            AddressFamily::Netlink,
            SockType::Raw,
            SockFlag::empty(),
            SockProtocol::NetlinkRoute,
        )?;
        bind(fd.as_raw_fd(), &NetlinkAddr::new(0, 0))?;
        Ok(Self(fd))
    }

    fn request(&self, kind: u16, flags: u16, body: &[u8]) -> io::Result<()> {
        let mut message = Vec::with_capacity(16 + body.len());
        message.extend_from_slice(&((16 + body.len()) as u32).to_ne_bytes());
        message.extend_from_slice(&kind.to_ne_bytes());
        message.extend_from_slice(&(flags | NLM_F_REQUEST | NLM_F_ACK).to_ne_bytes());
        message.extend_from_slice(&1u32.to_ne_bytes());
        message.extend_from_slice(&0u32.to_ne_bytes());
        message.extend_from_slice(body);
        sendto(
            self.0.as_raw_fd(),
            &message,
            &NetlinkAddr::new(0, 0),
            MsgFlags::empty(),
        )?;
        let mut answer = [0u8; 1024];
        let n = recv(self.0.as_raw_fd(), &mut answer, MsgFlags::empty())?;
        if n < 20 || u16::from_ne_bytes([answer[4], answer[5]]) != NLMSG_ERROR {
            return Err(io::Error::other("netlink: no acknowledgement"));
        }
        let code = i32::from_ne_bytes([answer[16], answer[17], answer[18], answer[19]]);
        if code == 0 {
            Ok(())
        } else {
            Err(io::Error::from_raw_os_error(-code))
        }
    }

    /// Sets the link `name` up.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn link_up(&self, name: &str) -> io::Result<()> {
        let mut body = vec![0u8, 0, 0, 0];
        body.extend_from_slice(&(index(name)? as i32).to_ne_bytes());
        body.extend_from_slice(&IFF_UP.to_ne_bytes());
        body.extend_from_slice(&IFF_UP.to_ne_bytes());
        self.request(RTM_NEWLINK, 0, &body)
    }

    /// Sets the link `name`'s MTU.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn set_mtu(&self, name: &str, mtu: u32) -> io::Result<()> {
        let mut body = vec![0u8, 0, 0, 0];
        body.extend_from_slice(&(index(name)? as i32).to_ne_bytes());
        body.extend_from_slice(&0u32.to_ne_bytes());
        body.extend_from_slice(&0u32.to_ne_bytes());
        attribute(&mut body, IFLA_MTU, &mtu.to_ne_bytes());
        self.request(RTM_NEWLINK, 0, &body)
    }

    /// Adds `address/prefix` (4 or 16 octets) to the link `name`.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn add_address(&self, name: &str, address: &[u8], prefix: u8) -> io::Result<()> {
        let family = if address.len() == 4 {
            AF_INET
        } else {
            AF_INET6
        };
        let mut body = vec![family, prefix, IFA_F_NODAD, 0];
        body.extend_from_slice(&index(name)?.to_ne_bytes());
        attribute(&mut body, IFA_ADDRESS, address);
        if family == AF_INET {
            attribute(&mut body, IFA_LOCAL, address);
        }
        self.request(RTM_NEWADDR, NLM_F_CREATE | NLM_F_EXCL, &body)
    }
}

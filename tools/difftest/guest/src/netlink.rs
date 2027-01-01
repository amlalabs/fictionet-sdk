//! The route-netlink requests the guest needs: set a link up, add or
//! remove an address, add or remove a route, give a route its metrics, put
//! a queueing discipline on a link (RFC 3549 messages, as `ip link set up`,
//! `ip addr add`, `ip route add` and `tc qdisc replace` send), and the
//! card's offloads (`ethtool -K`).

use std::io;
use std::os::fd::{AsRawFd, OwnedFd};

use nix::net::if_::if_nametoindex;
use nix::sys::socket::{
    AddressFamily, MsgFlags, NetlinkAddr, SockFlag, SockProtocol, SockType, bind, recv, sendto,
    socket,
};

const RTM_NEWLINK: u16 = 16;
const RTM_NEWADDR: u16 = 20;
const RTM_NEWROUTE: u16 = 24;
const RTM_NEWQDISC: u16 = 36;
const RTM_DELQDISC: u16 = 37;
const NLMSG_ERROR: u16 = 2;
const NLM_F_REQUEST: u16 = 0x1;
const NLM_F_ACK: u16 = 0x4;
const NLM_F_REPLACE: u16 = 0x100;
const NLM_F_EXCL: u16 = 0x200;
const NLM_F_CREATE: u16 = 0x400;
const IFF_UP: u32 = 0x1;
const IFA_ADDRESS: u16 = 1;
const IFLA_MTU: u16 = 4;
const IFA_LOCAL: u16 = 2;
const IFA_F_NODAD: u8 = 0x02;
const AF_INET: u8 = 2;
const AF_INET6: u8 = 10;
const RTA_DST: u16 = 1;
const RTA_OIF: u16 = 4;
const RTA_GATEWAY: u16 = 5;
const RTA_PRIORITY: u16 = 6;
const RTA_PREFSRC: u16 = 7;
const RTA_METRICS: u16 = 8;
const RTPROT_KERNEL: u8 = 2;
const RTPROT_BOOT: u8 = 3;
const TCA_KIND: u16 = 1;
const TCA_OPTIONS: u16 = 2;
const TCA_NETEM_RATE: u16 = 6;
const TCA_NETEM_LATENCY64: u16 = 10;
const TCA_FQ_CE_THRESHOLD: u16 = 12;
const TC_H_ROOT: u32 = 0xffff_ffff;
const SIOCETHTOOL: libc::Ioctl = 0x8946;
/// `ethtool -K eth0 gso`.
pub const ETHTOOL_SGSO: u32 = 0x24;
/// `ethtool -K eth0 gro`.
pub const ETHTOOL_SGRO: u32 = 0x2c;
/// A route's locked metrics, a bit each.
pub const RTAX_LOCK: u16 = 1;
/// A route's MTU.
pub const RTAX_MTU: u16 = 2;
/// The MSS announced to hosts behind a route.
pub const RTAX_ADVMSS: u16 = 8;
/// A route's initial congestion window, in segments.
pub const RTAX_INITCWND: u16 = 11;
/// A route's least retransmission timeout, in milliseconds.
pub const RTAX_RTO_MIN: u16 = 13;
/// A route's initial receive window, in segments.
pub const RTAX_INITRWND: u16 = 14;
const RT_TABLE_MAIN: u8 = 254;
/// How far a route reaches (the third-last octet of `struct rtmsg`):
/// anywhere, the link only, this host only.
const REACH_ANYWHERE: u8 = 0;
const REACH_LINK: u8 = 253;
const RTN_UNICAST: u8 = 1;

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

    /// Adds `address/prefix` (4 or 16 octets) to the link `name`. The kernel
    /// looks for a duplicate of an IPv6 address first if it `is_tested`.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn add_address(
        &self,
        name: &str,
        address: &[u8],
        prefix: u8,
        is_tested: bool,
    ) -> io::Result<()> {
        let family = if address.len() == 4 {
            AF_INET
        } else {
            AF_INET6
        };
        let flags = if is_tested { 0 } else { IFA_F_NODAD };
        let mut body = vec![family, prefix, flags, 0];
        body.extend_from_slice(&index(name)?.to_ne_bytes());
        attribute(&mut body, IFA_ADDRESS, address);
        if family == AF_INET {
            attribute(&mut body, IFA_LOCAL, address);
        }
        self.request(RTM_NEWADDR, NLM_F_CREATE | NLM_F_EXCL, &body)
    }

    /// Adds the route to `dst/prefix` through the router `via` on `dev`.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn add_route(&self, dev: &str, dst: &[u8], prefix: u8, via: &[u8]) -> io::Result<()> {
        let family = if dst.len() == 4 { AF_INET } else { AF_INET6 };
        let mut body = vec![
            family,
            prefix,
            0,
            0,
            RT_TABLE_MAIN,
            RTPROT_BOOT,
            REACH_ANYWHERE,
            RTN_UNICAST,
        ];
        body.extend_from_slice(&0u32.to_ne_bytes());
        attribute(&mut body, RTA_DST, dst);
        attribute(&mut body, RTA_OIF, &index(dev)?.to_ne_bytes());
        attribute(&mut body, RTA_GATEWAY, via);
        self.request(RTM_NEWROUTE, NLM_F_CREATE | NLM_F_EXCL, &body)
    }

    /// Gives the route to the link's own net `dst/prefix` these metrics and
    /// no others. `source` is its preferred source (IPv4).
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn metrics(
        &self,
        dev: &str,
        dst: &[u8],
        prefix: u8,
        source: &[u8],
        metrics: &[(u16, u32)],
    ) -> io::Result<()> {
        let v4 = dst.len() == 4;
        let (family, reach) = if v4 {
            (AF_INET, REACH_LINK)
        } else {
            (AF_INET6, REACH_ANYWHERE)
        };
        let mut body = vec![
            family,
            prefix,
            0,
            0,
            RT_TABLE_MAIN,
            RTPROT_KERNEL,
            reach,
            RTN_UNICAST,
        ];
        body.extend_from_slice(&0u32.to_ne_bytes());
        attribute(&mut body, RTA_DST, dst);
        attribute(&mut body, RTA_OIF, &index(dev)?.to_ne_bytes());
        if v4 {
            attribute(&mut body, RTA_PREFSRC, source);
        } else {
            // The metric the kernel gives the route of an IPv6 address.
            attribute(&mut body, RTA_PRIORITY, &256u32.to_ne_bytes());
        }
        let mut nested = Vec::new();
        for (kind, value) in metrics {
            attribute(&mut nested, *kind, &value.to_ne_bytes());
        }
        if !nested.is_empty() {
            attribute(&mut body, RTA_METRICS, &nested);
        }
        self.request(RTM_NEWROUTE, NLM_F_CREATE | NLM_F_REPLACE, &body)
    }

    /// Puts the queueing discipline `kind` with its options on the link's
    /// root, or takes the one there off.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn qdisc(&self, dev: &str, kind: Option<(&str, &[u8])>) -> io::Result<()> {
        let mut body = vec![0u8; 4];
        body.extend_from_slice(&index(dev)?.to_ne_bytes());
        body.extend_from_slice(&0u32.to_ne_bytes());
        body.extend_from_slice(&TC_H_ROOT.to_ne_bytes());
        body.extend_from_slice(&0u32.to_ne_bytes());
        let delete = self.request(RTM_DELQDISC, 0, &body);
        let Some((kind, options)) = kind else {
            // The link's first discipline cannot be taken off: none was put.
            return match delete.as_ref().map_err(io::Error::raw_os_error) {
                Err(Some(libc::ENOENT | libc::EINVAL)) => Ok(()),
                _ => delete,
            };
        };
        let mut name = kind.as_bytes().to_vec();
        name.push(0);
        attribute(&mut body, TCA_KIND, &name);
        if !options.is_empty() {
            attribute(&mut body, TCA_OPTIONS, options);
        }
        self.request(RTM_NEWQDISC, NLM_F_CREATE | NLM_F_REPLACE, &body)
    }

    /// fq on the link's root, with CE on what waited over `threshold`
    /// microseconds.
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn marking_queue(&self, dev: &str, threshold: u32) -> io::Result<()> {
        let mut options = Vec::new();
        attribute(&mut options, TCA_FQ_CE_THRESHOLD, &threshold.to_ne_bytes());
        self.qdisc(dev, Some(("fq", &options)))
    }

    /// netem on the link's root: every frame held back `delay_ms`, and the
    /// link `rate` octets a second (0: as fast as it is).
    ///
    /// # Errors
    ///
    /// The kernel's.
    pub fn netem(&self, dev: &str, delay_ms: u32, rate: u32) -> io::Result<()> {
        // struct tc_netem_qopt: latency, limit (packets), loss, gap,
        // duplicate, jitter.
        let mut options = Vec::new();
        for word in [0u32, 10_000, 0, 0, 0, 0] {
            options.extend_from_slice(&word.to_ne_bytes());
        }
        let nanoseconds = i64::from(delay_ms) * 1_000_000;
        attribute(
            &mut options,
            TCA_NETEM_LATENCY64,
            &nanoseconds.to_ne_bytes(),
        );
        if rate > 0 {
            // struct tc_netem_rate: rate, packet overhead, cell size and
            // overhead.
            let mut body = rate.to_ne_bytes().to_vec();
            body.extend_from_slice(&[0; 12]);
            attribute(&mut options, TCA_NETEM_RATE, &body);
        }
        self.qdisc(dev, Some(("netem", &options)))
    }
}

/// Sets an offload of the card (`ethtool -K`): `command` is the ethtool
/// request that sets it.
///
/// # Errors
///
/// The kernel's.
#[allow(
    unsafe_code,
    reason = "the ethtool ioctl: the request and its value live for the call"
)]
pub fn offload(dev: &str, command: u32, on: u32) -> io::Result<()> {
    let fd = socket(
        AddressFamily::Inet,
        SockType::Datagram,
        SockFlag::empty(),
        None,
    )?;
    let mut value = [command, on];
    // SAFETY: an all-zero ifreq is a valid value.
    let mut request: libc::ifreq = unsafe { std::mem::zeroed() };
    for (to, from) in request.ifr_name.iter_mut().zip(dev.bytes().take(15)) {
        *to = from as libc::c_char;
    }
    request.ifr_ifru.ifru_data = value.as_mut_ptr().cast();
    // SAFETY: the request names a buffer of the two words ethtool reads.
    let r = unsafe { libc::ioctl(fd.as_raw_fd(), SIOCETHTOOL, &raw mut request) };
    if r < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

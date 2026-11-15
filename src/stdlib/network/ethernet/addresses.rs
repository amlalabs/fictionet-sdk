//! How a [`Link`](super::Link) hands a VM addresses it was given: a DHCP
//! server for IPv4, and router advertisements plus a DHCPv6 server for
//! IPv6.
//!
//! These are small servers for one client on one link. Each has one fixed
//! lease, so there is no lease table: a VM that asks again, after a reboot
//! or with a new client ID, gets the same answer.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::time::Duration;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::protocols::dhcp::{self, opt};
use fictionet::stdlib::protocols::dhcpv6::{
    self, DhcpOption, Duid, IaAddr, IaNa, Message, StatusCode, msg, status,
};
use fictionet::stdlib::protocols::ndp::{
    self, ALL_NODES, NdOption, PrefixInformation, RouterAdvertisement,
};

use super::frame::{self, Mac};

/// An address with its prefix length, such as `10.0.0.2/24`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cidr<A> {
    /// The address.
    pub addr: A,
    /// The prefix length.
    pub prefix: u8,
}

/// How a [`Link`](super::Link) gives a VM one address family (IPv4 or
/// IPv6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Family<A> {
    /// The link answers the VM's DHCP (and, for IPv6, router
    /// solicitations) itself with this lease, and passes only packets from
    /// its address.
    Serve(Lease<A>),
    /// The VM's DHCP goes to the world like any other packet, and the
    /// world decides which source addresses it takes.
    FromWorld,
    /// The link gives no address and drops the VM's DHCP. A static address
    /// set inside the VM still works.
    Off,
}

/// What a link hands out by DHCP for one family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lease<A> {
    /// The VM's address and its subnet.
    pub addr: Cidr<A>,
    /// The default gateway, if there is one.
    pub gateway: Option<A>,
    /// The DNS server, if there is one.
    pub dns: Option<A>,
}

/// How long a lease lasts, in seconds, for both families. The VM renews
/// it halfway through, and the link answers the renewal with the same lease.
const LEASE_SECS: u32 = 86_400;

/// How often a link that hands out IPv6 addresses sends a router
/// advertisement without being asked. It is well inside the advertised
/// router lifetime of 30 minutes.
pub const RA_EVERY: Duration = Duration::from_secs(600);

// DHCP for IPv4

/// The address the link answers DHCP from, which the VM sends its renewals
/// to. It is the gateway when there is one. Otherwise it is the DNS
/// server, or else the subnet's first address that is not the VM's.
/// The link answers ARP for any address, so this address only has to be
/// stable.
pub(super) fn server_id(lease: &Lease<Ipv4Addr>) -> Option<Ipv4Addr> {
    if let Some(gw) = lease.gateway.or(lease.dns) {
        return Some(gw);
    }
    let prefix = Prefix {
        addr: lease.addr.addr.into(),
        len: lease.addr.prefix,
    };
    let first = prefix.nth(1)?;
    let pick = if first == IpAddr::V4(lease.addr.addr) {
        2
    } else {
        1
    };
    let IpAddr::V4(server) = prefix.nth(pick)? else {
        unreachable!("an IPv4 lease has an IPv4 DHCP server")
    };
    Some(server)
}

/// The answer to one DHCP message from the VM, as an IPv4 packet, and
/// whether it goes to the broadcast MAC. `None` when no answer is due: a
/// release, a decline, a request meant for another server, or a message
/// that is not a request.
pub(super) fn dhcp4(lease: &Lease<Ipv4Addr>, mtu: u16, request: &[u8]) -> Option<(Vec<u8>, bool)> {
    let m = dhcp::Message::parse(request).ok()?;
    if m.op != dhcp::BOOTREQUEST || m.htype != 1 || m.hlen != 6 {
        return None;
    }
    let server = server_id(lease)?;
    let addr = lease.addr.addr;
    let reply = match m.message_type()? {
        dhcp::DISCOVER => dhcp::Reply::Offer(addr),
        dhcp::REQUEST => {
            if m.option_addr(opt::SERVER_ID).is_some_and(|s| s != server) {
                // The VM chose another server's offer.
                return None;
            }
            let wanted = m.option_addr(opt::REQUESTED_IP).unwrap_or(m.ciaddr);
            if wanted == addr {
                dhcp::Reply::Ack(addr)
            } else {
                dhcp::Reply::Nak
            }
        }
        dhcp::INFORM => dhcp::Reply::Inform,
        _ => return None,
    };
    let (r, to) = dhcp::ReplyConfig {
        server,
        lease_secs: LEASE_SECS,
        subnet_mask: mask4(lease.addr.prefix),
        router: lease.gateway,
        dns: lease.dns,
        mtu: Some(mtu),
    }
    .build(&m, reply);
    Some((
        frame::udp4(
            server,
            dhcp::SERVER_PORT,
            to,
            dhcp::CLIENT_PORT,
            &r.to_bytes().ok()?,
        ),
        reply == dhcp::Reply::Nak || m.ciaddr.is_unspecified(),
    ))
}

/// The netmask of an IPv4 prefix length, 0 to 32.
fn mask4(prefix: u8) -> Ipv4Addr {
    let IpAddr::V4(mask) = (Prefix {
        addr: Ipv4Addr::UNSPECIFIED.into(),
        len: prefix,
    })
    .mask() else {
        unreachable!("an IPv4 prefix has an IPv4 mask")
    };
    mask
}

// Router advertisements

/// A router advertisement for the VM's link, as an IPv6 packet from
/// the link-local address of `gateway`, the link's MAC, to all nodes. It
/// says:
///
/// - addresses come from DHCPv6 (the "managed" and "other" flags), so the
///   VM takes the one address the link hands out, not one of its own making;
/// - the lease's subnet is on the link, so the VM reaches the rest of
///   that subnet directly;
/// - the link is the default router, if the lease has a gateway;
/// - the MTU, and the lease's DNS server, if there is one.
pub(super) fn router_advert(lease: &Lease<Ipv6Addr>, mtu: u16, gateway: Mac) -> Vec<u8> {
    let IpAddr::V6(net) = (Prefix {
        addr: lease.addr.addr.into(),
        len: lease.addr.prefix,
    })
    .network() else {
        unreachable!("an IPv6 lease has an IPv6 network address")
    };
    let mut options = vec![
        NdOption::SourceLinkLayer(gateway),
        NdOption::Mtu(u32::from(mtu)),
        // On-link, but not for making addresses.
        NdOption::PrefixInformation(PrefixInformation {
            prefix_len: lease.addr.prefix,
            on_link: true,
            autonomous: false,
            valid_lifetime: u32::MAX,
            preferred_lifetime: u32::MAX,
            prefix: net,
        }),
    ];
    if let Some(dns) = lease.dns {
        // Recursive DNS server (RFC 8106, section 5.1): two reserved bytes,
        // the lifetime, then the address.
        let mut data = vec![0, 0];
        data.extend_from_slice(&u32::MAX.to_be_bytes());
        data.extend_from_slice(&dns.octets());
        options.push(NdOption::Unknown { kind: 25, data });
    }
    ndp::Message::RouterAdvertisement(RouterAdvertisement {
        cur_hop_limit: 64,
        managed: true,
        other: true,
        router_lifetime: if lease.gateway.is_some() { 1800 } else { 0 },
        reachable_time: 0,
        retrans_timer: 0,
        options,
    })
    .packet(frame::link_local(gateway), ALL_NODES)
    .expect("a router advertisement from a link-local address to all nodes is valid")
}

// DHCPv6

/// The link's DHCPv6 server ID: a DUID made from its MAC, `gateway`
/// (DUID-LL).
pub(super) fn server_duid(gateway: Mac) -> Duid {
    Duid::ll(dhcpv6::hardware::ETHERNET, &gateway)
}

/// The answer to one DHCPv6 message from the VM, as the UDP payload, from
/// the server whose DUID is made from `gateway`.
/// `None` when no answer is due: a malformed message, one for another server,
/// one missing a required client ID, or a type a server does not answer. Returns
/// `None` if the answer exceeds `budget` bytes or an option or UDP length limit.
/// Unicast is never enabled: forbidden message types are dropped, and the
/// others get UseMulticast.
pub(super) fn dhcp6(
    lease: &Lease<Ipv6Addr>,
    gateway: Mac,
    budget: usize,
    request: &[u8],
    multicast: bool,
) -> Option<Vec<u8>> {
    let request = Message::parse(request).ok()?;
    let kind = request.msg_type;
    if request.client_id().is_none() && kind != msg::INFORMATION_REQUEST {
        return None;
    }
    let server = server_duid(gateway);
    let server_ok = match kind {
        msg::SOLICIT | msg::CONFIRM | msg::REBIND => request.server_id().is_none(),
        msg::REQUEST | msg::RENEW | msg::RELEASE | msg::DECLINE => {
            request.server_id() == Some(&server)
        }
        msg::INFORMATION_REQUEST => request.server_id().is_none_or(|s| *s == server),
        _ => false,
    };
    if !server_ok {
        return None;
    }
    if kind == msg::INFORMATION_REQUEST
        && request.options.iter().any(|o| {
            matches!(
                o,
                DhcpOption::IaNa(_) | DhcpOption::IaTa(_) | DhcpOption::IaPd(_)
            )
        })
    {
        return None;
    }
    if !multicast
        && matches!(
            kind,
            msg::SOLICIT | msg::CONFIRM | msg::REBIND | msg::INFORMATION_REQUEST
        )
    {
        return None;
    }
    let rapid = kind == msg::SOLICIT && request.options.contains(&DhcpOption::RapidCommit);
    let reply = if kind == msg::SOLICIT && !rapid {
        msg::ADVERTISE
    } else {
        msg::REPLY
    };
    let mut out = Message::new(reply, request.transaction);
    if let Some(client) = request.client_id() {
        out.options.push(DhcpOption::ClientId(client.clone()));
    }
    out.options.push(DhcpOption::ServerId(server));
    if !multicast {
        out.options.push(status_option(status::USE_MULTICAST));
    } else if kind == msg::CONFIRM {
        out.options.push(status_option(confirm(lease, &request)?));
    } else if matches!(kind, msg::RELEASE | msg::DECLINE) {
        out.options.push(status_option(status::SUCCESS));
    } else {
        if rapid {
            out.options.push(DhcpOption::RapidCommit);
        }
        // Any other address the VM still holds, from a lease it kept across a
        // restore or a change of flags, comes back with lifetimes of 0 in a
        // Request, Renew or Rebind, so the VM drops it (RFC 8415, section
        // 18.3.4). The link passes packets only from the address it hands out.
        let retire = matches!(kind, msg::REQUEST | msg::RENEW | msg::REBIND);
        let subnet = Prefix {
            addr: lease.addr.addr.into(),
            len: lease.addr.prefix,
        };
        let address = |address, secs| {
            DhcpOption::IaAddr(IaAddr {
                address,
                preferred: secs,
                valid: secs,
                options: Vec::new(),
            })
        };
        for (i, ia) in request.ia_na().enumerate() {
            // The first IA_NA the VM asked for gets the address.
            let first = i == 0;
            let mut na = IaNa {
                iaid: ia.iaid,
                ..IaNa::default()
            };
            if kind == msg::REQUEST && ia.addresses().any(|a| !subnet.contains(a.address.into())) {
                na.options.push(status_option(status::NOT_ON_LINK));
                out.options.push(DhcpOption::IaNa(na));
                continue;
            }
            if first {
                na.t1 = LEASE_SECS / 2;
                na.t2 = LEASE_SECS / 5 * 4;
                na.options.push(address(lease.addr.addr, LEASE_SECS));
            }
            if retire {
                for stale in ia.addresses().filter(|a| a.address != lease.addr.addr) {
                    na.options.push(address(stale.address, 0));
                }
            }
            if !first {
                na.options.push(status_option(status::NO_ADDRS_AVAIL));
            }
            out.options.push(DhcpOption::IaNa(na));
        }
        for option in &request.options {
            match option {
                DhcpOption::IaTa(ia) => out.options.push(DhcpOption::IaTa(dhcpv6::IaTa {
                    iaid: ia.iaid,
                    options: vec![status_option(status::NO_ADDRS_AVAIL)],
                })),
                DhcpOption::IaPd(ia) => out.options.push(DhcpOption::IaPd(dhcpv6::IaPd {
                    iaid: ia.iaid,
                    options: vec![status_option(status::NO_PREFIX_AVAIL)],
                    ..Default::default()
                })),
                _ => {}
            }
        }
        if let Some(dns) = lease.dns {
            out.options.push(DhcpOption::DnsServers(vec![dns]));
        }
    }
    // The codec enforces option and UDP lengths. The link's budget also
    // leaves room for the IPv6 and UDP headers within the MTU.
    let bytes = out.to_bytes().ok()?;
    (bytes.len() <= budget).then_some(bytes)
}

fn status_option(code: u16) -> DhcpOption {
    DhcpOption::StatusCode(StatusCode {
        code,
        message: String::new(),
    })
}

/// The answer to a Confirm: is the VM's address still right for this link?
/// Success if every address in its IA_NAs is the lease's,
/// NotOnLink if one is not, and no answer if it names no address (RFC
/// 8415, section 18.3.3). The link passes packets only from that one
/// address, so an address it did not hand out is not usable on this link,
/// even inside the prefix. NotOnLink sends the VM back to Solicit, which
/// gets it the right one.
fn confirm(lease: &Lease<Ipv6Addr>, request: &Message) -> Option<u16> {
    let mut addrs = request.ia_na().flat_map(IaNa::addresses).peekable();
    addrs.peek()?;
    Some(if addrs.all(|a| a.address == lease.addr.addr) {
        status::SUCCESS
    } else {
        status::NOT_ON_LINK
    })
}


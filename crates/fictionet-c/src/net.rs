//! A network's life: its memory, making and destroying it, polling, and
//! the interface's addresses, routes and groups.

use fictionet_core::{
    CookieKey, DadSource, Ipv4IdKey, IsnKey, NdSource, PortSource, UdpPortSource,
};
use fictionet_net::Config as RustConfig;
use fictionet_net::Net as RustNet;
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, Ipv4Address};
use fictionet_net::{IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, LinkSources, PollResult, Route};

use crate::args::{Put, optional, put_optional, slice, value};
use crate::device::Device;
use crate::error::{Code, code};
use crate::memory::{Plan, cut};
use crate::state::{MAGIC, Net, Out, State, enter, run};
use crate::types::{Cidr, Config, Device as CDevice, FAMILY_IPV4, FAMILY_IPV6, Ip, Limits};

/// The Rust settings of `c` on a device of `medium`.
const fn settings(c: &Config, ethernet: bool) -> RustConfig {
    let hardware = if ethernet {
        HardwareAddress::Ethernet(EthernetAddress(c.mac))
    } else {
        HardwareAddress::Ip
    };
    let mut config = RustConfig::new(
        hardware,
        IsnKey::new(c.isn_key),
        PortSource::new(c.tcp_ports),
        LinkSources {
            nd: NdSource::new(c.nd),
            dad: DadSource::new(c.dad),
        },
        Ipv4IdKey::new(c.ipv4_ids),
    );
    if c.has_udp_ports != 0 {
        config = config.udp_ports(UdpPortSource::new(c.udp_ports));
    }
    if c.has_cookie_key != 0 {
        config = config.cookie_key(CookieKey::new(c.cookie_key));
    }
    config
}

/// Writes in `*size` how many octets of memory `fnet_new` needs for
/// `*limits`. Any alignment will do.
///
/// # Safety
///
/// Each pointer is null or valid for its type (the crate's rules).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_layout(limits: *const Limits, size: *mut usize) -> i32 {
    // SAFETY: the caller's contract.
    let (limits, size) = unsafe { (value(limits), Put::new(size)) };
    code((|| {
        let size = size?;
        size.put(Plan::new(&limits?)?.size()?);
        Ok(())
    })())
}

/// Makes a network on the `size` octets at `memory`, with the settings
/// `*config` and the sockets `*limits` allows, on `*device`, at `now_us`.
/// Writes the network in `*net`. Nothing is allocated, now or later.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `memory` is valid for
/// writes of `size` octets, and the program neither moves nor touches them
/// until `fnet_destroy`. Every callback of `*device` keeps its contract.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_new(
    memory: *mut u8,
    size: usize,
    config: *const Config,
    limits: *const Limits,
    device: *const CDevice,
    now_us: i64,
    net: *mut *mut Net,
) -> i32 {
    // SAFETY: the caller's contract.
    let (config, limits, device, out) =
        unsafe { (value(config), value(limits), value(device), Put::new(net)) };
    code((|| {
        let (config, limits, device, out) = (config?, limits?, device?, out?);
        if memory.is_null() {
            return Err(Code::Null);
        }
        // SAFETY: the caller's contract for `device`.
        let mut device = unsafe { Device::new(&device) }?;
        let ethernet = device.ethernet();
        let config = settings(&config, ethernet);
        let plan = Plan::new(&limits)?;
        // SAFETY: the caller's contract for `memory`.
        let parts = unsafe { cut(memory, size, &plan) }?;
        let rust = RustNet::builder(config)
            .limits(plan.limits)
            .acquiring()
            .build_in(parts.arenas, &mut device, Instant::from_micros(now_us))?;
        let made = Net {
            magic: MAGIC,
            polling: false,
            state: State {
                net: rust,
                next: 1,
                tcp: parts.tcp,
                udp: parts.udp,
                out: Out::Nothing,
            },
        };
        // SAFETY: `parts.net` is the plan's first part: aligned for `Net`,
        // inside the caller's memory, and holding nothing yet.
        unsafe { parts.net.write(made) };
        out.put(parts.net);
        Ok(())
    })())
}

/// Destroys the network `*net` and clears `*net`; its memory is the
/// program's again. Every socket goes with it and nothing is sent: close
/// the connections and poll until they have closed first.
///
/// # Safety
///
/// `net` is null or valid for reads and writes of a pointer, which is null
/// or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_destroy(net: *mut *mut Net) -> i32 {
    // SAFETY: the caller's contract.
    let place = unsafe { value(net) };
    code((|| {
        let n = place?;
        // SAFETY: `n` is what `fnet_new` gave, by the contract.
        unsafe { enter(n) }?.nothing_out()?;
        // SAFETY: `n` is a live network no call is using: drop it in place
        // and clear its magic, so a later call on it is refused.
        unsafe {
            core::ptr::drop_in_place(&raw mut (*n).state);
            (&raw mut (*n).magic).write(0);
            net.write(core::ptr::null_mut());
        }
        Ok(())
    })())
}

/// Brings the network to `now_us`: takes every frame `*device` received
/// and sends every frame owed.
///
/// Writes in `*changed` (when not null) 1 if a socket may have changed.
/// The device's callbacks run only inside this call; one that calls back
/// into the network gets `FNET_ERR_BUSY`.
///
/// # Safety
///
/// As `fnet_new`, for `net` and `device`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_poll(
    net: *mut Net,
    device: *const CDevice,
    now_us: i64,
    changed: *mut u8,
) -> i32 {
    // SAFETY: the caller's contract.
    let (device, changed) = unsafe { (value(device), Put::optional(changed)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        // SAFETY: the caller's contract for `device`.
        let mut device = unsafe { Device::new(&device?) }?;
        // SAFETY: `net` is live (`run` checked it). Only `polling` is
        // written here, apart from `state`, which `s` borrows.
        unsafe { (&raw mut (*net).polling).write(true) };
        let result = s.net.poll(Instant::from_micros(now_us), &mut device);
        // SAFETY: as above.
        unsafe { (&raw mut (*net).polling).write(false) };
        put_optional(
            changed.as_ref(),
            u8::from(result == PollResult::SocketStateChanged),
        );
        Ok(())
    })
}

/// Writes in `*delay_us` how long until the network next needs a poll,
/// -1 for no deadline.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_poll_delay(net: *mut Net, now_us: i64, delay_us: *mut i64) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(delay_us) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        let out = out?;
        s.nothing_out()?;
        let delay = s.net.poll_delay(Instant::from_micros(now_us));
        out.put(delay.map_or(-1, |d| i64::try_from(d.total_micros()).unwrap_or(i64::MAX)));
        Ok(())
    })
}

/// Replaces the interface's addresses with the `count` at `cidrs`.
///
/// # Safety
///
/// `cidrs` is null (with `count` zero) or valid for reads of `count`
/// addresses; `net` is what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_set_addresses(
    net: *mut Net,
    cidrs: *const Cidr,
    count: usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let cidrs = unsafe { slice(cidrs, count) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let cidrs = cidrs?;
        let none = Route::new_ipv4_gateway(Ipv4Address::UNSPECIFIED).cidr;
        let mut list = [none; IFACE_MAX_ADDR_COUNT];
        let mut held = 0;
        for c in cidrs {
            let cidr = c.rust()?;
            *list.get_mut(held).ok_or(Code::Full)? = cidr;
            held += 1;
        }
        s.net.set_ip_addrs(&list[..held]).map_err(|_| Code::Address)
    })
}

/// Puts `route` in place of the default route `is_default` finds; `None`
/// removes it.
fn default_route(
    s: &mut State,
    is_default: fn(&Route) -> bool,
    route: Option<Route>,
) -> Result<(), Code> {
    let mut list = [Route::new_ipv4_gateway(Ipv4Address::UNSPECIFIED); IFACE_MAX_ROUTE_COUNT];
    let mut held = 0;
    let routes = s.net.routes();
    let kept = routes.iter().filter(|r| !is_default(r)).copied();
    for r in kept.chain(route) {
        *list.get_mut(held).ok_or(Code::RouteTableFull)? = r;
        held += 1;
    }
    s.net
        .set_routes(&list[..held])
        .map_err(|_| Code::RouteTableFull)
}

/// Sets the default route of the router's family through `*router`
/// (lwIP's `netif_set_gw`).
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_set_default_route(net: *mut Net, router: *const Ip) -> i32 {
    // SAFETY: the caller's contract.
    let router = unsafe { value(router) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        match router?.required()? {
            IpAddress::Ipv4(a) => {
                default_route(s, Route::is_ipv4_gateway, Some(Route::new_ipv4_gateway(a)))
            }
            IpAddress::Ipv6(a) => {
                default_route(s, Route::is_ipv6_gateway, Some(Route::new_ipv6_gateway(a)))
            }
        }
    })
}

/// Removes the default route of `family` (`FNET_IPV4` or `FNET_IPV6`), if
/// there is one.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_remove_default_route(net: *mut Net, family: u8) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        match family {
            FAMILY_IPV4 => default_route(s, Route::is_ipv4_gateway, None),
            FAMILY_IPV6 => default_route(s, Route::is_ipv6_gateway, None),
            _ => Err(Code::Argument),
        }
    })
}

/// Joins the multicast group `*group` and queues the membership report.
/// Writes in `*joined` (when not null) 1 if the interface joined it now.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_join_multicast(
    net: *mut Net,
    group: *const Ip,
    joined: *mut u8,
) -> i32 {
    // SAFETY: the caller's contract.
    let (group, joined) = unsafe { (optional(group).ok_or(Code::Null), Put::optional(joined)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let done = s.net.join_multicast_group(group?.required()?);
        put_optional(joined.as_ref(), done.into());
        Ok(())
    })
}

/// Leaves the multicast group `*group`. Writes in `*left` (when not null)
/// 1 if the interface had joined it.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_leave_multicast(
    net: *mut Net,
    group: *const Ip,
    left: *mut u8,
) -> i32 {
    // SAFETY: the caller's contract.
    let (group, left) = unsafe { (optional(group).ok_or(Code::Null), Put::optional(left)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let done = s.net.leave_multicast_group(group?.required()?);
        put_optional(left.as_ref(), done.into());
        Ok(())
    })
}

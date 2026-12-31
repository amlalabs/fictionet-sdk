//! A network's life: its memory, making and destroying it, polling, and
//! the interface's addresses, routes and groups.

use core::alloc::{Allocator, Layout};
use core::ptr::NonNull;

use fictionet_core::Address;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::time::Instant;
use fictionet_net::{
    AcquiringOwnedNet, Builder, IFACE_MAX_ADDR_COUNT, IFACE_MAX_ROUTE_COUNT, Limits as RustLimits,
    Net as RustNet, PollResult, Route, Secrets,
};

use crate::allocator::CAllocator;
use crate::args::{Put, optional, put_optional, slice, value};
use crate::device::Device;
use crate::error::{Code, code};
use crate::memory::{Own, Wanted, split};
use crate::network::Network;
use crate::state::{Net, Placed, Records, State, enter, run, tcp_records};
use crate::types::{
    Allocator as Functions, Capacity, Cidr, Config, Device as CDevice, FAMILY_IPV4, FAMILY_IPV6,
    Ip, Limits,
};

/// The secrets of `c`.
const fn secrets(c: &Config) -> Secrets {
    Secrets {
        tcp_sequence_numbers: c.tcp_sequence_numbers,
        tcp_ports: c.tcp_ports,
        udp_ports: c.udp_ports,
        ipv4_identifications: c.ipv4_identifications,
        neighbor_times: c.neighbor_times,
        duplicate_address_nonces: c.duplicate_address_nonces,
    }
}

/// The hardware address of a network on `device`.
fn hardware(config: &Config, device: &Device) -> HardwareAddress {
    if device.ethernet() {
        HardwareAddress::Ethernet(EthernetAddress(config.mac))
    } else {
        HardwareAddress::Ip
    }
}

/// `builder` with the settings that either memory has.
fn set<M>(mut builder: Builder<false, M>, config: &Config) -> Builder<true, M> {
    if config.has_cookie_key != 0 {
        builder = builder.syn_cookies(config.cookie_key);
    }
    builder.acquiring()
}

/// Writes in `*size` how many octets of memory `fnet_new` needs for
/// `*limits`. Any alignment will do.
///
/// # Safety
///
/// Each pointer, those in `*limits` too, is null or valid for its type and
/// length (the crate's rules).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_layout(limits: *const Limits, size: *mut usize) -> i32 {
    // SAFETY: the caller's contract.
    let (limits, size) = unsafe { (Wanted::read(limits), Put::new(size)) };
    code((|| {
        let size = size?;
        size.put(limits?.size()?);
        Ok(())
    })())
}

/// Makes a network on the `size` octets at `memory`, with the settings
/// `*config` and the sockets of `*limits`, on `*device`, at `now_us`.
/// Writes the network in `*net`. Nothing is allocated, now or later.
///
/// # Safety
///
/// `limits` is as for `fnet_layout`. Each other pointer is null or valid for
/// its type; `memory` is valid for writes of `size` octets, and the program
/// neither moves nor touches them until `fnet_destroy`. Every callback of
/// `*device` keeps its contract.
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
    let (config, limits, device, out) = unsafe {
        (
            value(config),
            Wanted::read(limits),
            value(device),
            Put::new(net),
        )
    };
    code((|| {
        let (config, limits, device, out) = (config?, limits?, device?, out?);
        if memory.is_null() {
            return Err(Code::Null);
        }
        // SAFETY: the caller's contract for `device`.
        let mut device = unsafe { Device::new(&device) }?;
        // SAFETY: the caller's contract for `memory`.
        let (own, sockets) = unsafe { split(memory, size, &limits) };
        let own = Own::cut(own, &limits);
        // With no memory for the groups there is none for the sockets either:
        // the network without any tells what else is wrong first.
        let rust = own
            .as_ref()
            .map_or(RustLimits::new(), |own| own.limits(&limits));
        let builder = RustNet::builder_in(hardware(&config, &device), secrets(&config), rust);
        match set(builder, &config).build_in(sockets, &mut device, Instant::from_micros(now_us)) {
            Ok(rust) => {
                let Own {
                    place, tcp, udp, ..
                } = own?;
                // SAFETY: `place` is aligned, inside the caller's memory, and
                // nothing else is cut from its octets.
                out.put(unsafe { Placed::put(place, rust, tcp, udp, None) });
                Ok(())
            }
            Err(e) => Err(match Code::from(e) {
                Code::Memory => limits.size().err().unwrap_or(Code::Memory),
                code => code,
            }),
        }
    })())
}

/// Makes a network on memory from `*allocator`, with the settings `*config`
/// and places for the sockets of `*capacity` (null: none yet), on `*device`,
/// at `now_us`. Writes the network in `*net`.
///
/// More places are made when they are needed, and a socket takes its buffers
/// when it opens. A poll asks only for a TCP connection with many small packets
/// on their way, and goes on without when it is refused. `FNET_ERR_ALLOCATION` when the allocator refuses a block of
/// this call: the others have gone back to it then.
///
/// # Safety
///
/// Each pointer is null or valid for its type. The functions of `*allocator`
/// keep the contract of [`CAllocator::new`] until `fnet_destroy`, and none
/// of them calls back into the network. Every callback of `*device` keeps
/// its contract.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_create(
    allocator: *const Functions,
    config: *const Config,
    capacity: *const Capacity,
    device: *const CDevice,
    now_us: i64,
    net: *mut *mut Net,
) -> i32 {
    // SAFETY: the caller's contract.
    let (allocator, config, capacity, device, out) = unsafe {
        (
            value(allocator),
            value(config),
            optional(capacity),
            value(device),
            Put::new(net),
        )
    };
    code((|| {
        let (functions, config, device, out) = (allocator?, config?, device?, out?);
        let capacity = capacity.unwrap_or_default();
        // SAFETY: the caller's contract for `allocator`.
        let allocator = unsafe { CAllocator::new(&functions) }?;
        // SAFETY: the caller's contract for `device`.
        let mut device = unsafe { Device::new(&device) }?;
        let mut builder = RustNet::builder(hardware(&config, &device), secrets(&config))
            .tcp_capacity(capacity.tcp_sockets)
            .udp_capacity(capacity.udp_sockets);
        if capacity.tcp_resets > 0 {
            builder = builder.tcp_resets(capacity.tcp_resets);
        }
        if capacity.neighbors > 0 {
            builder = builder.neighbors(capacity.neighbors);
        }
        if capacity.packet_bytes > 0 {
            builder = builder.packet_bytes(capacity.packet_bytes);
        }
        if capacity.icmp_messages > 0 {
            builder = builder.icmp_messages(capacity.icmp_messages);
        }
        let builder = set(builder, &config).allocator(allocator);
        match builder.build(&mut device, Instant::from_micros(now_us)) {
            Ok(rust) => {
                let records = tcp_records(capacity.tcp_sockets).ok_or(Code::Layout)?;
                let tcp = Records::from_allocator(records, allocator)?;
                let udp = Records::from_allocator(capacity.udp_sockets, allocator)?;
                let place = allocator
                    .allocate(Layout::new::<Placed<AcquiringOwnedNet<CAllocator>>>())
                    .map_err(|_| Code::Allocation)?
                    .cast()
                    .as_ptr();
                // SAFETY: the block has the size and alignment of the place,
                // and nothing else uses it.
                out.put(unsafe { Placed::put(place, rust, tcp, udp, Some(allocator)) });
                Ok(())
            }
            Err(e) => Err(e.into()),
        }
    })())
}

/// Destroys the network `*net` and clears `*net`.
///
/// The memory `fnet_new` was given is the program's again, and every block
/// `fnet_create` took has gone back to the allocator. Every socket goes with it and nothing is sent: close the
/// connections and poll until they have closed first.
///
/// # Safety
///
/// `net` is null or valid for reads and writes of a pointer, which is null
/// or a network that `fnet_new` or `fnet_create` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_destroy(net: *mut *mut Net) -> i32 {
    // SAFETY: the caller's contract.
    let place = unsafe { value(net) };
    code((|| {
        let n = place?;
        // SAFETY: `n` is a network C made, by the contract.
        unsafe { enter(n) }?.nothing_out()?;
        // SAFETY: `n` is a live network no call is using: drop it in place
        // and clear its magic, so a later call on it is refused as long as
        // the memory is there.
        let block = unsafe {
            core::ptr::drop_in_place::<dyn Network>((*n).state.net);
            core::ptr::drop_in_place(&raw mut (*n).state);
            (&raw mut (*n).magic).write(0);
            net.write(core::ptr::null_mut());
            (&raw const (*n).block).read()
        };
        if let Some(((allocator, layout), first)) = block.zip(NonNull::new(n)) {
            // SAFETY: `fnet_create` took the block from this allocator with
            // this layout, and nothing uses it any more.
            unsafe { allocator.deallocate(first.cast(), layout) };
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
        s.net.set_addresses(&list[..held])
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
    let routes = s.net.route_list();
    let kept = routes.iter().filter(|r| !is_default(r)).copied();
    for r in kept.chain(route) {
        *list.get_mut(held).ok_or(Code::RouteTableFull)? = r;
        held += 1;
    }
    s.net.set_routes(&list[..held])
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
            Address::V4(a) => default_route(
                s,
                Route::is_ipv4_gateway,
                Some(Route::new_ipv4_gateway(a.into())),
            ),
            Address::V6(a) => default_route(
                s,
                Route::is_ipv6_gateway,
                Some(Route::new_ipv6_gateway(a.into())),
            ),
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

/// Joins the multicast group `*group`, whose membership report goes at the
/// next poll. Writes in `*joined` (when not null) 1 if the interface joined
/// it now, and 0 when it did not (`fictionet.h` says when).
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
        let group = group?.required()?;
        let done = s.net.join(group);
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
        let group = group?.required()?;
        let done = s.net.leave(group);
        put_optional(left.as_ref(), done.into());
        Ok(())
    })
}

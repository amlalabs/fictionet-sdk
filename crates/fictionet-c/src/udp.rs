//! UDP: sockets, IPv4 bootstrap, and their calls, each the Rust API's
//! call of the same name.

use fictionet_net::BoundUdp;
use fictionet_net::socket::Endpoint as RustEndpoint;

use crate::args::{Buffer, Put, put_optional, slice, value};
use crate::error::Code;
use crate::state::{Net, Out, RustNet, State, UdpSlot, enter, run};
use crate::types::{BootstrapSocket, Endpoint, Handle, UdpSocket, UdpStatus};

/// Takes the socket out of the record `h` names and gives it to `change`,
/// which gives what the record holds next: the record's new handle, under
/// a new serial, so copies of `h` are refused. A refusal puts the socket
/// back, and `h` stays valid.
fn change<H: Handle, N: Handle>(
    s: &mut State,
    h: H,
    change: impl FnOnce(&mut RustNet, UdpSlot) -> Result<UdpSlot, (UdpSlot, Code)>,
) -> Result<N, Code> {
    let (index, _) = h.fields();
    let (net, record) = s.udp_record(h)?;
    let slot = core::mem::replace(&mut record.slot, UdpSlot::Free);
    match change(net, slot) {
        Ok(holds) => Ok(s.fill_udp(index as usize, holds)),
        Err((slot, e)) => {
            record.slot = slot;
            Err(e)
        }
    }
}

/// Closes the socket in `slot`, of either kind.
fn close(net: &mut RustNet, slot: UdpSlot) -> Result<UdpSlot, (UdpSlot, Code)> {
    match slot {
        UdpSlot::Socket(u) => net.close(u).map(|()| UdpSlot::Free).map_err(|e| {
            let code = e.error().into();
            (UdpSlot::Socket(e.into_socket()), code)
        }),
        UdpSlot::Bootstrap(b) => net.close(b).map(|()| UdpSlot::Free).map_err(|e| {
            let code = e.error().into();
            (UdpSlot::Bootstrap(e.into_socket()), code)
        }),
        UdpSlot::Free => Err((UdpSlot::Free, Code::InvalidHandle)),
    }
}

/// Binds a UDP socket to `*local` (no address: every address) and writes
/// it in `*socket`. lwIP's `udp_new` and `udp_bind`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_bind_udp(
    net: *mut Net,
    local: *const Endpoint,
    socket: *mut UdpSocket,
) -> i32 {
    // SAFETY: the caller's contract.
    let (local, out) = unsafe { (value(local), Put::new(socket)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (local, out) = (local?.local()?, out?);
        let at = s.free_udp()?;
        let u = s.net.bind_udp(local)?;
        out.put(s.fill_udp(at, UdpSlot::Socket(u)));
        Ok(())
    })
}

/// Queues the `len` octets at `data` as one datagram to `to`.
fn send_to(
    net: &mut RustNet,
    socket: &impl BoundUdp,
    data: &[u8],
    to: RustEndpoint,
) -> Result<(), Code> {
    Ok(net.udp_mut(socket).send_to(data, to)?)
}

/// Copies the oldest datagram into `buf` and takes it: its length and
/// sender. Refused, it leaves `buf` as it was.
fn recv_from(
    net: &mut RustNet,
    socket: &impl BoundUdp,
    buf: Buffer,
) -> Result<(usize, RustEndpoint), Code> {
    if net.udp(socket).peek()?.0.len() > buf.len() {
        return Err(Code::Truncated);
    }
    let (n, meta) = net.udp_mut(socket).recv_from(buf.open())?;
    Ok((n, meta.endpoint()))
}

/// Queues the `len` octets at `data` as one datagram to `*to`.
/// `FNET_ERR_WOULD_BLOCK` when the send queue has no room. lwIP's
/// `udp_sendto`.
///
/// # Safety
///
/// Each pointer is null or valid for its type and length; `net` is what
/// `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_send_to(
    net: *mut Net,
    socket: UdpSocket,
    data: *const u8,
    len: usize,
    to: *const Endpoint,
) -> i32 {
    // SAFETY: the caller's contract.
    let (data, to) = unsafe { (slice(data, len), value(to)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (data, to) = (data?, to?.remote()?);
        let (net, u) = s.udp_socket(socket)?;
        send_to(net, u, data, to)
    })
}

/// Copies the oldest datagram into the `cap` at `buf` and takes it:
/// lwIP's `udp_recv` callback.
///
/// Writes its length in `*len` and its sender in `*from` (when not null).
/// `FNET_ERR_WOULD_BLOCK` when none waits; `FNET_ERR_TRUNCATED` when it is
/// longer than `cap`: the datagram stays queued. On success the octets of
/// the buffer past the datagram become zero.
///
/// # Safety
///
/// Each pointer is null or valid for its type and length; `net` is what
/// `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_recv_from(
    net: *mut Net,
    socket: UdpSocket,
    buf: *mut u8,
    cap: usize,
    len: *mut usize,
    from: *mut Endpoint,
) -> i32 {
    // SAFETY: the caller's contract.
    let (buf, len_out, from) =
        unsafe { (Buffer::new(buf, cap), Put::new(len), Put::optional(from)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (buf, len_out) = (buf?, len_out?);
        let (net, u) = s.udp_socket(socket)?;
        let (n, sender) = recv_from(net, u, buf)?;
        len_out.put(n);
        put_optional(from.as_ref(), Endpoint::of(sender));
        Ok(())
    })
}

/// Writes the socket's status in `*status`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_status(
    net: *mut Net,
    socket: UdpSocket,
    status: *mut UdpStatus,
) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(status) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let out = out?;
        let (net, u) = s.udp_socket(socket)?;
        out.put(UdpStatus::of(&net.udp(u).status()?));
        Ok(())
    })
}

/// Closes the socket `*socket` and clears `*socket`. lwIP's
/// `udp_remove`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_close(net: *mut Net, socket: *mut UdpSocket) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { close_at(net, socket, |slot| matches!(slot, UdpSlot::Socket(_))) }
}

/// Closes the socket `*place` names, which `kind` holds, and clears
/// `*place`.
///
/// # Safety
///
/// As `fnet_udp_close`.
unsafe fn close_at<H: Handle + Default>(
    net: *mut Net,
    place: *mut H,
    kind: fn(&UdpSlot) -> bool,
) -> i32 {
    // SAFETY: the caller's contract.
    let (h, out) = unsafe { (value(place), Put::new(place)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (h, out) = (h?, out?);
        let (net, record) = s.udp_record(h)?;
        if !kind(&record.slot) {
            return Err(Code::InvalidHandle);
        }
        let slot = core::mem::replace(&mut record.slot, UdpSlot::Free);
        match close(net, slot) {
            Ok(_) => {
                out.put(H::default());
                Ok(())
            }
            Err((slot, e)) => {
                record.slot = slot;
                Err(e)
            }
        }
    })
}

/// The record and serial of `h`, as the buffer out names it.
fn key(h: impl Handle) -> (u32, u64) {
    let (index, serial) = h.fields();
    (index, serial)
}

/// Writes in `*room` the `len` octets of the next datagram to `*to`, to
/// write in place; `fnet_udp_commit` queues it. Until then every other
/// call on the network but `fnet_cancel` gives `FNET_ERR_BUSY`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave. The room is valid for writes of `len` octets until
/// `fnet_udp_commit` or `fnet_cancel`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_reserve(
    net: *mut Net,
    socket: UdpSocket,
    len: usize,
    to: *const Endpoint,
    room: *mut *mut u8,
) -> i32 {
    // SAFETY: the caller's contract.
    let (to, out) = unsafe { (value(to), Put::new(room)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (to, out) = (to?.remote()?, out?);
        let (net, u) = s.udp_socket(socket)?;
        let mut view = net.udp_mut(u);
        out.put(view.reserve(len, to)?.as_mut_ptr());
        let (index, serial) = key(socket);
        s.out = Out::UdpRoom(index, serial);
        Ok(())
    })
}

/// Queues the datagram `fnet_udp_reserve` placed, and gives the room
/// back. `FNET_ERR_INVALID_COUNT` with no room out.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_commit(net: *mut Net, socket: UdpSocket) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        let (index, serial) = key(socket);
        let has_room = match s.out {
            Out::UdpRoom(i, k) if (i, k) == (index, serial) => true,
            Out::Nothing => false,
            _ => return Err(Code::Busy),
        };
        let (net, u) = s.udp_socket(socket)?;
        if !has_room {
            return Err(Code::InvalidCount);
        }
        let done = net.udp_mut(u).commit();
        // The room is given up whatever the commit did.
        s.out = Out::Nothing;
        Ok(done?)
    })
}

/// Writes in `*data` and `*len` the oldest datagram, to read in place;
/// `fnet_udp_consume` takes it.
///
/// Its sender goes in `*from` (when not null). Until the consume every
/// other call on the network but `fnet_cancel` gives `FNET_ERR_BUSY`.
/// `FNET_ERR_WOULD_BLOCK` when none waits.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave. The datagram is valid for reads of `*len` octets until
/// `fnet_udp_consume` or `fnet_cancel`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_fill_buf(
    net: *mut Net,
    socket: UdpSocket,
    data: *mut *const u8,
    len: *mut usize,
    from: *mut Endpoint,
) -> i32 {
    // SAFETY: the caller's contract.
    let (data_out, len_out, from) = unsafe { (Put::new(data), Put::new(len), Put::optional(from)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (data_out, len_out) = (data_out?, len_out?);
        let (net, u) = s.udp_socket(socket)?;
        let view = net.udp_mut(u);
        let (datagram, meta) = view.peek()?;
        data_out.put(datagram.as_ptr());
        len_out.put(datagram.len());
        put_optional(from.as_ref(), Endpoint::of(meta.endpoint()));
        let (index, serial) = key(socket);
        s.out = Out::UdpData(index, serial);
        Ok(())
    })
}

/// Takes the oldest datagram: after `fnet_udp_fill_buf`, which it ends,
/// or to drop one. `FNET_ERR_WOULD_BLOCK` when none waits.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_udp_consume(net: *mut Net, socket: UdpSocket) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        let (index, serial) = key(socket);
        match s.out {
            Out::Nothing => {}
            Out::UdpData(i, k) if (i, k) == (index, serial) => {}
            _ => return Err(Code::Busy),
        }
        let (net, u) = s.udp_socket(socket)?;
        let done = net.udp_mut(u).recv_from_with(|_, _| ());
        // The datagram buffer is given up whatever the consume did.
        s.out = Out::Nothing;
        Ok(done?)
    })
}

/// Lets the UDP socket `*socket` acquire an IPv4 address: writes it in
/// `*bootstrap` and clears `*socket`.
///
/// As a bootstrap socket it can send from 0.0.0.0 to 255.255.255.255 and
/// receive replies to an address the interface does not hold yet. The
/// socket must be bound to a port alone. On a refusal `*socket` stays
/// valid.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_start_bootstrap(
    net: *mut Net,
    socket: *mut UdpSocket,
    bootstrap: *mut BootstrapSocket,
) -> i32 {
    // SAFETY: the caller's contract.
    let (h, place, out) = unsafe { (value(socket), Put::new(socket), Put::new(bootstrap)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (h, place, out) = (h?, place?, out?);
        let b: BootstrapSocket = change(s, h, |net, slot| match slot {
            UdpSlot::Socket(u) => net.start_bootstrap(u).map(UdpSlot::Bootstrap).map_err(|e| {
                let code = e.error().into();
                (UdpSlot::Socket(e.into_socket()), code)
            }),
            other => Err((other, Code::InvalidHandle)),
        })?;
        place.put(UdpSocket::default());
        out.put(b);
        Ok(())
    })
}

/// Ends IPv4 acquisition: writes the ordinary UDP socket in `*socket`,
/// its binding and queues kept, and clears `*bootstrap`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_end_bootstrap(
    net: *mut Net,
    bootstrap: *mut BootstrapSocket,
    socket: *mut UdpSocket,
) -> i32 {
    // SAFETY: the caller's contract.
    let (h, place, out) = unsafe { (value(bootstrap), Put::new(bootstrap), Put::new(socket)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (h, place, out) = (h?, place?, out?);
        let u: UdpSocket = change(s, h, |net, slot| match slot {
            UdpSlot::Bootstrap(b) => net.end_bootstrap(b).map(UdpSlot::Socket).map_err(|e| {
                let code = e.error().into();
                (UdpSlot::Bootstrap(e.into_socket()), code)
            }),
            other => Err((other, Code::InvalidHandle)),
        })?;
        place.put(BootstrapSocket::default());
        out.put(u);
        Ok(())
    })
}

/// Queues the `len` octets at `data` from 0.0.0.0 to 255.255.255.255,
/// port `port`.
///
/// # Safety
///
/// Each pointer is null or valid for its length; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_bootstrap_send_broadcast(
    net: *mut Net,
    bootstrap: BootstrapSocket,
    port: u16,
    data: *const u8,
    len: usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let data = unsafe { slice(data, len) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let data = data?;
        let (net, b) = s.bootstrap(bootstrap)?;
        Ok(net.send_broadcast(b, port, data)?)
    })
}

/// As `fnet_udp_send_to`, on a bootstrap socket.
///
/// # Safety
///
/// As `fnet_udp_send_to`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_bootstrap_send_to(
    net: *mut Net,
    bootstrap: BootstrapSocket,
    data: *const u8,
    len: usize,
    to: *const Endpoint,
) -> i32 {
    // SAFETY: the caller's contract.
    let (data, to) = unsafe { (slice(data, len), value(to)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (data, to) = (data?, to?.remote()?);
        let (net, b) = s.bootstrap(bootstrap)?;
        send_to(net, b, data, to)
    })
}

/// As `fnet_udp_recv_from`, on a bootstrap socket.
///
/// # Safety
///
/// As `fnet_udp_recv_from`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_bootstrap_recv_from(
    net: *mut Net,
    bootstrap: BootstrapSocket,
    buf: *mut u8,
    cap: usize,
    len: *mut usize,
    from: *mut Endpoint,
) -> i32 {
    // SAFETY: the caller's contract.
    let (buf, len_out, from) =
        unsafe { (Buffer::new(buf, cap), Put::new(len), Put::optional(from)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (buf, len_out) = (buf?, len_out?);
        let (net, b) = s.bootstrap(bootstrap)?;
        let (n, sender) = recv_from(net, b, buf)?;
        len_out.put(n);
        put_optional(from.as_ref(), Endpoint::of(sender));
        Ok(())
    })
}

/// Closes the bootstrap socket `*bootstrap` and clears `*bootstrap`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_bootstrap_close(
    net: *mut Net,
    bootstrap: *mut BootstrapSocket,
) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { close_at(net, bootstrap, |slot| matches!(slot, UdpSlot::Bootstrap(_))) }
}

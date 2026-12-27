//! TCP: listeners, connections and their calls, each the Rust API's call
//! of the same name.

use fictionet_net::wire::IpListenEndpoint;

use crate::args::{Buffer, Put, optional, slice, value};
use crate::error::Code;
use crate::state::{Net, Out, RustNet, State, TcpSlot, enter, run};
use crate::types::{Endpoint, Handle, TcpListener, TcpOptions, TcpStatus, TcpStream};

/// The settings at `options`, checked, or `None` for null.
fn settings(
    options: Option<TcpOptions>,
) -> Result<Option<fictionet_net::socket::tcp::TcpOptions>, Code> {
    options.map(|o| o.rust()).transpose()
}

/// Takes the socket out of the record `h` names and gives it to `give`;
/// a refusal puts it back, so the handle stays valid.
fn give_up<H: Handle>(
    s: &mut State,
    h: H,
    give: impl FnOnce(&mut RustNet, TcpSlot) -> Result<(), (TcpSlot, Code)>,
) -> Result<(), Code> {
    let (net, record) = s.tcp_record(h)?;
    let slot = core::mem::replace(&mut record.slot, TcpSlot::Free);
    match give(net, slot) {
        Ok(()) => Ok(()),
        Err((slot, e)) => {
            record.slot = slot;
            Err(e)
        }
    }
}

/// Listens on `*local` and writes the listener in `*listener`: lwIP's
/// `tcp_new`, `tcp_bind` and `tcp_listen`.
///
/// No address in `*local` is every address. `*options` (null: the
/// defaults) are the settings every connection it takes has.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_listen(
    net: *mut Net,
    local: *const Endpoint,
    options: *const TcpOptions,
    listener: *mut TcpListener,
) -> i32 {
    // SAFETY: the caller's contract.
    let (local, options, out) = unsafe { (value(local), optional(options), Put::new(listener)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (local, out) = (local?.local()?, out?);
        let options = settings(options)?;
        let at = s.free_tcp()?;
        let l = s.net.listen_with(local, |o| {
            if let Some(given) = options {
                *o = given;
            }
        })?;
        out.put(s.fill_tcp(at, TcpSlot::Listener(l)));
        Ok(())
    })
}

/// Writes in `*stream` the connection `listener` took once its handshake
/// is done: lwIP's `tcp_accept` callback, called after a poll.
///
/// `FNET_ERR_WOULD_BLOCK` while there is none. The listener keeps
/// listening, on a fresh row.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_accept(
    net: *mut Net,
    listener: TcpListener,
    stream: *mut TcpStream,
) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(stream) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let out = out?;
        let at = s.free_tcp()?;
        let (net, l) = s.listener(listener)?;
        let taken = net.accept(l)?.ok_or(Code::WouldBlock)?;
        out.put(s.fill_tcp(at, TcpSlot::Stream(taken)));
        Ok(())
    })
}

/// Writes in `*listening` 1 if the listener has a row listening now, 0
/// while it waits for a free row.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_is_listening(
    net: *mut Net,
    listener: TcpListener,
    listening: *mut u8,
) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(listening) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let out = out?;
        let (net, l) = s.listener(listener)?;
        out.put(net.listener(l).is_listening()?.into());
        Ok(())
    })
}

/// Closes the listener `*listener` and clears `*listener`. Connections it
/// took stay open.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_listener_close(net: *mut Net, listener: *mut TcpListener) -> i32 {
    // SAFETY: the caller's contract.
    let (h, place) = unsafe { (value(listener), Put::new(listener)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (h, place) = (h?, place?);
        give_up(s, h, |net, slot| match slot {
            TcpSlot::Listener(l) => net.close(l).map_err(|e| {
                let code = e.error().into();
                (TcpSlot::Listener(e.into_socket()), code)
            }),
            other => Err((other, Code::InvalidHandle)),
        })?;
        place.put(TcpListener::default());
        Ok(())
    })
}

/// Connects to `*remote` and writes the connection in `*stream`: lwIP's
/// `tcp_connect`.
///
/// It goes from `*local` (null, or port 0: an ephemeral port), with the
/// settings `*options` (null: the defaults). Only the SYN is queued: it
/// goes at the next poll, and the status's `may_send` turns 1 when the
/// handshake is done.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_connect(
    net: *mut Net,
    remote: *const Endpoint,
    local: *const Endpoint,
    options: *const TcpOptions,
    stream: *mut TcpStream,
) -> i32 {
    // SAFETY: the caller's contract.
    let (remote, local, options, out) = unsafe {
        (
            value(remote),
            optional(local),
            optional(options),
            Put::new(stream),
        )
    };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (remote, out) = (remote?.remote()?, out?);
        let local = match local {
            Some(l) => l.local()?,
            None => IpListenEndpoint::default(),
        };
        let options = settings(options)?;
        let at = s.free_tcp()?;
        let c = s.net.connect_with(remote, local, |o| {
            if let Some(given) = options {
                *o = given;
            }
        })?;
        out.put(s.fill_tcp(at, TcpSlot::Stream(c)));
        Ok(())
    })
}

/// Queues as much of the `len` octets at `data` as the send buffer has
/// room for, and writes how many in `*sent`: short, or zero when it is
/// full. The next poll sends them. lwIP's `tcp_write` and `tcp_output`.
///
/// # Safety
///
/// Each pointer is null or valid for its type and length; `net` is what
/// `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_send(
    net: *mut Net,
    stream: TcpStream,
    data: *const u8,
    len: usize,
    sent: *mut usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let (data, out) = unsafe { (slice(data, len), Put::new(sent)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (data, out) = (data?, out?);
        let (net, st) = s.stream(stream)?;
        out.put(net.tcp_mut(st).send(data)?);
        Ok(())
    })
}

/// Copies ready octets into the `cap` at `buf`, takes them, and writes
/// how many in `*received`: lwIP's `tcp_recv` callback and `tcp_recved`.
///
/// Zero with none ready, also before the handshake is done.
/// `FNET_ERR_INVALID_STATE` when this end closed the connection before the
/// handshake was done. What was received in order stays readable
/// after the connection ends. Once every octet was read, each call gives
/// the end, the same each time: `FNET_ERR_FINISHED` when the peer closed,
/// else `FNET_ERR_RESET`, `FNET_ERR_REFUSED` or `FNET_ERR_TIMED_OUT`.
///
/// # Safety
///
/// Each pointer is null or valid for its type and length; `net` is what
/// `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_recv(
    net: *mut Net,
    stream: TcpStream,
    buf: *mut u8,
    cap: usize,
    received: *mut usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let (buf, out) = unsafe { (Buffer::new(buf, cap), Put::new(received)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (buf, out) = (buf?, out?);
        let (net, st) = s.stream(stream)?;
        // Refused as a look is, before the buffer is written.
        net.tcp(st).peek(0)?;
        out.put(net.tcp_mut(st).recv(buf.open())?);
        Ok(())
    })
}

/// As `fnet_tcp_recv`, leaving the octets in the buffer.
///
/// # Safety
///
/// As `fnet_tcp_recv`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_peek(
    net: *mut Net,
    stream: TcpStream,
    buf: *mut u8,
    cap: usize,
    received: *mut usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let (buf, out) = unsafe { (Buffer::new(buf, cap), Put::new(received)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (buf, out) = (buf?, out?);
        let (net, st) = s.stream(stream)?;
        let mut tcp = net.tcp_mut(st);
        tcp.peek(0)?;
        out.put(tcp.peek_slice(buf.open())?);
        Ok(())
    })
}

/// Writes the connection's status in `*status`. lwIP's `tcp_sent`,
/// `tcp_err` and `connected` callbacks become reads of it after a poll.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_status(
    net: *mut Net,
    stream: TcpStream,
    status: *mut TcpStatus,
) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(status) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let out = out?;
        let (net, st) = s.stream(stream)?;
        out.put(TcpStatus::of(&net.tcp(st).status()?));
        Ok(())
    })
}

/// Writes the connection's settings in `*options`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_options(
    net: *mut Net,
    stream: TcpStream,
    options: *mut TcpOptions,
) -> i32 {
    // SAFETY: the caller's contract.
    let out = unsafe { Put::new(options) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let out = out?;
        let (net, st) = s.stream(stream)?;
        out.put(TcpOptions::of(&net.tcp(st).options()?));
        Ok(())
    })
}

/// Sets the connection's settings to `*options`. lwIP's
/// `tcp_nagle_disable` and `SOF_KEEPALIVE`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_set_options(
    net: *mut Net,
    stream: TcpStream,
    options: *const TcpOptions,
) -> i32 {
    // SAFETY: the caller's contract.
    let given = unsafe { value(options) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let o = given?.rust()?;
        let (net, st) = s.stream(stream)?;
        net.tcp_mut(st).set_options(&o)?;
        Ok(())
    })
}

/// Closes this end and keeps reading: the FIN goes after the queued data
/// at a later poll, and the handle stays valid. lwIP's `tcp_shutdown`
/// with `shut_tx`. `FNET_ERR_INVALID_STATE` when no connection is left.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_shutdown(net: *mut Net, stream: TcpStream) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (net, st) = s.stream(stream)?;
        net.tcp_mut(st).shutdown()?;
        Ok(())
    })
}

/// Closes the connection `*stream` gracefully and clears `*stream`: the
/// FIN goes after the queued data at a later poll, and the row is free
/// once the connection has closed. lwIP's `tcp_close`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_close(net: *mut Net, stream: *mut TcpStream) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { end(net, stream, false) }
}

/// Resets the connection `*stream` and clears `*stream`: the peer gets a
/// reset. lwIP's `tcp_abort`.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_abort(net: *mut Net, stream: *mut TcpStream) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { end(net, stream, true) }
}

/// Closes (`reset` false) or resets the connection `*stream` and clears
/// `*stream`.
///
/// # Safety
///
/// As `fnet_tcp_close`.
unsafe fn end(net: *mut Net, stream: *mut TcpStream, reset: bool) -> i32 {
    // SAFETY: the caller's contract.
    let (h, place) = unsafe { (value(stream), Put::new(stream)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (h, place) = (h?, place?);
        give_up(s, h, |net, slot| match slot {
            TcpSlot::Stream(st) => {
                let done = if reset { net.abort(st) } else { net.close(st) };
                done.map_err(|e| {
                    let code = e.error().into();
                    (TcpSlot::Stream(e.into_socket()), code)
                })
            }
            other => Err((other, Code::InvalidHandle)),
        })?;
        place.put(TcpStream::default());
        Ok(())
    })
}

/// The record and serial of `h`, as the buffer out names it.
fn key(h: impl Handle) -> (u32, u64) {
    let (index, serial) = h.fields();
    (index, serial)
}

/// Writes in `*room` and `*len` the first run of the send buffer's free
/// room, to write in place; `fnet_tcp_commit` sends what was written.
///
/// Until then every other call on the network but `fnet_cancel` gives
/// `FNET_ERR_BUSY`. `FNET_ERR_WOULD_BLOCK` when the buffer is full.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave. The room is valid for writes of `*len` octets until
/// `fnet_tcp_commit` or `fnet_cancel`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_reserve(
    net: *mut Net,
    stream: TcpStream,
    room: *mut *mut u8,
    len: *mut usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let (room_out, len_out) = unsafe { (Put::new(room), Put::new(len)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (room_out, len_out) = (room_out?, len_out?);
        let (net, st) = s.stream(stream)?;
        let mut view = net.tcp_mut(st);
        let room = view.reserve()?;
        room_out.put(room.as_mut_ptr());
        len_out.put(room.len());
        let (index, serial) = key(stream);
        s.out = Out::TcpRoom(index, serial);
        Ok(())
    })
}

/// Sends the first `n` octets of the room `fnet_tcp_reserve` gave, and
/// gives the room back; zero sends nothing.
///
/// `FNET_ERR_INVALID_COUNT` past the room (nothing is sent, and the room
/// is given back all the same), or with no room out.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_commit(net: *mut Net, stream: TcpStream, n: usize) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        let (index, serial) = key(stream);
        let has_room = match s.out {
            Out::TcpRoom(i, k) if (i, k) == (index, serial) => true,
            Out::Nothing => false,
            _ => return Err(Code::Busy),
        };
        let (net, st) = s.stream(stream)?;
        if !has_room {
            return Err(Code::InvalidCount);
        }
        let done = net.tcp_mut(st).commit(n);
        // The room is given up whatever the commit did.
        s.out = Out::Nothing;
        Ok(done?)
    })
}

/// Writes in `*data` and `*len` the first run of ready octets, to read in
/// place; `fnet_tcp_consume` takes them.
///
/// Until then every other call on the network but `fnet_cancel` gives
/// `FNET_ERR_BUSY`. `FNET_ERR_WOULD_BLOCK` when none is ready; once every
/// octet was read, the end, as `fnet_tcp_recv` gives it.
///
/// # Safety
///
/// Each pointer is null or valid for its type; `net` is what `fnet_new`
/// gave. The octets are valid for reads of `*len` until
/// `fnet_tcp_consume` or `fnet_cancel`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_fill_buf(
    net: *mut Net,
    stream: TcpStream,
    data: *mut *const u8,
    len: *mut usize,
) -> i32 {
    // SAFETY: the caller's contract.
    let (data_out, len_out) = unsafe { (Put::new(data), Put::new(len)) };
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        s.nothing_out()?;
        let (data_out, len_out) = (data_out?, len_out?);
        let (net, st) = s.stream(stream)?;
        let view = net.tcp_mut(st);
        let ready = view.fill_buf()?;
        data_out.put(ready.as_ptr());
        len_out.put(ready.len());
        let (index, serial) = key(stream);
        s.out = Out::TcpData(index, serial);
        Ok(())
    })
}

/// Takes the first `n` ready octets: after `fnet_tcp_fill_buf`, which it
/// ends, or after `fnet_tcp_peek`.
///
/// `FNET_ERR_INVALID_COUNT` past the first run, unless `fnet_tcp_peek` gave
/// as many (nothing is taken, and any data buffer out is given back all the
/// same).
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_tcp_consume(net: *mut Net, stream: TcpStream, n: usize) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        let (index, serial) = key(stream);
        match s.out {
            Out::Nothing => {}
            Out::TcpData(i, k) if (i, k) == (index, serial) => {}
            _ => return Err(Code::Busy),
        }
        let (net, st) = s.stream(stream)?;
        let done = net.tcp_mut(st).consume(n);
        // The data buffer is given up whatever the consume did.
        s.out = Out::Nothing;
        Ok(done?)
    })
}

/// Gives the buffer out back unused, if any: a reserved room sends
/// nothing, ready octets stay ready.
///
/// # Safety
///
/// `net` is null or what `fnet_new` gave.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fnet_cancel(net: *mut Net) -> i32 {
    // SAFETY: the caller's contract.
    let state = unsafe { enter(net) };
    run(state, |s| {
        if let Out::TcpRoom(index, serial) = s.out {
            let h = TcpStream::new(index, serial);
            let (net, st) = s.stream(h)?;
            net.tcp_mut(st).commit(0)?;
        }
        s.out = Out::Nothing;
        Ok(())
    })
}

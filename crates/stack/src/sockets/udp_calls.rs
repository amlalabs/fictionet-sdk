//! The calls a UDP socket's user makes: bind and close it, and send and
//! receive whole datagrams, in place or by copy.

use fictionet_core::layer::Rows;
use fictionet_core::{Address, Endpoint};
use fictionet_interface_datagrams::{DfMode, Leading};
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRefusal, BindRequest};
use fictionet_layer_ip::{Memory as IpMemory, SendOptions};
use fictionet_layer_udp::{Bootstrap, Entry, Meta, Queue, SourceCheck, bootstrap_send};

use super::udp::{
    BindError, Pending, UdpError, UdpOptions, UdpOptionsError, UdpRecvError, UdpSendError,
    UdpStatus, UdpTo, payload_max,
};
use super::{InvalidHandle, ListenEndpoint, UdpEntry, UdpHandle, UdpMemory, UdpSockets};
use crate::iface::InterfaceOf;
use crate::{LinkMemory, Stack};

/// The addresses a datagram read from a queue gives its reader.
const fn to_of(m: &Meta) -> UdpTo {
    UdpTo {
        remote: Endpoint {
            address: m.remote,
            port: m.port,
        },
        local: Some(m.local),
    }
}

/// Whether `a` is the unspecified address of its family.
pub(super) const fn unspecified(a: Address) -> bool {
    match a {
        Address::V4(o) => u32::from_be_bytes(o) == 0,
        Address::V6(o) => u128::from_be_bytes(o) == 0,
    }
}

/// Copies `src` to the front of `dst`, which holds it.
fn copy_into(dst: &mut [u8], src: &[u8]) {
    let n = src.len();
    dst[..n].copy_from_slice(src);
}

impl<UM: UdpMemory> UdpSockets<UM> {
    /// The socket at `at` as its user reads it.
    fn status_at(&self, at: usize) -> UdpStatus {
        let Some(s) = self.udp.rows.row(at) else {
            return UdpStatus {
                endpoint: ListenEndpoint::default(),
                is_open: false,
                can_send: false,
                can_recv: false,
                packet_recv_capacity: 0,
                packet_send_capacity: 0,
                payload_recv_capacity: 0,
                payload_send_capacity: 0,
                send_queue: 0,
                recv_queue: 0,
            };
        };
        let (rx, tx) = (s.rx.sizes(), s.tx.sizes());
        UdpStatus {
            endpoint: ListenEndpoint {
                address: s.address,
                port: s.port,
            },
            is_open: s.port != 0,
            can_send: s.tx.len < tx.entries,
            can_recv: s.rx.len > 0,
            packet_recv_capacity: rx.entries,
            packet_send_capacity: tx.entries,
            payload_recv_capacity: rx.payload_bytes,
            payload_send_capacity: tx.payload_bytes,
            send_queue: s.tx.octets(),
            recv_queue: s.rx.octets(),
        }
    }

    /// The status of the socket `h` names.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn status(&self, h: UdpHandle) -> Result<UdpStatus, InvalidHandle> {
        let at = self.row_of(h)?;
        Ok(self.status_at(at))
    }

    /// The settings of the socket `h` names.
    ///
    /// # Errors
    ///
    /// `InvalidHandle` when `h` names no live socket.
    pub fn options(&self, h: UdpHandle) -> Result<UdpOptions, InvalidHandle> {
        let at = self.row_of(h)?;
        match self.entries.as_ref().get(at) {
            Some(e) => Ok(UdpOptions {
                hop_limit: e.hop_limit,
                df_mode: e.df_mode,
                ip_options: e.ip_options,
            }),
            None => Err(InvalidHandle),
        }
    }

    /// [`UdpCalls::set_options`](super::UdpCalls::set_options).
    pub(super) fn set_options(
        &mut self,
        h: UdpHandle,
        options: UdpOptions,
    ) -> Result<(), UdpOptionsError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpOptionsError::InvalidHandle);
        };
        if matches!(options.hop_limit, Some(0)) {
            return Err(UdpOptionsError::InvalidOption);
        }
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.hop_limit = options.hop_limit;
            e.df_mode = options.df_mode;
            e.ip_options = options.ip_options;
        }
        Ok(())
    }

    /// The bind of [`bind_udp`](crate::iface::InterfaceOf::bind_udp), over
    /// the addresses this table holds.
    pub(crate) fn bind(&mut self, h: UdpHandle, local: ListenEndpoint) -> Result<(), BindError> {
        let Ok(at) = self.row_of(h) else {
            return Err(BindError::InvalidHandle);
        };
        let Some(row) = self.udp.rows.row(at) else {
            return Err(BindError::InvalidHandle);
        };
        if row.port != 0 {
            return Err(BindError::InvalidState);
        }
        let req = BindRequest {
            address: local.address,
            port: local.port,
            remote: None,
        };
        match self.udp.bind_at(at, &req) {
            BindOutcome::Bound(_) => Ok(()),
            BindOutcome::Refused(BindRefusal::InUse) => Err(BindError::InUse),
            BindOutcome::Refused(BindRefusal::NotLocal) => Err(BindError::NotLocal),
            BindOutcome::Refused(_) => Err(BindError::Unaddressable),
        }
    }

    /// [`UdpCalls::close`](super::UdpCalls::close).
    pub(super) fn close(&mut self, h: UdpHandle) -> Result<(), InvalidHandle> {
        let at = self.row_of(h)?;
        self.remove(at);
        Ok(())
    }

    /// [`UdpCalls::take_error`](super::UdpCalls::take_error).
    pub(super) fn take_error(&mut self, h: UdpHandle) -> Result<Option<UdpError>, InvalidHandle> {
        let at = self.row_of(h)?;
        match self.entries.as_mut().get_mut(at) {
            Some(e) => Ok(e.error.take()),
            None => Ok(None),
        }
    }

    /// The entry a datagram the socket at `at` queues with `options` octets of
    /// IP options carries.
    fn outbound(&self, at: usize, source: SourceCheck, options: Leading) -> Entry {
        let (port, hop_limit, df_mode) =
            match (self.udp.rows.row(at), self.entries.as_ref().get(at)) {
                (Some(row), Some(e)) => (row.port, e.hop_limit, e.df_mode),
                _ => (0, None, DfMode::Want),
            };
        Entry::Outbound {
            source_port: port,
            tos: 0,
            hop_limit,
            df_mode,
            source,
            options,
        }
    }

    /// The local and remote addresses and the source check a datagram of
    /// `len` octets, IP options in front, to `to` from the socket at `at`, in mode `df_mode`, is
    /// queued with now (`ends_of`, under the limits now in force). A
    /// source the host does not hold now, or one left to a host with no
    /// address of its family now, is refused (`unheld`), and so is 0.0.0.0
    /// to any address but the limited broadcast one (`bootstrap_send`), and a
    /// remote IP has no next hop for ([`Stack::reaches`]; Linux: `ENETUNREACH`).
    /// A send that leaves its source to the host goes from the one chosen here
    /// (`sourced`).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn ends_now<LM: LinkMemory, IM: IpMemory>(
        &self,
        stack: &Stack<LM, IM>,
        at: usize,
        df_mode: DfMode,
        to: &UdpTo,
        len: usize,
    ) -> Result<(Address, SourceCheck), UdpSendError> {
        let limits = limits_to(stack, df_mode, &to.remote.address, len);
        let Some(row) = self.udp.rows.row(at) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let to = UdpTo {
            remote: to.remote,
            local: sourced(stack, row.address, row.bootstrap, to),
        };
        let (local, source) = ends_of(row, &to, len, limits, (self.udp.source4, self.udp.source6))?;
        let goes = if matches!(source, SourceCheck::Unspecified) {
            bootstrap_send(row.bootstrap, &local, &to.remote.address)
        } else {
            !unheld(stack, &local)
                && (stack.went(&to.remote.address) || stack.reaches(local, to.remote.address))
        };
        if !goes {
            return Err(UdpSendError::Unaddressable);
        }
        Ok((local, source))
    }

    /// [`UdpCalls::send_slice`](super::UdpCalls::send_slice).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn send_slice<LM: LinkMemory, IM: IpMemory>(
        &mut self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
        data: &[u8],
        to: &UdpTo,
    ) -> Result<(), UdpSendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let (hop_limit, df_mode, options) = match self.entries.as_mut().get_mut(at) {
            Some(e) => {
                // The place `send_room` gave, if any, is given up.
                e.pending.len = usize::MAX;
                (e.hop_limit, e.df_mode, e.ip_options.count())
            }
            None => return Err(UdpSendError::InvalidHandle),
        };
        if options.octets() != 0 {
            return self.send_through_room(interface, h, data, to);
        }
        let (local, source) = self.ends_now(&interface.stack, at, df_mode, to, data.len())?;
        let Some(row) = self.udp.rows.row_mut(at) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let entry = Entry::Outbound {
            source_port: row.port,
            tos: 0,
            hop_limit,
            df_mode,
            source,
            options: Leading::NONE,
        };
        if row
            .tx
            .push(local, to.remote.address, to.remote.port, entry, &[], data)
        {
            Ok(())
        } else {
            Err(no_room(&row.tx, data.len()))
        }
    }

    /// `send_slice` on a socket with IP options, which `send_room` puts in front of the data.
    #[cold]
    #[inline(never)]
    fn send_through_room<LM: LinkMemory, IM: IpMemory>(
        &mut self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
        data: &[u8],
        to: &UdpTo,
    ) -> Result<(), UdpSendError> {
        match self.send_room(interface, h, data.len(), to) {
            Ok(room) => room.copy_from_slice(data),
            Err(why) => return Err(why),
        }
        self.send_written(interface, h)
    }

    /// [`UdpCalls::send_room`](super::UdpCalls::send_room).
    pub(super) fn send_room<LM: LinkMemory, IM: IpMemory>(
        &mut self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
        len: usize,
        to: &UdpTo,
    ) -> Result<&mut [u8], UdpSendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let (df_mode, options) = match self.entries.as_ref().get(at) {
            Some(e) => (e.df_mode, options_to(&e.ip_options, &to.remote.address)),
            None => return Err(UdpSendError::InvalidHandle),
        };
        let Some(options) = options else {
            return Err(UdpSendError::Unaddressable);
        };
        let len = len.saturating_add(options.octets());
        // `?` has no translation in a function that lends a place.
        if let Err(e) = self.ends_now(&interface.stack, at, df_mode, to, len) {
            return Err(e);
        }
        let Some(row) = self.udp.rows.row_mut(at) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let Some(place) = row.tx.place(len) else {
            return Err(no_room(&row.tx, len));
        };
        let data = place + options.octets();
        row.tx.payload.as_mut()[place..data].copy_from_slice(options_of(
            &self.entries,
            at,
            options,
        ));
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.pending = Pending {
                to: *to,
                place,
                len,
                options,
            };
        }
        let end = place + len;
        Ok(&mut row.tx.payload.as_mut()[data..end])
    }

    /// [`UdpCalls::send_written`](super::UdpCalls::send_written).
    pub(super) fn send_written<LM: LinkMemory, IM: IpMemory>(
        &mut self,
        interface: &InterfaceOf<LM, IM>,
        h: UdpHandle,
    ) -> Result<(), UdpSendError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpSendError::InvalidHandle);
        };
        let pending = match self.entries.as_mut().get_mut(at) {
            Some(e) => {
                let p = e.pending;
                e.pending = Pending::NONE;
                p
            }
            None => Pending::NONE,
        };
        if pending.len == usize::MAX {
            return Err(UdpSendError::InvalidCount);
        }
        let df_mode = match self.entries.as_ref().get(at) {
            Some(e) => e.df_mode,
            None => return Err(UdpSendError::InvalidHandle),
        };
        let place = match self.udp.rows.row(at) {
            Some(row) => row.tx.place(pending.len),
            None => return Err(UdpSendError::InvalidHandle),
        };
        if !matches!(place, Some(p) if p == pending.place) {
            return Err(UdpSendError::InvalidCount);
        }
        let (local, source) =
            self.ends_now(&interface.stack, at, df_mode, &pending.to, pending.len)?;
        let entry = self.outbound(at, source, pending.options);
        let Some(row) = self.udp.rows.row_mut(at) else {
            return Err(UdpSendError::InvalidHandle);
        };
        match row.tx.reserve(
            local,
            pending.to.remote.address,
            pending.to.remote.port,
            entry,
            pending.len,
        ) {
            Some(_) => Ok(()),
            None => Err(UdpSendError::WouldBlock),
        }
    }

    /// [`UdpCalls::give_up_room`](super::UdpCalls::give_up_room).
    pub(super) fn give_up_room(&mut self, h: UdpHandle) -> Result<(), InvalidHandle> {
        let at = self.row_of(h)?;
        if let Some(e) = self.entries.as_mut().get_mut(at) {
            e.pending = Pending::NONE;
        }
        Ok(())
    }

    /// [`UdpCalls::recv`](super::UdpCalls::recv).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn recv(&mut self, h: UdpHandle) -> Result<(&[u8], UdpTo), UdpRecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(row) = self.udp.rows.row_mut(at) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(m) = row.rx.front() else {
            return Err(UdpRecvError::WouldBlock);
        };
        let m = *m;
        row.rx.pop();
        Ok((row.rx.data(&m), to_of(&m)))
    }

    /// [`UdpCalls::recv_slice`](super::UdpCalls::recv_slice).
    #[allow(
        clippy::inline_always,
        reason = "keeps the call fused in the caller's loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(super) fn recv_slice(
        &mut self,
        h: UdpHandle,
        out: &mut [u8],
    ) -> Result<(usize, UdpTo), UdpRecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(row) = self.udp.rows.row_mut(at) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(m) = row.rx.front() else {
            return Err(UdpRecvError::WouldBlock);
        };
        let m = *m;
        let payload = row.rx.data(&m);
        let n = payload.len();
        if out.len() < n {
            return Err(UdpRecvError::Truncated);
        }
        copy_into(out, payload);
        row.rx.pop();
        Ok((n, to_of(&m)))
    }

    /// The oldest datagram, left in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    pub fn peek(&self, h: UdpHandle) -> Result<(&[u8], UdpTo), UdpRecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(row) = self.udp.rows.row(at) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(m) = row.rx.front() else {
            return Err(UdpRecvError::WouldBlock);
        };
        Ok((row.rx.data(m), to_of(m)))
    }

    /// The IP options of the oldest datagram, the one [`Self::peek`] gives:
    /// their octets as they stood in its IPv4 header, padding included
    /// ("UDP MUST pass any IP option that it receives from the IP layer
    /// transparently to the application layer", RFC 1122 4.1.3.2). Empty for
    /// a header without options, and for IPv6, which has none: its extension
    /// headers are not given. No RFC asks UDP for them; RFC 3542, which is
    /// informational, describes calls that would.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits.
    pub fn peek_options(&self, h: UdpHandle) -> Result<&[u8], UdpRecvError> {
        let Ok(at) = self.row_of(h) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(row) = self.udp.rows.row(at) else {
            return Err(UdpRecvError::InvalidHandle);
        };
        let Some(m) = row.rx.front() else {
            return Err(UdpRecvError::WouldBlock);
        };
        match m.remote {
            Address::V4(_) => Ok(row.rx.options(m)),
            Address::V6(_) => Ok(&[]),
        }
    }

    /// Copies the oldest datagram into `out`, leaving it in the queue.
    ///
    /// # Errors
    ///
    /// `WouldBlock` when none waits; `Truncated` when it is longer than
    /// `out`: nothing is copied.
    pub fn peek_slice(&self, h: UdpHandle, out: &mut [u8]) -> Result<(usize, UdpTo), UdpRecvError> {
        let (payload, to) = self.peek(h)?;
        let n = payload.len();
        if out.len() < n {
            return Err(UdpRecvError::Truncated);
        }
        copy_into(out, payload);
        Ok((n, to))
    }
}

/// Whether the host has no source for a datagram from `local`, as `sourced`
/// left it: it is unspecified, so the host holds no address of its family, or
/// it is an address the host does not hold now, whatever the socket last
/// checked (RFC 1122 section 3.3.4.2). Such a send is refused at the call, as
/// Linux refuses it.
fn unheld<LM: LinkMemory, IM: IpMemory>(stack: &Stack<LM, IM>, local: &Address) -> bool {
    unspecified(*local) || !stack.holds_source(local)
}

/// The source `to` names. A send that names `::` names none (RFC 3542
/// section 6.2).
const fn named(to: &UdpTo) -> Option<Address> {
    match to.remote.address {
        Address::V4(_) => to.local,
        Address::V6(_) => match to.local {
            Some(Address::V6(o)) => {
                if u128::from_be_bytes(o) == 0 {
                    None
                } else {
                    to.local
                }
            }
            _ => to.local,
        },
    }
}

/// Whether a send to `remote` that names the source `named`, from a socket bound
/// to `bound`, leaves its source to the host: it names none and `bound` is none,
/// or it names 0.0.0.0 without the permission to send from there. An unspecified
/// address of the other family is not left to the host: `ends_of` refuses it.
const fn left_to_host(
    bound: Option<Address>,
    permission: Bootstrap,
    named: Option<Address>,
    remote: &Address,
) -> bool {
    match named {
        None => bound.is_none(),
        Some(Address::V6(_)) => false,
        Some(Address::V4(o)) => match *remote {
            Address::V6(_) => false,
            Address::V4(_) => match permission {
                Bootstrap::Off => u32::from_be_bytes(o) == 0,
                Bootstrap::Acquiring => false,
            },
        },
    }
}

/// The source of a send to `to` from a socket bound to `bound`: the one it
/// names, or [`Stack::source_for`] when it leaves it to the host and the host has one. It is
/// chosen once, at the call, as Linux chooses it in `sendmsg`.
#[allow(
    clippy::inline_always,
    reason = "keeps the send fused in the caller's loop"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
fn sourced<LM: LinkMemory, IM: IpMemory>(
    stack: &Stack<LM, IM>,
    bound: Option<Address>,
    permission: Bootstrap,
    to: &UdpTo,
) -> Option<Address> {
    let named = named(to);
    if !left_to_host(bound, permission, named, &to.remote.address) {
        return named;
    }
    match stack.source_for(to.remote.address) {
        Some(source) => Some(source),
        None => named,
    }
}

/// How many octets of IP options a datagram to `remote` has from a socket set to
/// `options`, or `None` when it can't go with them: they are those of RFC 791, for
/// which IPv6's header has no place.
const fn options_to(options: &SendOptions, remote: &Address) -> Option<Leading> {
    let count = options.count();
    match remote {
        Address::V6(_) if count.octets() != 0 => None,
        _ => Some(count),
    }
}

/// The IP options that a datagram with `count` octets of them has from the socket at `at`.
fn options_of<E: AsRef<[UdpEntry]>>(entries: &E, at: usize, count: Leading) -> &[u8] {
    if count.octets() == 0 {
        return &[];
    }
    match entries.as_ref().get(at) {
        Some(e) => e.ip_options.bytes(),
        None => &[],
    }
}

/// The most data octets of a datagram to `remote` (IPv4, IPv6): what the
/// interface sends whole, and under `Do` what the path is known to take. When
/// `len` octets are more than that, `remote` may still be the host itself.
#[allow(
    clippy::inline_always,
    reason = "a few compares in the caller's loop unless the mode is `Do` or `len` is long"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
fn limits_to<LM: LinkMemory, IM: IpMemory>(
    stack: &Stack<LM, IM>,
    df_mode: DfMode,
    remote: &Address,
    len: usize,
) -> (usize, usize) {
    let (size4, size6) = stack.sizes();
    let limits = (
        payload_max(size4, fictionet_layer_udp::LENGTH4_MAX),
        payload_max(size6, fictionet_layer_udp::LENGTH6_MAX),
    );
    let most = match remote {
        Address::V4(_) => limits.0,
        Address::V6(_) => limits.1,
    };
    if (len > most) | matches!(df_mode, DfMode::Do) {
        known_limits(stack, df_mode, remote, limits)
    } else {
        limits
    }
}

/// `limits`, the most data octets of a datagram (IPv4, IPv6), or what `stack`
/// knows of `remote`. One to the host itself crosses no link, so it is as long
/// as the host receives; without IPv6 (`limits.1` is zero) none goes there.
#[cold]
#[inline(never)]
fn known_limits<LM: LinkMemory, IM: IpMemory>(
    stack: &Stack<LM, IM>,
    df_mode: DfMode,
    remote: &Address,
    limits: (usize, usize),
) -> (usize, usize) {
    if !stack.turns_back_at(remote, stack.last_now()) {
        return match df_mode {
            DfMode::Do => path_limits(stack, remote, limits),
            DfMode::Want | DfMode::Dont => limits,
        };
    }
    let (_, size) = stack.udp_max_sizes(*remote, *remote, 0);
    match remote {
        Address::V4(_) => (
            payload_max(size, fictionet_layer_udp::LENGTH4_MAX),
            limits.1,
        ),
        Address::V6(_) if limits.1 == 0 => limits,
        Address::V6(_) => (
            limits.0,
            payload_max(size, fictionet_layer_udp::LENGTH6_MAX),
        ),
    }
}

/// `limits`, the most data octets of a datagram (IPv4, IPv6), or less when
/// `stack` knows a path to `remote` that takes less (RFC 1191 section 6.1,
/// RFC 8201 section 5.1).
#[cold]
#[inline(never)]
fn path_limits<LM: LinkMemory, IM: IpMemory>(
    stack: &Stack<LM, IM>,
    remote: &Address,
    limits: (usize, usize),
) -> (usize, usize) {
    let mtu = stack.path_mtu(remote) as usize;
    match remote {
        Address::V4(_) => {
            let ip = mtu.saturating_sub(fictionet_layer_ip::HEADER4);
            let most = payload_max(ip, fictionet_layer_udp::LENGTH4_MAX);
            (if most < limits.0 { most } else { limits.0 }, limits.1)
        }
        Address::V6(_) => {
            let ip = mtu.saturating_sub(fictionet_layer_ip::HEADER6);
            let most = payload_max(ip, fictionet_layer_udp::LENGTH6_MAX);
            (limits.0, if most < limits.1 { most } else { limits.1 })
        }
    }
}

/// Why `queue` has no room for a datagram of `len` octets: it never has, or it
/// has once others have gone.
fn no_room<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>>(
    queue: &Queue<M, P>,
    len: usize,
) -> UdpSendError {
    if queue.sizes().payload_bytes < len {
        UdpSendError::TooLarge
    } else {
        UdpSendError::WouldBlock
    }
}

/// The local address and the source check of a datagram of `size` octets to
/// `to` from `row`, under the payload limits `limits` and
/// the interface's sources `sources` (IPv4, IPv6). The unspecified and the
/// loopback addresses, and the rest of 0.0.0.0/8, are no remote (RFC 1122
/// 3.2.1.3 (b) and (g), RFC 4291 2.5.2 and 2.5.3).
#[allow(
    clippy::inline_always,
    reason = "keeps the send fused in the caller's loop"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
const fn ends_of<M: AsRef<[Meta]> + AsMut<[Meta]>, P: AsRef<[u8]> + AsMut<[u8]>>(
    row: &fictionet_layer_udp::Socket<M, P>,
    to: &UdpTo,
    size: usize,
    limits: (usize, usize),
    sources: (u32, u128),
) -> Result<(Address, SourceCheck), UdpSendError> {
    if (row.port == 0) | (to.remote.port == 0) {
        return Err(UdpSendError::Unaddressable);
    }
    // Each family on its own path, so a constant remote folds its checks.
    match to.remote.address {
        Address::V4(r) => {
            let r = u32::from_be_bytes(r);
            if (r < 0x0100_0000) | ((0x7f00_0000 <= r) & (r < 0x8000_0000)) {
                return Err(UdpSendError::Unaddressable);
            }
            if size > limits.0 {
                return Err(UdpSendError::TooLarge);
            }
            match (to.local, row.address) {
                (Some(Address::V4(l)), _) => {
                    let local = Address::V4(l);
                    Ok((local, row.source_of(&local, sources.0, sources.1)))
                }
                (None, Some(Address::V4(l))) => Ok((Address::V4(l), row.checked4)),
                (None, None) => Ok((Address::V4([0; 4]), row.checked4)),
                _ => Err(UdpSendError::Unaddressable),
            }
        }
        Address::V6(r) => {
            if (u128::from_be_bytes(r) <= 1) | (limits.1 == 0) {
                return Err(UdpSendError::Unaddressable);
            }
            if size > limits.1 {
                return Err(UdpSendError::TooLarge);
            }
            match (to.local, row.address) {
                (Some(Address::V6(l)), _) => {
                    let local = Address::V6(l);
                    Ok((local, row.source_of(&local, sources.0, sources.1)))
                }
                (None, Some(Address::V6(l))) => Ok((Address::V6(l), row.checked6)),
                (None, None) => Ok((Address::V6([0; 16]), row.checked6)),
                _ => Err(UdpSendError::Unaddressable),
            }
        }
    }
}

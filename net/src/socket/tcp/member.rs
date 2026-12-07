//! A TCP socket of a set, to change: the set's TCP host and the place it
//! was last pointed at. `SocketSet::get_mut` points it and hands it out;
//! its smoltcp calls are in `calls.rs`. This file holds what the set does
//! with the host: makes it at the key, seats and unseats rows, makes the
//! OPENs asked before, and pulls the host's reports.

use fictionet_core::layer::{Pulled, Takes};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::{
    TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpReport, TcpRowReport, TcpSetting,
};

use super::view::{View, owned_socket_at, socket_at};
use super::{Host, Open, Socket, SocketRows, host_on, icmp_message, next_ephemeral};
use crate::iface::SocketStorage;
use crate::socket::Socket as SetSocket;
use crate::storage::ManagedSlice;
use crate::wire::IpListenEndpoint;

#[path = "calls.rs"]
mod calls;

/// The ephemeral ports there are (RFC 6056 section 3.3.1).
const EPHEMERAL_COUNT: u32 = 0x1_0000 - fictionet_layer_tcp::EPHEMERAL_FIRST as u32;

/// A TCP socket of a set, to change.
///
/// `SocketSet::get_mut` points the set's one `Member` at the socket and
/// hands it out. Each of its calls is one call of the set's TCP host, or
/// one view, on the socket's connection.
#[allow(
    clippy::struct_excessive_bools,
    reason = "marks of the host's state, each read on its own path"
)]
pub struct Member<'a> {
    /// The set's TCP host, whose memory is the set's storage.
    pub(crate) host: Host<'a>,
    /// The slot it was last pointed at.
    at: usize,
    /// Whether the host was made with the interface's key. Before, it is a
    /// host made by `Tcp::new` on a zero key that holds the storage, takes
    /// no call and seats no row; the OPENs asked wait in the sockets.
    keyed: bool,
    /// A host call changed a connection since the set last said so.
    pub(crate) called: bool,
    /// The host may have work although the set holds no TCP socket: a
    /// reset owed for a segment, or a row a removed socket left.
    pub(crate) pending: bool,
    /// The moment of the set's last poll, in milliseconds. A call between
    /// polls is made at it: the application calls after the poll, so at no
    /// earlier moment, and TCP's own clock moves only with its segments.
    pub(crate) now: u64,
    /// The moment the host's egress is next asked: zero after an input (a
    /// segment, a host call, a row seated or unseated, the link resolved);
    /// after an egress that sent, a moment already reached; after one that
    /// sent nothing, the moment the host next has work with no new input
    /// (`Layer::wake`).
    due_at: u64,
    /// The host had an input since its last egress.
    input: bool,
    /// The host had an input or ran its egress since the set's last poll
    /// ended: its reports are pulled at the end of this one.
    pub(crate) touched: bool,
}

impl core::fmt::Debug for Member<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Member")
            .field("at", &self.at)
            .field("state", &self.view().state())
            .finish_non_exhaustive()
    }
}

impl<'a> Member<'a> {
    /// The member of a set on `storage`, before the key.
    pub(crate) fn new(storage: ManagedSlice<'a, SocketStorage<'a>>) -> Self {
        Self {
            host: host_on(storage, [0; 32]),
            at: 0,
            keyed: false,
            called: false,
            pending: false,
            now: 0,
            due_at: u64::MAX,
            input: false,
            touched: false,
        }
    }

    /// The set's storage.
    #[inline]
    pub(crate) const fn slots(&self) -> &ManagedSlice<'a, SocketStorage<'a>> {
        &self.host.memory().storage
    }

    /// The set's storage, to change what it keeps besides the host's rows.
    #[inline]
    pub(crate) const fn slots_mut(&mut self) -> &mut ManagedSlice<'a, SocketStorage<'a>> {
        &mut self.host.memory_mut().storage
    }

    /// The socket it is pointed at.
    #[inline]
    fn slot(&self) -> &Socket<'a> {
        socket_at(&self.host, self.at)
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::panic)]
    fn invalid_slot_mut() -> ! {
        panic!("handle does not refer to a valid socket")
    }

    /// The socket it is pointed at, to change what the socket keeps.
    #[inline]
    fn slot_mut(&mut self) -> &mut Socket<'a> {
        let at = self.at;
        match self.slots_mut().get_mut(at) {
            Some(SocketStorage {
                socket: Some(SetSocket::Tcp(s)),
            }) => s,
            _ => Self::invalid_slot_mut(),
        }
    }

    /// Points it at the TCP socket in slot `at`.
    ///
    /// # Panics
    ///
    /// When the slot holds no socket, or one of another kind.
    #[inline]
    pub(crate) fn point(&mut self, at: usize) -> &mut Self {
        let _ = owned_socket_at(&self.host, at);
        self.at = at;
        self
    }

    /// The connection of the socket it is pointed at.
    #[inline]
    pub(crate) fn name(&self) -> Option<TcpName> {
        self.view().name()
    }

    /// The socket it is pointed at, to read.
    #[inline]
    pub(crate) const fn view(&self) -> View<'_, 'a> {
        View::at(&self.host, self.at)
    }

    /// The host had an input.
    #[inline]
    pub(crate) const fn mark_input(&mut self) {
        self.due_at = 0;
        self.input = true;
        self.touched = true;
    }

    /// Whether the host's egress is to be asked at `now`: it had an input
    /// since, or its quiet time is over.
    #[inline]
    pub(crate) const fn egress_due(&self, now: u64) -> bool {
        now >= self.due_at
    }

    /// Records a known quiet deadline for the host directly.
    #[inline]
    pub(crate) const fn set_due_at(&mut self, due_at: u64) {
        self.due_at = due_at;
    }

    /// After the host's egress: when it had no input and sent nothing, the
    /// host is quiet until `Layer::wake` says it has work.
    #[inline]
    pub(crate) fn egress_done(&mut self, sent: bool) {
        // A due moment already reached stays reached: the egress is asked
        // again at the next poll.
        if !(sent | self.input) {
            self.due_at = self.quiet_wake();
        }
        self.input = false;
        self.touched = true;
    }

    #[cold]
    #[inline(never)]
    fn quiet_wake(&self) -> u64 {
        // Multi-row hosts skip the wake scan here so an idle poll pays no extra
        // pass over every row.
        if fictionet_core::layer::Rows::count(self.host.memory()) <= 1 {
            fictionet_core::layer::Layer::wake(&self.host)
        } else {
            0
        }
    }

    /// Whether the host has the interface's key.
    pub(crate) const fn keyed(&self) -> bool {
        self.keyed
    }

    /// Makes the host with the interface's `key`, at the first moment the
    /// set has it: the storage moves into `Tcp::new`, then each TCP socket's
    /// row is seated and its OPEN made.
    #[cold]
    #[inline(never)]
    pub(crate) fn key(&mut self, key: [u8; 32]) {
        if self.keyed {
            return;
        }
        let rows = core::mem::replace(
            self.host.memory_mut(),
            SocketRows::new(ManagedSlice::Borrowed(&mut [])),
        );
        self.host = host_on(rows.storage, key);
        self.keyed = true;
        let at = self.at;
        let mut place = 0;
        while place < self.slots().len() {
            if matches!(
                self.slots().get(place),
                Some(SocketStorage {
                    socket: Some(SetSocket::Tcp(_)),
                })
            ) {
                self.enter(place);
            }
            place = place.saturating_add(1);
        }
        self.at = at;
    }

    /// The TCP socket just put in slot `at` enters the host: its row is
    /// seated, and the OPEN it asked for made, with its settings. Before
    /// the key it waits.
    #[cold]
    #[inline(never)]
    pub(crate) fn enter(&mut self, at: usize) {
        if !self.keyed {
            return;
        }
        self.at = at;
        let s = self.slot_mut();
        // Only a row the socket keeps is seated: a seated row is the
        // host's already, and a vacant slot has none.
        let Some(row) = s.take_row(false) else {
            return;
        };
        s.shell_mut().generation = None;
        if let Err(row) = self.host.seat(at, row) {
            // A buffer longer than the host takes (`MAX_HALF`): the socket
            // keeps its buffers and stays CLOSED.
            let s = self.slot_mut();
            let _ = s.put_row(row, false);
            s.shell_mut().open = Open::None;
            return;
        }
        let open = self.slot().shell().open;
        let listen = self.slot().shell().listen;
        match open {
            Open::None => {}
            Open::Passive { port, bound } => {
                let _ = self.open_passive(port, bound, listen);
            }
            Open::Active {
                local,
                local_port,
                remote,
                remote_port,
                now,
                drawn,
            } => {
                let _ = self.open_active(local, local_port, remote, remote_port, now, drawn);
            }
        }
    }

    /// Finishes an accepted passive or active OPEN on the current slot.
    #[inline]
    fn finish_open(&mut self, name: TcpName, listen: Option<IpListenEndpoint>) {
        let s = self.slot_mut();
        let shell = s.shell_mut();
        shell.open = Open::None;
        shell.generation = Some(name.generation);
        shell.icmp_error = None;
        shell.abandoned = 0;
        shell.listen = listen;
        let settings = shell.settings;
        self.called = true;
        self.mark_input();
        let now = self.now;
        if settings.ack_delay_ms != super::Settings::OPENED.ack_delay_ms {
            let _ = self.host.host_call(
                now,
                TcpHostCall::Set {
                    name,
                    setting: TcpSetting::AckDelayMs(settings.ack_delay_ms),
                },
            );
        }
        if settings.custom_other {
            self.apply_other_settings(now, name, settings);
        }
    }

    #[cold]
    #[inline(never)]
    fn apply_other_settings(&mut self, now: u64, name: TcpName, settings: super::Settings) {
        settings.give_other(|setting| {
            let _ = self.host.host_call(now, TcpHostCall::Set { name, setting });
        });
    }

    /// Passive OPEN on the current slot.
    #[inline]
    pub(crate) fn open_passive(
        &mut self,
        port: u16,
        bound: fictionet_interface_streams::tcp::TcpBound,
        listen: Option<IpListenEndpoint>,
    ) -> Result<(), TcpError> {
        let row = self.at;
        let res = match self.host.host_call(
            self.now,
            TcpHostCall::OpenPassive {
                row,
                local_port: port,
                bound,
            },
        ) {
            TcpHostAnswer::Named(name) => Ok(name),
            TcpHostAnswer::Refused(e) => self.open_refused(
                self.now,
                TcpHostCall::OpenPassive {
                    row,
                    local_port: port,
                    bound,
                },
                e,
            ),
            _ => Err(TcpError::InsufficientResources),
        };
        match res {
            Ok(name) => {
                self.finish_open(name, listen);
                Ok(())
            }
            Err(e) => {
                self.slot_mut().shell_mut().open = Open::None;
                Err(e)
            }
        }
    }

    /// Active OPEN on the current slot, retrying drawn ephemeral ports on
    /// four-tuple collision (RFC 6056 section 3.3.1).
    #[inline]
    pub(crate) fn open_active(
        &mut self,
        local: fictionet_core::Address,
        local_port: u16,
        remote: fictionet_core::Address,
        remote_port: u16,
        now: u64,
        drawn: bool,
    ) -> Result<(), TcpError> {
        let res = match self.open_active_once(local, local_port, remote, remote_port, now) {
            Ok(name) => Ok(name),
            Err(TcpError::ConnectionAlreadyExists) if drawn => {
                self.retry_ephemeral(local, local_port, remote, remote_port, now)
            }
            Err(e) => Err(e),
        };
        match res {
            Ok(name) => {
                self.finish_open(name, None);
                Ok(())
            }
            Err(e) => {
                self.slot_mut().shell_mut().open = Open::None;
                Err(e)
            }
        }
    }

    #[inline]
    fn open_active_once(
        &mut self,
        local: fictionet_core::Address,
        local_port: u16,
        remote: fictionet_core::Address,
        remote_port: u16,
        now: u64,
    ) -> Result<TcpName, TcpError> {
        let row = self.at;
        match self.host.host_call(
            now,
            TcpHostCall::OpenActive {
                row,
                local_address: local,
                local_port,
                remote_address: remote,
                remote_port,
            },
        ) {
            TcpHostAnswer::Named(name) => Ok(name),
            TcpHostAnswer::Refused(e) => self.open_refused(
                now,
                TcpHostCall::OpenActive {
                    row,
                    local_address: local,
                    local_port,
                    remote_address: remote,
                    remote_port,
                },
                e,
            ),
            _ => Err(TcpError::InsufficientResources),
        }
    }

    #[cold]
    #[inline(never)]
    fn retry_ephemeral(
        &mut self,
        local: fictionet_core::Address,
        mut local_port: u16,
        remote: fictionet_core::Address,
        remote_port: u16,
        now: u64,
    ) -> Result<TcpName, TcpError> {
        let mut tries = 0;
        while tries < EPHEMERAL_COUNT {
            local_port = next_ephemeral(local_port);
            tries = tries.saturating_add(1);
            let r = self.open_active_once(local, local_port, remote, remote_port, now);
            if !matches!(r, Err(TcpError::ConnectionAlreadyExists)) {
                return r;
            }
        }
        Err(TcpError::ConnectionAlreadyExists)
    }

    #[cold]
    #[inline(never)]
    fn open_refused(
        &mut self,
        now: u64,
        call: TcpHostCall,
        error: TcpError,
    ) -> Result<TcpName, TcpError> {
        if matches!(error, TcpError::InsufficientResources) && self.pull_reports(now) {
            match self.host.host_call(now, call) {
                TcpHostAnswer::Named(name) => Ok(name),
                TcpHostAnswer::Refused(e) => Err(e),
                _ => Err(TcpError::InsufficientResources),
            }
        } else {
            Err(error)
        }
    }

    /// Pulls every report the host holds (`Takes::pull`, one compare when
    /// it holds none): a soft ICMP error is kept in its socket for
    /// `take_icmp_error`, the others are read in the connection's state.
    /// True if there was one.
    #[inline]
    pub(crate) fn pull_reports(&mut self, now: u64) -> bool {
        let first = Takes::pull(&mut self.host, now);
        if matches!(first, Pulled::Nothing) {
            return false;
        }
        self.keep_reports(first, now);
        true
    }

    /// The reports from `first` on.
    #[cold]
    #[inline(never)]
    fn keep_reports(&mut self, first: Pulled<Notice<TcpRowReport, TcpError>>, now: u64) {
        let mut next = first;
        while let Pulled::Up(notice) = next {
            if let Notice::Report(TcpRowReport { name, report }) = notice
                && let Some(SocketStorage {
                    socket: Some(SetSocket::Tcp(s)),
                }) = self.slots_mut().get_mut(name.row)
                && s.shell_mut().generation == Some(name.generation)
            {
                match report {
                    TcpReport::Icmp { kind, code, .. } => {
                        s.shell_mut().icmp_error = Some(icmp_message(kind, code));
                    }
                    TcpReport::Abandoned { octets } => {
                        let shell = s.shell_mut();
                        shell.abandoned = shell.abandoned.saturating_add(octets);
                    }
                    _ => {}
                }
            }
            next = Takes::pull(&mut self.host, now);
        }
    }

    /// Releases the pointed-to row and keeps it in the host while it closes.
    pub(crate) fn release(&mut self, now: u64) -> bool {
        let Some(name) = self.name() else {
            return false;
        };
        if !matches!(
            self.host.host_call(now, TcpHostCall::Release { name }),
            TcpHostAnswer::Taken
        ) {
            return false;
        }
        let shell = self.slot_mut().shell_mut();
        shell.leaving = true;
        #[cfg(feature = "async")]
        {
            shell.rx_waker.wake();
            shell.tx_waker.wake();
        }
        self.pending = true;
        self.called = true;
        self.mark_input();
        true
    }

    /// Takes the TCP socket in slot `at` out of the set. An open
    /// connection is aborted (RFC 9293 section 3.10.5: the peer gets the
    /// reset), its reports pulled, and its row unseated, which gives the
    /// buffers back. `None` when the host keeps the row: it owes the
    /// reset and the host's ring of resets is full. The slot then stays,
    /// `leaving`, until the reset has gone into the ring
    /// ([`Member::sweep_leaving`]).
    #[cold]
    #[inline(never)]
    pub(crate) fn remove(&mut self, at: usize) -> Option<Socket<'a>> {
        self.point(at);
        if self.slot().seated() {
            if let Some(name) = self.name()
                && self.host.status(name).is_some()
            {
                let _ = self.host.host_call(self.now, TcpHostCall::Abort { name });
                self.called = true;
            }
            self.pending = true;
            self.mark_input();
            let _ = self.pull_reports(self.now);
            let Some(row) = self.host.unseat(at) else {
                self.slot_mut().shell_mut().leaving = true;
                self.pending = true;
                return None;
            };
            let _ = self.slot_mut().put_row(row, false);
        }
        let slot = self.slots_mut().get_mut(at)?;
        match slot.socket.take() {
            Some(SetSocket::Tcp(mut s)) => {
                s.shell_mut().generation = None;
                Some(s)
            }
            other => {
                slot.socket = other;
                None
            }
        }
    }

    /// Frees the slots of removed sockets whose rows the host gives back
    /// now. True if one was freed.
    #[cold]
    #[inline(never)]
    pub(crate) fn sweep_leaving(&mut self, now: u64) -> bool {
        let _ = self.pull_reports(now);
        let mut freed = false;
        let mut at = 0;
        while at < self.slots().len() {
            if matches!(
                self.slots().get(at),
                Some(SocketStorage {
                    socket: Some(SetSocket::Tcp(s)),
                }) if s.shell().leaving
            ) && self.host.unseat(at).is_some()
                && let Some(slot) = self.slots_mut().get_mut(at)
            {
                slot.socket = None;
                freed = true;
            }
            at = at.saturating_add(1);
        }
        freed
    }

    /// Whether a removed socket's row is still in the host.
    pub(crate) fn any_leaving(&self) -> bool {
        self.slots().iter().any(|slot| {
            matches!(
                slot,
                SocketStorage {
                    socket: Some(SetSocket::Tcp(s)),
                } if s.shell().leaving
            )
        })
    }

    /// Wakes the registered wakers of every TCP socket whose state or
    /// readiness changed (`async`).
    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    pub(crate) fn wake_wakers(&mut self) {
        let at = self.at;
        let mut place = 0;
        while place < self.slots().len() {
            let registered = matches!(
                self.slots().get(place),
                Some(SocketStorage {
                    socket: Some(SetSocket::Tcp(s)),
                }) if !s.shell().leaving && (s.shell().rx_waker.is_registered() | s.shell().tx_waker.is_registered())
            );
            if registered {
                self.point(place);
                let view = self.view();
                let state = view.state();
                let (can_recv, may_recv, can_send, may_send) = (
                    view.can_recv(),
                    view.may_recv(),
                    view.can_send(),
                    view.may_send(),
                );
                let s = self.slot_mut();
                let changed = state != s.shell_mut().last_waker_state;
                s.shell_mut().last_waker_state = state;
                let error = s.shell_mut().icmp_error.is_some();
                if s.shell().rx_waker.is_registered() && (changed || can_recv || !may_recv || error)
                {
                    s.shell_mut().rx_waker.wake();
                }
                if s.shell().tx_waker.is_registered() && (changed || can_send || !may_send || error)
                {
                    s.shell_mut().tx_waker.wake();
                }
            }
            place = place.saturating_add(1);
        }
        if matches!(
            self.slots().get(at),
            Some(SocketStorage {
                socket: Some(SetSocket::Tcp(_)),
            })
        ) {
            self.at = at;
        }
    }
}

#[cfg(feature = "socket-dns")]
/// The set's storage as a slice, for code that keeps sockets of other
/// kinds in it and calls TCP sockets there (the DNS resolver's
/// connections): a TCP socket is reached through [`Slots::tcp`], as a
/// connection of the host.
pub struct Slots<'s, 'a>(pub(crate) &'s mut Member<'a>);

#[cfg(feature = "socket-dns")]
impl<'a> core::ops::Deref for Slots<'_, 'a> {
    type Target = [SocketStorage<'a>];
    fn deref(&self) -> &Self::Target {
        self.0.slots()
    }
}

#[cfg(feature = "socket-dns")]
impl core::ops::DerefMut for Slots<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0.slots_mut()
    }
}

#[cfg(feature = "socket-dns")]
impl<'a> Slots<'_, 'a> {
    /// The TCP socket in slot `at`, as the member pointed at it.
    pub(crate) fn tcp(&mut self, at: usize) -> Option<&mut Member<'a>> {
        match self.0.slots().get(at) {
            Some(SocketStorage {
                socket: Some(SetSocket::Tcp(socket)),
            }) if !socket.shell().leaving => Some(self.0.point(at)),
            _ => None,
        }
    }
}

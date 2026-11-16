//! QUIC stream halves and their shared connection flow control.
//! The lower neighbor supplies authenticated frames and delivery feedback.

extern crate alloc;

use alloc::vec::Vec;
use fictionet_core::{Piece, SM, Source, Time};

const MAX: u64 = (1u64 << 62) - 1;
const MAX_STREAMS: u64 = 1u64 << 60;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Capacity,
    Encoding,
    FlowControl,
    StreamLimit,
    StreamState,
    FinalSize,
}

/// Initial transport parameters, after validation by the connection.
pub struct Settings {
    pub server: bool,
    pub send_capacity: usize,
    pub receive_capacity: usize,
    pub peer_max_data: u64,
    pub peer_bidi_local: u64,
    pub peer_bidi_remote: u64,
    pub peer_uni: u64,
    pub peer_streams_bidi: u64,
    pub peer_streams_uni: u64,
    pub receive_max_data: u64,
    pub receive_streams_bidi: u64,
    pub receive_streams_uni: u64,
}

/// Decoded stream frames. Offsets and limits have the RFC's absolute meaning.
#[derive(Clone)]
pub enum Frame<B> {
    Stream {
        stream: u64,
        offset: u64,
        bytes: Piece<B>,
        length: usize,
        fin: bool,
    },
    ResetStream {
        stream: u64,
        error: u64,
        final_size: u64,
    },
    StopSending {
        stream: u64,
        error: u64,
    },
    MaxData {
        maximum: u64,
    },
    MaxStreamData {
        stream: u64,
        maximum: u64,
    },
    MaxStreams {
        unidirectional: bool,
        maximum: u64,
    },
    DataBlocked {
        maximum: u64,
    },
    StreamDataBlocked {
        stream: u64,
        maximum: u64,
    },
    StreamsBlocked {
        unidirectional: bool,
        maximum: u64,
    },
    Close {
        application: bool,
        error: u64,
    },
}

/// Acknowledgements and losses refer to frames actually released below.
pub enum Input<B> {
    Frame(Frame<B>),
    Acknowledged(Frame<B>),
    Lost(Frame<B>),
    Buffer(B),
    Closed,
}

pub enum Command<B> {
    Open { unidirectional: bool },
    Close { application: bool, error: u64 },
    Write { stream: u64, bytes: Piece<B> },
    Read { stream: u64, more: usize },
    Finish { stream: u64 },
    Reset { stream: u64, error: u64 },
    Stop { stream: u64, error: u64 },
    Buffer(B),
}

pub enum Event<B> {
    Opened {
        stream: u64,
        local: bool,
    },
    Writable {
        stream: u64,
        more: usize,
    },
    Data {
        stream: u64,
        bytes: B,
        length: usize,
    },
    End {
        stream: u64,
    },
    Reset {
        stream: u64,
        sending: bool,
        error: u64,
    },
    Closed {
        stream: u64,
    },
    Blocked {
        unidirectional: bool,
    },
    ConnectionClosed {
        error: Option<Error>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SendState {
    Disabled,
    Ready,
    Send,
    DataSent,
    DataReceived,
    ResetSent,
    ResetReceived,
}

#[derive(Clone, Copy)]
enum SendSignal {
    Data,
    Finish,
    Acknowledge,
    Reset,
    AcknowledgeReset,
}

fn transition(state: SendState, signal: SendSignal) -> SendState {
    match (state, signal) {
        (SendState::Ready, SendSignal::Data) => SendState::Send,
        (SendState::Ready | SendState::Send, SendSignal::Finish) => SendState::DataSent,
        (SendState::DataSent, SendSignal::Acknowledge) => SendState::DataReceived,
        (SendState::Ready | SendState::Send | SendState::DataSent, SendSignal::Reset) => {
            SendState::ResetSent
        }
        (SendState::ResetSent, SendSignal::AcknowledgeReset) => SendState::ResetReceived,
        _ => state,
    }
}

fn writable(state: SendState) -> bool {
    matches!(state, SendState::Ready | SendState::Send)
}

fn send_terminal(state: SendState) -> bool {
    matches!(
        state,
        SendState::Disabled | SendState::DataReceived | SendState::ResetReceived
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReceiveState {
    Disabled,
    Receive,
    SizeKnown,
    DataReceived,
    DataRead,
    ResetReceived,
    ResetRead,
}

fn receive_terminal(state: ReceiveState) -> bool {
    matches!(
        state,
        ReceiveState::Disabled | ReceiveState::DataRead | ReceiveState::ResetRead
    )
}

/// The same gate reserves both stream and connection credit before granting it.
fn allowance(
    capacity: u64,
    held: u64,
    stream_limit: u64,
    stream_used: u64,
    connection_limit: u64,
    connection_used: u64,
) -> u64 {
    capacity
        .saturating_sub(held)
        .min(stream_limit.saturating_sub(stream_used))
        .min(connection_limit.saturating_sub(connection_used))
}

#[derive(Clone, Copy)]
struct Byte {
    value: u8,
    present: bool,
    sent: bool,
    acked: bool,
}

fn storage(capacity: usize) -> Result<Vec<Byte>, Error> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(capacity).or(Err(Error::Capacity))?;
    bytes.resize(
        capacity,
        Byte {
            value: 0,
            present: false,
            sent: false,
            acked: false,
        },
    );
    Ok(bytes)
}

fn position(offset: u64, capacity: usize) -> Result<usize, Error> {
    let capacity = u64::try_from(capacity).or(Err(Error::Capacity))?;
    usize::try_from(offset.checked_rem(capacity).ok_or(Error::Capacity)?).or(Err(Error::Capacity))
}

struct Slot {
    result: Result<(), Error>,
    id: u64,
    local: bool,
    opened: bool,
    closed: bool,
    send: SendState,
    receive: ReceiveState,
    tx: Vec<Byte>,
    rx: Vec<Byte>,
    written: u64,
    emitted: u64,
    acknowledged: u64,
    credit: u64,
    peer_limit: u64,
    finishing: bool,
    fin_pending: bool,
    fin_acked: bool,
    reset_pending: bool,
    reset_event: bool,
    send_error: u64,
    read: u64,
    received: u64,
    high: u64,
    final_size: Option<u64>,
    read_credit: usize,
    receive_limit: u64,
    receive_maximum: u64,
    limit_pending: bool,
    stop_pending: bool,
    stopped: bool,
    receive_error: u64,
}

impl Slot {
    fn discard(&mut self) -> u64 {
        let released = self.high.saturating_sub(self.read);
        self.read = self.high;
        self.receive = ReceiveState::DataRead;
        self.rx.clear();
        released
    }

    fn release(&mut self) -> Result<bool, Error> {
        let pos = position(self.acknowledged, self.tx.len())?;
        let byte = match self.tx.get_mut(pos) {
            Some(byte) => byte,
            None => return Err(Error::Capacity),
        };
        if byte.acked {
            byte.present = false;
            self.acknowledged = self.acknowledged.saturating_add(1);
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn pending(&self, offset: u64) -> Result<bool, Error> {
        let pos = position(offset, self.tx.len())?;
        let byte = *self.tx.get(pos).ok_or(Error::Capacity)?;
        Ok(!byte.sent && !byte.acked)
    }

    fn transmit<B: AsMut<[u8]>>(
        &mut self,
        offset: u64,
        buffer: &mut B,
        at: usize,
    ) -> Result<bool, Error> {
        let pos = position(offset, self.tx.len())?;
        let byte = match self.tx.get_mut(pos) {
            Some(byte) => byte,
            None => return Err(Error::Capacity),
        };
        if byte.sent || byte.acked {
            Ok(false)
        } else {
            match buffer.as_mut().get_mut(at) {
                Some(target) => *target = byte.value,
                None => return Err(Error::Capacity),
            }
            byte.sent = true;
            Ok(true)
        }
    }

    fn deliver<B: AsMut<[u8]>>(&mut self, buffer: &mut B, at: usize) -> Result<bool, Error> {
        let pos = position(self.read, self.rx.len())?;
        let byte = match self.rx.get_mut(pos) {
            Some(byte) => byte,
            None => return Err(Error::Capacity),
        };
        if byte.present {
            match buffer.as_mut().get_mut(at) {
                Some(target) => *target = byte.value,
                None => return Err(Error::Capacity),
            }
            byte.present = false;
            self.read = self.read.saturating_add(1);
            Ok(true)
        } else {
            Ok(false)
        }
    }
}

/// One connection's table. Stream names and retired metadata persist for its life.
pub struct Streams<B> {
    settings: Settings,
    slots: Vec<Slot>,
    next_bidi: u64,
    next_uni: u64,
    peer_bidi: u64,
    peer_uni: u64,
    claimed: u64,
    receive_used: u64,
    receive_limit: u64,
    receive_maximum: u64,
    max_data_pending: bool,
    wire_buffer: Option<B>,
    read_buffer: Option<B>,
    wire_cursor: usize,
    event_cursor: usize,
    blocked_bidi: bool,
    blocked_uni: bool,
    error: Option<Error>,
    closed: bool,
    close_pending: bool,
    close_application: bool,
    close_code: u64,
    close_event: bool,
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Streams<B> {
    pub fn new(settings: Settings) -> Result<Self, Error> {
        let capacity = u64::try_from(settings.receive_capacity).or(Err(Error::Capacity))?;
        if settings.send_capacity == 0
            || capacity == 0
            || capacity > MAX
            || u64::try_from(settings.send_capacity).or(Err(Error::Capacity))? > MAX
            || settings.peer_max_data > MAX
            || settings.receive_max_data > MAX
            || settings.peer_bidi_local > MAX
            || settings.peer_bidi_remote > MAX
            || settings.peer_uni > MAX
            || settings.peer_streams_bidi > MAX_STREAMS
            || settings.peer_streams_uni > MAX_STREAMS
            || settings.receive_streams_bidi > MAX_STREAMS
            || settings.receive_streams_uni > MAX_STREAMS
        {
            return Err(Error::Encoding);
        }
        let receive_limit = settings.receive_max_data;
        Ok(Self {
            settings,
            slots: Vec::new(),
            next_bidi: 0,
            next_uni: 0,
            peer_bidi: 0,
            peer_uni: 0,
            claimed: 0,
            receive_used: 0,
            receive_limit,
            receive_maximum: receive_limit,
            max_data_pending: false,
            wire_buffer: None,
            read_buffer: None,
            wire_cursor: 0,
            event_cursor: 0,
            blocked_bidi: false,
            blocked_uni: false,
            error: None,
            closed: false,
            close_pending: false,
            close_application: false,
            close_code: 0,
            close_event: false,
        })
    }

    fn fail(&mut self, error: Error) {
        if !self.closed {
            self.close_code = match error {
                Error::FlowControl => 3,
                Error::StreamLimit => 4,
                Error::StreamState => 5,
                Error::FinalSize => 6,
                Error::Encoding => 7,
                Error::Capacity => 1,
            };
            self.error = Some(error);
            self.closed = true;
            self.close_pending = true;
            self.close_event = true;
        }
    }

    fn find(&self, id: u64) -> Option<usize> {
        let mut found = None;
        let mut at = 0;
        while at < self.slots.len() {
            if let Some(slot) = self.slots.get(at) {
                let name = slot.id;
                if name == id {
                    found = Some(at);
                }
            }
            at = at.saturating_add(1);
        }
        found
    }

    fn create(&mut self, id: u64, local: bool) -> Result<(), Error> {
        let uni = id & 2 != 0;
        let send = if uni && !local {
            SendState::Disabled
        } else {
            SendState::Ready
        };
        let receive = if uni && local {
            ReceiveState::Disabled
        } else {
            ReceiveState::Receive
        };
        let peer_limit = if uni {
            self.settings.peer_uni
        } else if local {
            self.settings.peer_bidi_remote
        } else {
            self.settings.peer_bidi_local
        };
        self.slots.try_reserve(1).or(Err(Error::Capacity))?;
        self.slots.push(Slot {
            result: Ok(()),
            id,
            local,
            opened: false,
            closed: false,
            send,
            receive,
            tx: storage(if send == SendState::Disabled {
                0
            } else {
                self.settings.send_capacity
            })?,
            rx: storage(if receive == ReceiveState::Disabled {
                0
            } else {
                self.settings.receive_capacity
            })?,
            written: 0,
            emitted: 0,
            acknowledged: 0,
            credit: 0,
            peer_limit,
            finishing: false,
            fin_pending: false,
            fin_acked: false,
            reset_pending: false,
            reset_event: false,
            send_error: 0,
            read: 0,
            received: 0,
            high: 0,
            final_size: None,
            read_credit: 0,
            receive_limit: u64::try_from(self.settings.receive_capacity)
                .or(Err(Error::Capacity))?,
            receive_maximum: u64::try_from(self.settings.receive_capacity)
                .or(Err(Error::Capacity))?,
            limit_pending: false,
            stop_pending: false,
            stopped: false,
            receive_error: 0,
        });
        Ok(())
    }

    fn open(&mut self, uni: bool) -> Result<(), Error> {
        let count = if uni { self.next_uni } else { self.next_bidi };
        let limit = if uni {
            self.settings.peer_streams_uni
        } else {
            self.settings.peer_streams_bidi
        };
        if count >= limit || count >= MAX_STREAMS {
            if uni {
                self.blocked_uni = true;
            } else {
                self.blocked_bidi = true;
            }
        } else {
            let kind = u64::from(self.settings.server) + if uni { 2 } else { 0 };
            let base = count.checked_mul(4).ok_or(Error::Encoding)?;
            let id = base.checked_add(kind).ok_or(Error::Encoding)?;
            self.create(id, true)?;
            if uni {
                self.next_uni = count.saturating_add(1);
            } else {
                self.next_bidi = count.saturating_add(1);
            }
        }
        Ok(())
    }

    fn peer_slot(&mut self, id: u64, sending: bool) -> Result<usize, Error> {
        if id > MAX {
            return Err(Error::Encoding);
        }
        let local = (id & 1 != 0) == self.settings.server;
        let uni = id & 2 != 0;
        if uni && local != sending {
            return Err(Error::StreamState);
        }
        if let Some(at) = self.find(id) {
            return Ok(at);
        }
        if local {
            return Err(Error::StreamState);
        }
        let limit = if uni {
            self.settings.receive_streams_uni
        } else {
            self.settings.receive_streams_bidi
        };
        let count = id / 4;
        if count >= limit {
            return Err(Error::StreamLimit);
        }
        let mut next = if uni { self.peer_uni } else { self.peer_bidi };
        let mut result = Ok(());
        while next <= count && result.is_ok() {
            let kind = u64::from(!self.settings.server) + if uni { 2 } else { 0 };
            match next.checked_mul(4) {
                Some(base) => match base.checked_add(kind) {
                    Some(name) => result = self.create(name, false),
                    None => result = Err(Error::Encoding),
                },
                None => result = Err(Error::Encoding),
            }
            next = next.saturating_add(1);
        }
        result?;
        if uni {
            self.peer_uni = next;
        } else {
            self.peer_bidi = next;
        }
        self.find(id).ok_or(Error::StreamState)
    }

    fn reset(&mut self, at: usize, error: u64) -> Result<(), Error> {
        let slot = match self.slots.get_mut(at) {
            Some(slot) => slot,
            None => return Err(Error::StreamState),
        };
        if matches!(
            slot.send,
            SendState::Ready | SendState::Send | SendState::DataSent
        ) {
            let refund = slot
                .credit
                .checked_add(slot.written.saturating_sub(slot.emitted))
                .ok_or(Error::Capacity)?;
            self.claimed = self.claimed.checked_sub(refund).ok_or(Error::FlowControl)?;
            slot.credit = 0;
            slot.written = slot.emitted;
            slot.send = transition(slot.send, SendSignal::Reset);
            slot.send_error = error.min(MAX);
            slot.reset_pending = true;
            slot.reset_event = true;
            slot.tx.clear();
        }
        Ok(())
    }

    fn command(&mut self, command: Command<B>) -> Result<(), Error> {
        if self.closed {
            return Ok(());
        }
        match command {
            Command::Close { application, error } => {
                if error > MAX {
                    return Err(Error::Encoding);
                }
                self.closed = true;
                self.close_event = true;
                self.close_pending = true;
                self.close_application = application;
                self.close_code = error;
            }
            Command::Open { unidirectional } => self.open(unidirectional)?,
            Command::Buffer(bytes) => {
                if self.read_buffer.is_none() {
                    self.read_buffer = Some(bytes);
                }
            }
            Command::Write { stream, bytes } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if writable(slot.send) && !slot.finishing {
                        let length = u64::try_from(bytes.len()).or(Err(Error::Capacity))?;
                        if length > slot.credit {
                            self.reset(at, 0)?;
                        } else {
                            slot.step(Time(0), &mut Piece::new(bytes.as_ref()));
                            slot.result?;
                            slot.credit =
                                slot.credit.checked_sub(length).ok_or(Error::FlowControl)?;
                        }
                    }
                }
            }
            Command::Read { stream, more } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if !receive_terminal(slot.receive) {
                        slot.read_credit = slot.read_credit.saturating_add(more);
                    }
                }
            }
            Command::Finish { stream } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if writable(slot.send) && !slot.finishing {
                        self.claimed = self
                            .claimed
                            .checked_sub(slot.credit)
                            .ok_or(Error::FlowControl)?;
                        slot.credit = 0;
                        slot.finishing = true;
                        slot.fin_pending = true;
                    }
                }
            }
            Command::Reset { stream, error } => {
                if let Some(at) = self.find(stream) {
                    self.reset(at, error)?;
                }
            }
            Command::Stop { stream, error } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if matches!(
                        slot.receive,
                        ReceiveState::Receive | ReceiveState::SizeKnown
                    ) {
                        slot.stopped = true;
                        slot.stop_pending = true;
                        slot.receive_error = error.min(MAX);
                    } else if slot.receive == ReceiveState::DataReceived {
                        slot.stopped = true;
                        self.receive_maximum =
                            self.receive_maximum.saturating_add(slot.discard()).min(MAX);
                        self.max_data_pending = true;
                    }
                }
            }
        }
        Ok(())
    }

    fn receive(
        &mut self,
        id: u64,
        offset: u64,
        bytes: Piece<B>,
        length: usize,
        fin: bool,
    ) -> Result<(), Error> {
        let at = self.peer_slot(id, false)?;
        let slot = match self.slots.get_mut(at) {
            Some(slot) => slot,
            None => return Err(Error::StreamState),
        };
        let data = bytes.as_ref().get(..length).ok_or(Error::Encoding)?;
        let end = offset
            .checked_add(u64::try_from(length).or(Err(Error::Encoding))?)
            .ok_or(Error::Encoding)?;
        if end > MAX {
            return Err(Error::Encoding);
        }
        if let Some(final_size) = slot.final_size {
            if end > final_size || (fin && end != final_size) {
                return Err(Error::FinalSize);
            }
        }
        if fin && end < slot.high {
            return Err(Error::FinalSize);
        }
        let increase = end.saturating_sub(slot.high);
        let used = self
            .receive_used
            .checked_add(increase)
            .ok_or(Error::FlowControl)?;
        if end > slot.receive_limit || used > self.receive_limit {
            return Err(Error::FlowControl);
        }
        slot.high = slot.high.max(end);
        self.receive_used = used;
        if fin {
            slot.final_size = Some(end);
        }
        if !matches!(
            slot.receive,
            ReceiveState::ResetReceived | ReceiveState::ResetRead | ReceiveState::DataRead
        ) {
            let mut current = offset;
            let mut result = Ok(());
            for byte in data {
                if result.is_ok() {
                    slot.step(
                        Time(0),
                        &mut fictionet_core::FromIter(core::iter::once((current, *byte))),
                    );
                    result = slot.result;
                }
                current = current.saturating_add(1);
            }
            result?;
            if fin && slot.receive == ReceiveState::Receive {
                slot.receive = ReceiveState::SizeKnown;
            }
            if let Some(final_size) = slot.final_size {
                if slot.received == final_size {
                    slot.receive = ReceiveState::DataReceived;
                    slot.stop_pending = false;
                    if slot.stopped {
                        self.receive_maximum =
                            self.receive_maximum.saturating_add(slot.discard()).min(MAX);
                        self.max_data_pending = true;
                    }
                }
            }
        }
        Ok(())
    }

    fn frame(&mut self, frame: Frame<B>) -> Result<(), Error> {
        match frame {
            Frame::Stream {
                stream,
                offset,
                bytes,
                length,
                fin,
            } => self.receive(stream, offset, bytes, length, fin)?,
            Frame::ResetStream {
                stream,
                error,
                final_size,
            } => {
                if error > MAX {
                    return Err(Error::Encoding);
                }
                // RESET_STREAM has no payload; final size is still charged.
                let at = self.peer_slot(stream, false)?;
                let slot = match self.slots.get_mut(at) {
                    Some(slot) => slot,
                    None => return Err(Error::StreamState),
                };
                if final_size > MAX {
                    return Err(Error::Encoding);
                }
                if let Some(size) = slot.final_size {
                    if size != final_size {
                        return Err(Error::FinalSize);
                    }
                }
                if final_size < slot.high {
                    return Err(Error::FinalSize);
                }
                let used = self
                    .receive_used
                    .checked_add(final_size.saturating_sub(slot.high))
                    .ok_or(Error::FlowControl)?;
                if final_size > slot.receive_limit || used > self.receive_limit {
                    return Err(Error::FlowControl);
                }
                self.receive_used = used;
                slot.high = final_size;
                slot.final_size = Some(final_size);
                if !matches!(
                    slot.receive,
                    ReceiveState::DataRead | ReceiveState::ResetRead | ReceiveState::ResetReceived
                ) {
                    slot.receive = ReceiveState::ResetReceived;
                    slot.receive_error = error;
                    slot.rx.clear();
                    slot.stop_pending = false;
                    self.receive_maximum = self
                        .receive_maximum
                        .saturating_add(final_size.saturating_sub(slot.read))
                        .min(MAX);
                    slot.read = final_size;
                    self.max_data_pending = true;
                }
            }
            Frame::StopSending { stream, error } => {
                if error > MAX {
                    return Err(Error::Encoding);
                }
                let at = self.peer_slot(stream, true)?;
                self.reset(at, error)?;
            }
            Frame::MaxData { maximum } => {
                if maximum > MAX {
                    return Err(Error::Encoding);
                }
                self.settings.peer_max_data = self.settings.peer_max_data.max(maximum);
            }
            Frame::MaxStreamData { stream, maximum } => {
                if maximum > MAX {
                    return Err(Error::Encoding);
                }
                let at = self.peer_slot(stream, true)?;
                let slot = match self.slots.get_mut(at) {
                    Some(slot) => slot,
                    None => return Err(Error::StreamState),
                };
                slot.peer_limit = slot.peer_limit.max(maximum);
            }
            Frame::MaxStreams {
                unidirectional,
                maximum,
            } => {
                if maximum > MAX_STREAMS {
                    return Err(Error::Encoding);
                }
                if unidirectional {
                    self.settings.peer_streams_uni = self.settings.peer_streams_uni.max(maximum);
                } else {
                    self.settings.peer_streams_bidi = self.settings.peer_streams_bidi.max(maximum);
                }
            }
            Frame::StreamDataBlocked { stream, maximum } => {
                if maximum > MAX {
                    return Err(Error::Encoding);
                }
                self.peer_slot(stream, false)?;
            }
            Frame::DataBlocked { maximum } => {
                if maximum > MAX {
                    return Err(Error::Encoding);
                }
            }
            Frame::StreamsBlocked { maximum, .. } => {
                if maximum > MAX_STREAMS {
                    return Err(Error::Encoding);
                }
            }
            Frame::Close { .. } => {
                self.closed = true;
                self.close_event = true;
            }
        }
        Ok(())
    }

    fn feedback(&mut self, frame: Frame<B>, acknowledged: bool) -> Result<(), Error> {
        match frame {
            Frame::Stream {
                stream,
                offset,
                length,
                fin,
                ..
            } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if matches!(slot.send, SendState::Send | SendState::DataSent) {
                        let length = u64::try_from(length).or(Err(Error::Encoding))?;
                        let end = offset.checked_add(length).ok_or(Error::Encoding)?;
                        if end > slot.emitted {
                            return Err(Error::StreamState);
                        }
                        let mut current = offset.max(slot.acknowledged);
                        let mut result = Ok(());
                        while current < end && result.is_ok() {
                            slot.step(
                                Time(0),
                                &mut fictionet_core::FromIter(core::iter::once((
                                    current,
                                    acknowledged,
                                ))),
                            );
                            result = slot.result;
                            current = current.saturating_add(1);
                        }
                        result?;
                        if fin && end == slot.written && slot.send == SendState::DataSent {
                            if acknowledged {
                                slot.fin_acked = true;
                            } else if !slot.fin_acked {
                                slot.fin_pending = true;
                            }
                        }
                        let mut running = true;
                        while running && slot.acknowledged < slot.written && result.is_ok() {
                            match slot.release() {
                                Ok(more) => running = more,
                                Err(error) => result = Err(error),
                            }
                        }
                        result?;
                        if slot.fin_acked && slot.acknowledged == slot.written {
                            slot.send = transition(slot.send, SendSignal::Acknowledge);
                            slot.tx.clear();
                        }
                    }
                }
            }
            Frame::ResetStream {
                stream, final_size, ..
            } => {
                if let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if slot.send == SendState::ResetSent && final_size == slot.emitted {
                        if acknowledged {
                            slot.send = transition(slot.send, SendSignal::AcknowledgeReset);
                            slot.reset_pending = false;
                        } else {
                            slot.reset_pending = true;
                        }
                    }
                }
            }
            Frame::MaxData { .. } => {
                if !acknowledged {
                    self.max_data_pending = true;
                }
            }
            Frame::MaxStreamData { stream, .. } => {
                if !acknowledged && let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if slot.receive == ReceiveState::Receive {
                        slot.limit_pending = true;
                    }
                }
            }
            Frame::StopSending { stream, .. } => {
                if !acknowledged && let Some(at) = self.find(stream) {
                    let slot = match self.slots.get_mut(at) {
                        Some(slot) => slot,
                        None => return Err(Error::StreamState),
                    };
                    if matches!(
                        slot.receive,
                        ReceiveState::Receive | ReceiveState::SizeKnown
                    ) {
                        slot.stop_pending = true;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn wire(&mut self, at: usize) -> Result<Option<Frame<B>>, Error> {
        let slot = match self.slots.get_mut(at) {
            Some(slot) => slot,
            None => return Err(Error::StreamState),
        };
        let id = slot.id;
        if slot.reset_pending {
            slot.reset_pending = false;
            return Ok(Some(Frame::ResetStream {
                stream: id,
                error: slot.send_error,
                final_size: slot.emitted,
            }));
        }
        if slot.stop_pending {
            slot.stop_pending = false;
            return Ok(Some(Frame::StopSending {
                stream: id,
                error: slot.receive_error,
            }));
        }
        if slot.limit_pending && slot.receive == ReceiveState::Receive {
            slot.limit_pending = false;
            slot.receive_limit = slot.receive_maximum;
            return Ok(Some(Frame::MaxStreamData {
                stream: id,
                maximum: slot.receive_limit,
            }));
        }
        if !matches!(
            slot.send,
            SendState::Ready | SendState::Send | SendState::DataSent
        ) {
            return Ok(None);
        }
        let mut offset = slot.acknowledged;
        let mut found = false;
        let mut result = Ok(());
        while offset < slot.written && !found && result.is_ok() {
            match slot.pending(offset) {
                Ok(pending) => {
                    found = pending;
                    if !found {
                        offset = offset.saturating_add(1);
                    }
                }
                Err(error) => result = Err(error),
            }
        }
        result?;
        if found {
            if let Some(buffer) = self.wire_buffer.as_mut() {
                let mut length = 0usize;
                let mut current = offset;
                let mut running = true;
                while running
                    && current < slot.written
                    && length < buffer.as_ref().iter().len().min(1000)
                    && result.is_ok()
                {
                    match slot.transmit(current, buffer, length) {
                        Ok(more) => {
                            running = more;
                            if more {
                                current = current.saturating_add(1);
                                length = length.saturating_add(1);
                            }
                        }
                        Err(error) => result = Err(error),
                    }
                }
                result?;
                if length > 0 {
                    slot.emitted = slot.emitted.max(current);
                    slot.send = transition(slot.send, SendSignal::Data);
                    let fin = slot.finishing && current == slot.written;
                    if fin {
                        slot.send = transition(slot.send, SendSignal::Finish);
                        slot.fin_pending = false;
                    }
                    let bytes = self.wire_buffer.take().ok_or(Error::Capacity)?;
                    return Ok(Some(Frame::Stream {
                        stream: id,
                        offset,
                        bytes: Piece::new(bytes),
                        length,
                        fin,
                    }));
                }
            }
        } else if slot.finishing && slot.fin_pending {
            if let Some(buffer) = self.wire_buffer.take() {
                slot.send = transition(slot.send, SendSignal::Finish);
                slot.fin_pending = false;
                return Ok(Some(Frame::Stream {
                    stream: id,
                    offset: slot.written,
                    bytes: Piece::new(buffer),
                    length: 0,
                    fin: true,
                }));
            }
        }
        Ok(None)
    }

    fn event(&mut self, at: usize) -> Result<Option<Event<B>>, Error> {
        let slot = match self.slots.get_mut(at) {
            Some(slot) => slot,
            None => return Err(Error::StreamState),
        };
        let id = slot.id;
        if !slot.opened {
            slot.opened = true;
            return Ok(Some(Event::Opened {
                stream: id,
                local: slot.local,
            }));
        }
        if slot.reset_event {
            slot.reset_event = false;
            return Ok(Some(Event::Reset {
                stream: id,
                sending: true,
                error: slot.send_error,
            }));
        }
        if slot.receive == ReceiveState::ResetReceived {
            slot.receive = ReceiveState::ResetRead;
            return Ok(Some(Event::Reset {
                stream: id,
                sending: false,
                error: slot.receive_error,
            }));
        }
        if slot.receive == ReceiveState::DataReceived && slot.read == slot.high {
            slot.receive = ReceiveState::DataRead;
            slot.rx.clear();
            return Ok(Some(Event::End { stream: id }));
        }
        if send_terminal(slot.send) && receive_terminal(slot.receive) && !slot.closed {
            slot.closed = true;
            return Ok(Some(Event::Closed { stream: id }));
        }
        if !slot.stopped
            && matches!(
                slot.receive,
                ReceiveState::Receive | ReceiveState::SizeKnown | ReceiveState::DataReceived
            )
            && slot.read_credit > 0
            && slot.read < slot.high
        {
            if let Some(buffer) = self.read_buffer.as_mut() {
                let mut length = 0usize;
                let mut running = true;
                let mut result = Ok(());
                while running
                    && length < buffer.as_ref().iter().len()
                    && length < slot.read_credit
                    && slot.read < slot.high
                    && result.is_ok()
                {
                    match slot.deliver(buffer, length) {
                        Ok(more) => {
                            running = more;
                            if more {
                                length = length.saturating_add(1);
                            }
                        }
                        Err(error) => result = Err(error),
                    }
                }
                result?;
                if length > 0 {
                    slot.read_credit = slot
                        .read_credit
                        .checked_sub(length)
                        .ok_or(Error::Capacity)?;
                    let more = u64::try_from(length).or(Err(Error::Capacity))?;
                    self.receive_maximum = self.receive_maximum.saturating_add(more).min(MAX);
                    self.max_data_pending = true;
                    if slot.receive == ReceiveState::Receive {
                        slot.receive_maximum = slot.receive_maximum.saturating_add(more).min(MAX);
                        slot.limit_pending = true;
                    }
                    let bytes = self.read_buffer.take().ok_or(Error::Capacity)?;
                    return Ok(Some(Event::Data {
                        stream: id,
                        bytes,
                        length,
                    }));
                }
            }
        }
        if writable(slot.send) && !slot.finishing {
            let stream_used = slot
                .written
                .checked_add(slot.credit)
                .ok_or(Error::FlowControl)?;
            let held = stream_used
                .checked_sub(slot.acknowledged)
                .ok_or(Error::FlowControl)?;
            let grant = allowance(
                u64::try_from(slot.tx.len()).or(Err(Error::Capacity))?,
                held,
                slot.peer_limit,
                stream_used,
                self.settings.peer_max_data,
                self.claimed,
            );
            if grant > 0 {
                slot.credit = slot.credit.checked_add(grant).ok_or(Error::FlowControl)?;
                self.claimed = self.claimed.checked_add(grant).ok_or(Error::FlowControl)?;
                return Ok(Some(Event::Writable {
                    stream: id,
                    more: usize::try_from(grant).or(Err(Error::Capacity))?,
                }));
            }
        }
        Ok(None)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> SM<Command<B>> for Streams<B> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut running = true;
        let mut did = false;
        while running {
            match inputs.next() {
                Some(command) => {
                    did = true;
                    if let Err(error) = self.command(command) {
                        self.fail(error);
                    }
                }
                None => running = false,
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> SM<Input<B>> for Streams<B> {
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut running = true;
        let mut did = false;
        while running {
            match inputs.next() {
                Some(input) => {
                    did = true;
                    if !self.closed {
                        let result = match input {
                            Input::Frame(frame) => self.frame(frame),
                            Input::Acknowledged(frame) => self.feedback(frame, true),
                            Input::Lost(frame) => self.feedback(frame, false),
                            Input::Buffer(bytes) => {
                                if self.wire_buffer.is_none() {
                                    self.wire_buffer = Some(bytes);
                                }
                                Ok(())
                            }
                            Input::Closed => {
                                self.closed = true;
                                self.close_event = true;
                                Ok(())
                            }
                        };
                        if let Err(error) = result {
                            self.fail(error);
                        }
                    }
                }
                None => running = false,
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Source<Frame<B>> for Streams<B> {
    fn next(&mut self) -> Option<Frame<B>> {
        if self.close_pending {
            self.close_pending = false;
            return Some(Frame::Close {
                application: self.close_application,
                error: self.close_code,
            });
        }
        if self.closed {
            return None;
        }
        if self.max_data_pending {
            self.max_data_pending = false;
            self.receive_limit = self.receive_maximum;
            return Some(Frame::MaxData {
                maximum: self.receive_limit,
            });
        }
        let mut left = self.slots.len();
        let mut output = None;
        while left > 0 && output.is_none() {
            if self.wire_cursor >= self.slots.len() {
                self.wire_cursor = 0;
            }
            match self.wire(self.wire_cursor) {
                Ok(frame) => output = frame,
                Err(error) => self.fail(error),
            }
            self.wire_cursor = self.wire_cursor.saturating_add(1);
            left = left.saturating_sub(1);
            if self.closed {
                left = 0;
            }
        }
        output
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>> Source<Event<B>> for Streams<B> {
    fn next(&mut self) -> Option<Event<B>> {
        if self.close_event {
            self.close_event = false;
            return Some(Event::ConnectionClosed { error: self.error });
        }
        if self.closed {
            return None;
        }
        if self.blocked_bidi {
            self.blocked_bidi = false;
            return Some(Event::Blocked {
                unidirectional: false,
            });
        }
        if self.blocked_uni {
            self.blocked_uni = false;
            return Some(Event::Blocked {
                unidirectional: true,
            });
        }
        let mut left = self.slots.len();
        let mut output = None;
        while left > 0 && output.is_none() {
            if self.event_cursor >= self.slots.len() {
                self.event_cursor = 0;
            }
            match self.event(self.event_cursor) {
                Ok(event) => output = event,
                Err(error) => self.fail(error),
            }
            self.event_cursor = self.event_cursor.saturating_add(1);
            left = left.saturating_sub(1);
            if self.closed {
                left = 0;
            }
        }
        output
    }
}

impl SM<u8> for Slot {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(value) = inputs.next() else {
                break;
            };
            self.result = (|| {
                let pos = position(self.written, self.tx.len())?;
                let target = match self.tx.get_mut(pos) {
                    Some(byte) => byte,
                    None => return Err(Error::Capacity),
                };
                *target = Byte {
                    value,
                    present: true,
                    sent: false,
                    acked: false,
                };
                self.written = self.written.checked_add(1).ok_or(Error::Encoding)?;
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl SM<(u64, u8)> for Slot {
    fn step<I: Source<(u64, u8)>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some((offset, value)) = inputs.next() else {
                break;
            };
            self.result = (|| {
                if offset >= self.read {
                    let pos = position(offset, self.rx.len())?;
                    let target = match self.rx.get_mut(pos) {
                        Some(byte) => byte,
                        None => return Err(Error::Capacity),
                    };
                    if !target.present {
                        target.present = true;
                        target.value = value;
                        self.received = self.received.checked_add(1).ok_or(Error::Encoding)?;
                    }
                }
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl SM<(u64, bool)> for Slot {
    fn step<I: Source<(u64, bool)>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some((offset, acknowledged)) = inputs.next() else {
                break;
            };
            self.result = (|| {
                let pos = position(offset, self.tx.len())?;
                let byte = match self.tx.get_mut(pos) {
                    Some(byte) => byte,
                    None => return Err(Error::Capacity),
                };
                if acknowledged {
                    byte.acked = true;
                } else if !byte.acked {
                    byte.sent = false;
                }
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

#[cfg(test)]
#[path = "quic-streams/tests.rs"]
mod tests;

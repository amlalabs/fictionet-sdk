use super::*;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::{Emit, Parse};

pub(super) fn contains_algorithm(list: &[u8], name: &[u8]) -> bool {
    let mut start = 0usize;
    let mut at = 0usize;
    let mut found = false;
    while at < list.len() && !found {
        if list.get(at) == Some(&b',') {
            found = list.get(start..at) == Some(name);
            start = at.saturating_add(1);
        }
        at = at.saturating_add(1);
    }
    found || list.get(start..) == Some(name)
}

pub(super) fn first_algorithm(list: &[u8], name: &[u8]) -> bool {
    !name.contains(&b',')
        && list.starts_with(name)
        && (list.len() == name.len() || list.get(name.len()) == Some(&b','))
}

pub(super) fn read<L: Layout<'static, Error = wire::Error>>(
    now: Time,
    bytes: &[u8],
) -> Result<L::Value, Error>
where
    L::Parser: Parse<Error = wire::Error>,
{
    let mut parser = L::parser();
    let mut piece = Piece::new(bytes);
    parser.step(now, &mut piece);
    parser.end()?;
    let found = parser.next().ok_or(Error::Limit)??;
    if !piece.is_empty() {
        Err(Error::State)
    } else {
        Ok(found.found())
    }
}

pub(super) fn emit<'a, L: Layout<'a, Error = wire::Error>>(
    out: &mut [u8],
    value: &L::Value,
    bytes: &'a [u8],
) -> Result<usize, Error> {
    let mut emitter = L::emitter(value, bytes)?;
    let (used, done) = emitter.emit(out);
    if done { Ok(used) } else { Err(Error::Limit) }
}

pub(super) fn put(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Error> {
    let end = at.checked_add(bytes.len()).ok_or(Error::Limit)?;
    out.get_mut(at..end)
        .ok_or(Error::Limit)?
        .copy_from_slice(bytes);
    Ok(end)
}

pub(super) fn string(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Error> {
    let length = u32::try_from(bytes.len()).map_err(|_| Error::Limit)?;
    let at = put(out, at, &length.to_be_bytes())?;
    put(out, at, bytes)
}

impl<K, S, H, A, R, const N: usize> Server<K, S, H, A, R, N>
where
    K: KeyExchange<Answer = [u8; 32], Shared = [u8; 32]>,
    S: Sign,
    H: Hash<Out = [u8; 32]>,
    A: Aead,
    R: Random,
{
    pub(super) fn encode<'a, L: Layout<'a, Error = wire::Error>>(
        &mut self,
        value: &L::Value,
        bytes: &'a [u8],
    ) -> Result<(), Error> {
        let size = emit::<L>(self.tx.get_mut(5..).ok_or(Error::Limit)?, value, bytes)?;
        self.seal(size)
    }

    /// Frames and protects the payload of this size already in the buffer.
    fn seal(&mut self, size: usize) -> Result<(), Error> {
        if size == 0 || size > wire::MAX_PAYLOAD {
            return Err(Error::Limit);
        }
        let encrypted = matches!(self.outgoing, Protection::Encrypted { .. });
        let block = if encrypted { 16usize } else { 8usize };
        let overhead = if encrypted { 1usize } else { 5usize };
        let content = size.checked_add(overhead).ok_or(Error::Limit)?;
        let mut padding = block.checked_sub(content % block).ok_or(Error::Limit)?;
        if padding < 4 {
            padding = padding.checked_add(block).ok_or(Error::Limit)?;
        }
        let length = size
            .checked_add(padding)
            .ok_or(Error::Limit)?
            .checked_add(1)
            .ok_or(Error::Limit)?;
        let end = length.checked_add(4).ok_or(Error::Limit)?;
        let pad_at = size.checked_add(5).ok_or(Error::Limit)?;
        self.random
            .fill(self.tx.get_mut(pad_at..end).ok_or(Error::Limit)?);
        put(
            &mut self.tx,
            0,
            &u32::try_from(length)
                .map_err(|_| Error::Limit)?
                .to_be_bytes(),
        )?;
        *self.tx.get_mut(4).ok_or(Error::Limit)? =
            u8::try_from(padding).map_err(|_| Error::Limit)?;
        match &mut self.outgoing {
            Protection::Clear => self.written = end,
            Protection::Encrypted { cipher, iv } => {
                let aad: [u8; 4] = self
                    .tx
                    .get(..4)
                    .ok_or(Error::Limit)?
                    .try_into()
                    .map_err(|_| Error::Limit)?;
                let mut tag = [0; 16];
                cipher.seal(
                    iv,
                    &aad,
                    self.tx.get_mut(4..end).ok_or(Error::Limit)?,
                    &mut tag,
                )?;
                self.written = put(&mut self.tx, end, &tag)?;
                next_iv(iv)?;
            }
        }
        Ok(())
    }

    pub(super) fn offer(&mut self) -> Result<(), Error> {
        let mut cookie = [0; 16];
        self.random.fill(&mut cookie);
        let mut source = [0; 256];
        let mut used = 0usize;
        let mut spans = [Span::EMPTY; 10];
        let mut result = Ok(());
        let names: [&[u8]; 10] = [
            KEX, HOST, CIPHER, CIPHER, MAC, MAC, b"none", b"none", b"", b"",
        ];
        for (slot, name) in spans.iter_mut().zip(names) {
            let start = used;
            if result.is_ok() {
                match put(&mut source, used, name) {
                    Ok(end) => {
                        used = end;
                        *slot = Span { start, end };
                    }
                    Err(error) => result = Err(error),
                }
            }
        }
        result?;
        let [
            kex_algorithms,
            server_host_key_algorithms,
            encryption_client_to_server,
            encryption_server_to_client,
            mac_client_to_server,
            mac_server_to_client,
            compression_client_to_server,
            compression_server_to_client,
            languages_client_to_server,
            languages_server_to_client,
        ] = spans;
        let value = wire::Message::KexInit(wire::KexInit {
            cookie,
            kex_algorithms,
            server_host_key_algorithms,
            encryption_client_to_server,
            encryption_server_to_client,
            mac_client_to_server,
            mac_server_to_client,
            compression_client_to_server,
            compression_server_to_client,
            languages_client_to_server,
            languages_server_to_client,
            first_kex_packet_follows: wire::Boolean { value: 0 },
            reserved: 0,
        });
        self.algorithms_len = emit::<wire::Message>(&mut self.algorithms, &value, &source)?;
        self.reply = Reply::Offer;
        Ok(())
    }

    pub(super) fn version(&mut self, byte: u8) -> Result<(), Error> {
        self.lines.byte(byte);
        if let Some(line) = self.lines.next() {
            match line?.found() {
                wire::Line::Version(id) => {
                    let bytes = self.rx.get(..self.used).ok_or(Error::Limit)?;
                    if id.protocol.of(bytes) != Some(&b"2.0"[..]) {
                        return Err(Error::State);
                    }
                    let text = match bytes.strip_suffix(b"\r\n") {
                        Some(text) => text,
                        None => bytes.strip_suffix(b"\n").ok_or(Error::State)?,
                    };
                    self.client_len = put(&mut self.client, 0, text)?;
                    self.phase(Message::Version)?;
                    self.offer()?;
                    self.used = 0;
                }
                wire::Line::Banner(_) => return Err(Error::State),
            }
        }
        Ok(())
    }

    pub(super) fn packet(&mut self, now: Time) -> Result<(), Error> {
        let tag = self
            .payload
            .of(&self.rx)
            .ok_or(Error::Limit)?
            .first()
            .copied()
            .ok_or(Error::Limit)?;
        if self.discard_guess {
            self.discard_guess = false;
        } else {
            let kind = match tag {
                1 => Message::Disconnect,
                2..=4 => Message::Ignore,
                5 => Message::Service,
                20 => Message::Algorithms,
                21 => Message::NewKeys,
                30 => Message::Exchange,
                50 => Message::Authentication,
                80..=82 | 90..=100 => Message::Connection,
                _ => Message::Ignore,
            };
            transition(self.state, kind, self.resume).ok_or(Error::State)?;
            match kind {
                Message::Algorithms => {
                    let value =
                        read::<wire::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    let wire::Message::KexInit(value) = value else {
                        return Err(Error::State);
                    };
                    if self.state != State::Algorithms {
                        self.resume = self.state;
                        self.offer()?;
                    }
                    self.algorithms(value)?;
                }
                Message::Exchange => self.exchange(now)?,
                Message::NewKeys => {
                    let value =
                        read::<wire::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    if !matches!(value, wire::Message::NewKeys(_)) {
                        return Err(Error::State);
                    }
                    self.incoming = Protection::Encrypted {
                        cipher: A::new(&self.receive_key)?,
                        iv: self.receive_iv,
                    };
                }
                Message::Service => {
                    let value =
                        read::<wire::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    let wire::Message::ServiceRequest(request) = value else {
                        return Err(Error::State);
                    };
                    if self.payload_bytes(request.name)? != b"ssh-userauth" {
                        return Err(Error::State);
                    }
                    self.reply = Reply::Service;
                }
                Message::Authentication => self.authentication(now)?,
                Message::Connection => self.connection(now)?,
                Message::Ignore | Message::Disconnect => {
                    let value =
                        read::<wire::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
                    if matches!(value, wire::Message::Other(_, _)) {
                        self.reply = Reply::Unimplemented(self.sequence);
                    } else if !matches!(
                        value,
                        wire::Message::Ignore(_)
                            | wire::Message::Debug(_)
                            | wire::Message::Unimplemented(_)
                            | wire::Message::Disconnect(_)
                    ) {
                        return Err(Error::State);
                    }
                    if kind == Message::Disconnect {
                        self.disconnected = true;
                        each(&mut self.pending, PendingSignal::Release);
                        self.question_used = 0;
                    }
                }
                Message::Version | Message::Authenticated => return Err(Error::State),
            }
            self.phase(kind)?;
        }
        self.sequence = self.sequence.wrapping_add(1);
        Ok(())
    }

    pub(super) fn byte(&mut self, now: Time, byte: u8) -> Result<(), Error> {
        *self.rx.get_mut(self.used).ok_or(Error::Limit)? = byte;
        self.used = self.used.checked_add(1).ok_or(Error::Limit)?;
        if self.state == State::Version {
            self.version(byte)?;
        } else if self.used == 4 {
            let length = u32::from_be_bytes(
                self.rx
                    .get(..4)
                    .ok_or(Error::Limit)?
                    .try_into()
                    .map_err(|_| Error::Limit)?,
            );
            let encrypted = matches!(self.incoming, Protection::Encrypted { .. });
            let aligned = if encrypted {
                length.is_multiple_of(16)
            } else {
                u64::from(length).saturating_add(4).is_multiple_of(8)
            };
            if !(12..=wire::MAX_PACKET_LENGTH).contains(&length) || !aligned {
                return Err(Error::Limit);
            }
            self.needed = usize::try_from(length)
                .map_err(|_| Error::Limit)?
                .checked_add(if encrypted { 20 } else { 4 })
                .ok_or(Error::Limit)?;
        } else if self.used == self.needed {
            let encrypted = matches!(self.incoming, Protection::Encrypted { .. });
            let end = self
                .used
                .checked_sub(if encrypted { 16 } else { 0 })
                .ok_or(Error::Limit)?;
            match &mut self.incoming {
                Protection::Clear => {
                    let mut parser = wire::Packet::parser();
                    let mut input = Piece::new(self.rx.get(..end).ok_or(Error::Limit)?);
                    parser.step(now, &mut input);
                    parser.end()?;
                    self.payload = parser.next().ok_or(Error::Limit)??.found().payload;
                }
                Protection::Encrypted { cipher, iv } => {
                    let tag: [u8; 16] = self
                        .rx
                        .get(end..self.used)
                        .ok_or(Error::Limit)?
                        .try_into()
                        .map_err(|_| Error::Limit)?;
                    let aad: [u8; 4] = self
                        .rx
                        .get(..4)
                        .ok_or(Error::Limit)?
                        .try_into()
                        .map_err(|_| Error::Limit)?;
                    cipher.open(iv, &aad, self.rx.get_mut(4..end).ok_or(Error::Limit)?, &tag)?;
                    next_iv(iv)?;
                    let padding = usize::from(*self.rx.get(4).ok_or(Error::Limit)?);
                    let payload_end = end.checked_sub(padding).ok_or(Error::Limit)?;
                    if padding < 4
                        || payload_end <= 5
                        || payload_end.saturating_sub(5) > wire::MAX_PAYLOAD
                    {
                        return Err(Error::Limit);
                    }
                    self.payload = Span {
                        start: 5,
                        end: payload_end,
                    };
                }
            }
            self.packet(now)?;
            self.used = 0;
            self.needed = 4;
        }
        Ok(())
    }

    pub(super) fn output(&mut self) -> Result<bool, Error> {
        let reply = self.reply;
        self.reply = Reply::None;
        match reply {
            Reply::Identification => {
                let end = put(&mut self.tx, 0, IDENTIFICATION)?;
                self.written = put(&mut self.tx, end, b"\r\n")?;
            }
            Reply::Offer => {
                let payload = self
                    .algorithms
                    .get(..self.algorithms_len)
                    .ok_or(Error::Limit)?;
                put(&mut self.tx, 5, payload)?;
                self.seal(self.algorithms_len)?;
            }
            Reply::Exchange => {
                let value = self.exchange_reply.take().ok_or(Error::State)?;
                let bytes = self.exchange_bytes;
                self.encode::<exchange::Message>(&exchange::Message::Reply(value), &bytes)?;
                self.reply = Reply::NewKeys;
            }
            Reply::NewKeys => {
                self.encode::<wire::Message>(&wire::Message::NewKeys([]), &[])?;
                self.outgoing = Protection::Encrypted {
                    cipher: A::new(&self.send_key)?,
                    iv: self.send_iv,
                };
            }
            Reply::Service => self.encode::<wire::Message>(
                &wire::Message::ServiceAccept(wire::ServiceAccept {
                    name: Span { start: 0, end: 12 },
                }),
                b"ssh-userauth",
            )?,
            Reply::OpenFailure { peer, reason } => self.encode::<channel::Message>(
                &channel::Message::ChannelOpenFailure(channel::ChannelOpenFailure {
                    recipient: peer,
                    reason,
                    description: Span::EMPTY,
                    language: Span::EMPTY,
                }),
                &[],
            )?,
            Reply::Unimplemented(sequence) => self.encode::<wire::Message>(
                &wire::Message::Unimplemented(wire::Unimplemented { sequence }),
                &[],
            )?,
            Reply::Disconnect => self.encode::<wire::Message>(
                &wire::Message::Disconnect(wire::Disconnect {
                    reason: wire::DisconnectReason::ByApplication([]),
                    description: Span::EMPTY,
                    language: Span::EMPTY,
                }),
                &[],
            )?,
            Reply::None => {
                if !matches!(self.state, State::Authentication | State::Connection) {
                    return Ok(false);
                }
                for _ in 0..N {
                    if !self.answer()? {
                        break;
                    }
                    if self.written != 0 {
                        return Ok(true);
                    }
                }
                if self.state != State::Connection {
                    return Ok(false);
                }
                if let Some((index, result)) = sweep::<Result<(), Error>, _>(self, self.wire_cursor)
                {
                    self.wire_cursor = advance(index, N);
                    result?;
                    return Ok(true);
                }
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn authentication(&mut self, now: Time) -> Result<(), Error> {
        let value = read::<auth::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        let auth::Message::Request(request) = value else {
            return Err(Error::State);
        };
        if self.payload_bytes(request.service)? != b"ssh-connection" {
            return Err(Error::State);
        }
        if self.payload_bytes(request.method)? == b"password" {
            let password = read::<auth::Password>(now, self.payload_bytes(request.data)?)?;
            if password.change.value == 0 && password.extra.is_empty() {
                let password = auth::Password::shifted(password, request.data.start)
                    .map_err(|failure| wire::Error::from(failure))?;
                return self.password(now, request.user, Some(password.password));
            }
        }
        self.password(now, Span::EMPTY, None)
    }

    fn connection(&mut self, now: Time) -> Result<(), Error> {
        let message =
            read::<channel::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        self.connection_message(now, message)
    }

    fn exchange(&mut self, now: Time) -> Result<(), Error> {
        let value = read::<exchange::Message>(now, self.payload.of(&self.rx).ok_or(Error::Limit)?)?;
        let exchange::Message::Init(init) = value else {
            return Err(Error::State);
        };
        self.exchange_message(init)
    }

    pub(super) fn channel_output(&mut self, index: usize) -> Result<bool, Error> {
        let slot = *self.channels.get(index).ok_or(Error::Channel)?;
        if !slot.open || slot.deciding {
            return Ok(false);
        }
        if let Local::Queued {
            opening,
            address,
            originator,
        } = slot.local
        {
            let bytes = *self.sending.get(index).ok_or(Error::Channel)?;
            let first = Span {
                start: 0,
                end: address,
            };
            let second = Span {
                start: address,
                end: address.checked_add(originator).ok_or(Error::Limit)?,
            };
            let request = match opening {
                Opening::Forwarded {
                    port,
                    originator_port,
                } => channel::OpenKind::ForwardedTcpIp(channel::TcpIp {
                    host: first,
                    port: u32::from(port),
                    originator: second,
                    originator_port: u32::from(originator_port),
                }),
                Opening::X11 { originator_port } => channel::OpenKind::X11(channel::X11 {
                    originator: second,
                    originator_port: u32::from(originator_port),
                }),
            };
            self.encode::<channel::Message>(
                &channel::Message::ChannelOpen(channel::ChannelOpen {
                    head: channel::OpenHead {
                        sender: slot.id,
                        window: self.window,
                        max_packet: self.packet,
                    },
                    request,
                }),
                &bytes,
            )?;
            self.channel_signal(index, ChannelSignal::Asked)?;
            return Ok(true);
        }
        if slot.local != Local::None {
            return Ok(false);
        }
        if slot.confirm {
            self.encode::<channel::Message>(
                &channel::Message::ChannelOpenConfirmation(channel::ChannelOpenConfirmation {
                    recipient: slot.peer,
                    sender: slot.id,
                    window: self.window,
                    max_packet: self.packet,
                    data: Span::EMPTY,
                }),
                &[],
            )?;
            self.channel_signal(index, ChannelSignal::Confirmed)?;
        } else if slot.outgoing != 0 {
            let count = slot
                .outgoing
                .min(usize::try_from(slot.packet).map_err(|_| Error::Limit)?)
                .min(BUFFER);
            let bytes = *self.sending.get(index).ok_or(Error::Channel)?;
            self.encode::<channel::Message>(
                &channel::Message::Data(channel::Data {
                    recipient: slot.peer,
                    data: Span {
                        start: 0,
                        end: count,
                    },
                }),
                &bytes,
            )?;
            let buffer = self.sending.get_mut(index).ok_or(Error::Channel)?;
            shift(buffer, count, slot.outgoing)?;
            self.channel_signal(index, ChannelSignal::SentData(count))?;
        } else if slot.exit != Exit::None {
            // RFC 4254 section 6.10: after the data, before EOF and CLOSE.
            let bytes = *self.exits.get(index).ok_or(Error::Channel)?;
            let request = match slot.exit {
                Exit::Status(status) => {
                    channel::SessionRequest::ExitStatus(channel::ExitStatus { status })
                }
                Exit::Signal {
                    core_dumped,
                    signal,
                    message,
                    language,
                } => channel::SessionRequest::ExitSignal(exit_signal(
                    core_dumped,
                    signal,
                    message,
                    language,
                )?),
                Exit::None => return Err(Error::State),
            };
            self.encode::<channel::Message>(
                &channel::Message::ChannelRequest(channel::ChannelRequest {
                    recipient: slot.peer,
                    request: channel::Request {
                        head: channel::RequestHead {
                            want_reply: wire::Boolean { value: 0 },
                        },
                        request,
                    },
                }),
                &bytes,
            )?;
            self.channel_signal(index, ChannelSignal::SentExit)?;
        } else if slot.emit_eof {
            self.encode::<channel::Message>(
                &channel::Message::Eof(channel::Channel {
                    recipient: slot.peer,
                }),
                &[],
            )?;
            self.channel_signal(index, ChannelSignal::SentEof)?;
        } else if slot.emit_close {
            self.encode::<channel::Message>(
                &channel::Message::Close(channel::Channel {
                    recipient: slot.peer,
                }),
                &[],
            )?;
            self.channel_signal(index, ChannelSignal::SentClose)?;
        } else if slot.adjust != 0 && !slot.sent_close {
            self.encode::<channel::Message>(
                &channel::Message::WindowAdjust(channel::WindowAdjust {
                    recipient: slot.peer,
                    bytes: slot.adjust,
                }),
                &[],
            )?;
            self.channel_signal(index, ChannelSignal::Adjusted)?;
        }
        if self.written != 0 {
            return Ok(true);
        }
        Ok(false)
    }
}

use super::*;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Fed;
use fictionet_codec::{Emit, Parse};
use fictionet_protocols::hpack::Literal;
use fictionet_protocols::huffman;

pub(super) fn append(out: &mut Vec<u8>, bytes: &[u8], capacity: usize) -> Result<(), u64> {
    let length = out
        .len()
        .checked_add(bytes.len())
        .ok_or(code::EXCESSIVE_LOAD)?;
    if length > capacity {
        return Err(code::EXCESSIVE_LOAD);
    }
    out.try_reserve(bytes.len()).or(Err(code::INTERNAL_ERROR))?;
    out.extend_from_slice(bytes);
    Ok(())
}

pub(super) fn emit<E: Emit>(mut emitter: E, out: &mut Vec<u8>, capacity: usize) -> Result<(), u64> {
    let mut finished = false;
    let mut error = None;
    while !finished && error.is_none() {
        let mut bytes = [0; 128];
        let (used, done) = emitter.emit(&mut bytes);
        match bytes.get(..used) {
            Some(bytes) => {
                if let Err(failure) = append(out, bytes, capacity) {
                    error = Some(failure);
                }
            }
            None => error = Some(code::INTERNAL_ERROR),
        }
        if used == 0 && !done {
            error = Some(code::INTERNAL_ERROR);
        }
        finished = done;
    }
    if let Some(error) = error {
        return Err(error);
    }
    Ok(())
}

pub(super) fn integer(value: u64) -> Result<fictionet_protocols::quic::VarInt, u64> {
    fictionet_protocols::quic::VarInt::new(value).or(Err(code::INTERNAL_ERROR))
}

pub(super) fn frame(
    kind: u64,
    payload: &[u8],
    out: &mut Vec<u8>,
    capacity: usize,
) -> Result<(), u64> {
    let header = FrameHeader {
        kind: integer(kind)?,
        length: integer(payload.len() as u64)?,
    };
    emit(
        FrameHeader::emitter(&header, &[]).or(Err(code::INTERNAL_ERROR))?,
        out,
        capacity,
    )?;
    append(out, payload, capacity)
}

pub(super) fn text(literal: Literal, wire: &[u8], capacity: usize) -> Result<Vec<u8>, u64> {
    let bytes = literal
        .value
        .of(wire)
        .ok_or(code::QPACK_DECOMPRESSION_FAILED)?;
    let mut out = Vec::new();
    if literal.huffman {
        let mut decoder = huffman::Decode::new();
        let mut input = Piece::new(bytes);
        let mut done = false;
        let mut error = None;
        while !done && error.is_none() {
            decoder.step(Time(0), &mut input);
            match decoder.next() {
                Some(Ok(byte)) => {
                    if let Err(failure) = append(&mut out, &[byte], capacity) {
                        error = Some(failure);
                    }
                }
                Some(Err(_)) => error = Some(code::QPACK_DECOMPRESSION_FAILED),
                None => done = true,
            }
        }
        if let Some(error) = error {
            return Err(error);
        }
        decoder.end().or(Err(code::QPACK_DECOMPRESSION_FAILED))?;
    } else {
        append(&mut out, bytes, capacity)?;
    }
    Ok(out)
}

pub(super) fn literal(bytes: &[u8]) -> Literal {
    Literal {
        value: Span {
            start: 0,
            end: bytes.len(),
        },
        huffman: false,
    }
}

pub(super) fn section(
    parser: &mut qpack::FieldSection,
    input: &mut Piece<&[u8]>,
) -> Result<qpack::Section, u64> {
    parser.step(Time(0), input);
    match parser.next() {
        Some(Ok(part)) => Ok(part.found()),
        Some(Err(_)) => Err(code::QPACK_DECOMPRESSION_FAILED),
        None => {
            parser.end().or(Err(code::QPACK_DECOMPRESSION_FAILED))?;
            match parser.next() {
                Some(Ok(part)) => Ok(part.found()),
                _ => Err(code::QPACK_DECOMPRESSION_FAILED),
            }
        }
    }
}

pub(super) fn decode_field(
    line: qpack::Section,
    wire: &[u8],
    capacity: usize,
) -> Result<Field, u64> {
    let (name, value) = match line {
        qpack::Section::Indexed {
            is_static: true,
            index,
        } => {
            let (name, value) =
                qpack::static_entry(index).ok_or(code::QPACK_DECOMPRESSION_FAILED)?;
            (
                Vec::<u8>::copy(name.as_bytes())?,
                Vec::<u8>::copy(value.as_bytes())?,
            )
        }
        qpack::Section::LiteralWithNameRef {
            is_static: true,
            index,
            value,
            ..
        } => {
            let (name, _) = qpack::static_entry(index).ok_or(code::QPACK_DECOMPRESSION_FAILED)?;
            (
                Vec::<u8>::copy(name.as_bytes())?,
                text(value, wire, capacity)?,
            )
        }
        qpack::Section::LiteralWithLiteralName { name, value, .. } => {
            (text(name, wire, capacity)?, text(value, wire, capacity)?)
        }
        _ => return Err(code::QPACK_DECOMPRESSION_FAILED),
    };
    Ok(Field { name, value })
}

pub(super) fn add_field(
    fields: &mut Vec<Field>,
    size: usize,
    field: Field,
    capacity: usize,
) -> Result<usize, u64> {
    let size = size
        .checked_add(field.name.len())
        .ok_or(code::EXCESSIVE_LOAD)?;
    let size = size
        .checked_add(field.value.len())
        .ok_or(code::EXCESSIVE_LOAD)?;
    let size = size.checked_add(32).ok_or(code::EXCESSIVE_LOAD)?;
    if size > capacity {
        return Err(code::EXCESSIVE_LOAD);
    }
    fields.try_reserve(1).or(Err(code::INTERNAL_ERROR))?;
    fields.push(field);
    Ok(size)
}

pub(super) fn decode(wire: &[u8], capacity: usize) -> Result<Vec<Field>, u64> {
    let mut parser = qpack::FieldSection::new();
    let mut input = Piece::new(wire);
    match section(&mut parser, &mut input)? {
        qpack::Section::Prefix(prefix) => {
            let base = prefix
                .base(0, 0)
                .or(Err(code::QPACK_DECOMPRESSION_FAILED))?;
            if base.required != 0 {
                return Err(code::QPACK_DECOMPRESSION_FAILED);
            }
        }
        _ => return Err(code::QPACK_DECOMPRESSION_FAILED),
    }
    let mut fields = Vec::new();
    let mut size = 0usize;
    let mut error = None;
    let mut finished = false;
    while !finished && error.is_none() {
        match section(&mut parser, &mut input) {
            Ok(qpack::Section::End) => finished = true,
            Ok(line) => match decode_field(line, wire, capacity) {
                Ok(field) => match add_field(&mut fields, size, field, capacity) {
                    Ok(next) => size = next,
                    Err(failure) => error = Some(failure),
                },
                Err(failure) => error = Some(failure),
            },
            Err(failure) => error = Some(failure),
        }
    }
    if let Some(error) = error {
        return Err(error);
    }
    Ok(fields)
}

pub(super) fn encode(fields: &[Field], capacity: usize) -> Result<Vec<u8>, u64> {
    let mut out = Vec::new();
    emit(
        qpack::Section::Prefix(qpack::Prefix {
            insert_count: 0,
            sign: false,
            delta_base: 0,
        })
        .emitter(&[], false)
        .or(Err(code::INTERNAL_ERROR))?,
        &mut out,
        capacity,
    )?;
    let mut position = 0usize;
    let mut error = None;
    while position < fields.len() && error.is_none() {
        if let Some(field) = fields.get(position) {
            if let Err(failure) = encode_field(field, &mut out, capacity) {
                error = Some(failure);
            }
        }
        position = position.saturating_add(1);
    }
    if let Some(error) = error {
        return Err(error);
    }
    Ok(out)
}

pub(super) fn encode_field(field: &Field, out: &mut Vec<u8>, capacity: usize) -> Result<(), u64> {
    let mut words = Vec::new();
    append(&mut words, &field.name, capacity)?;
    append(&mut words, &field.value, capacity)?;
    let line = qpack::Section::LiteralWithLiteralName {
        never_indexed: true,
        name: literal(&field.name),
        value: Literal {
            value: Span {
                start: field.name.len(),
                end: words.len(),
            },
            huffman: false,
        },
    };
    emit(
        line.emitter(&words, false).or(Err(code::INTERNAL_ERROR))?,
        out,
        capacity,
    )
}

pub(super) fn settings_valid(bytes: &[u8]) -> Result<Option<u64>, u64> {
    let mut parser = fictionet_protocols::http3::Setting::parser();
    let mut input = Piece::new(bytes);
    let mut ids = Vec::new();
    let mut error = None;
    let mut maximum = None;
    while !input.is_empty() && error.is_none() {
        parser.step(Time(0), &mut input);
        match parser.next() {
            Some(Ok(entry)) => {
                let setting = entry.found();
                let id = setting.id.value;
                if ids.contains(&id) || ids.len() >= fictionet_protocols::http3::MAX_SETTINGS {
                    error = Some(code::SETTINGS_ERROR);
                } else if ids.try_reserve(1).is_err() {
                    error = Some(code::INTERNAL_ERROR);
                } else {
                    ids.push(id);
                    if id == fictionet_protocols::http3::setting::MAX_FIELD_SECTION_SIZE {
                        maximum = Some(setting.value.value);
                    }
                    parser.reset();
                }
            }
            _ => error = Some(code::SETTINGS_ERROR),
        }
    }
    if let Some(error) = error {
        return Err(error);
    }
    Ok(maximum)
}

impl<B> Slot<B> {
    pub(super) fn next_frame(&mut self) {
        self.head.reset();
    }

    pub(super) fn new(id: u64, kind: Kind, capacity: usize) -> Self {
        Self {
            vacant: false,
            id,
            kind,
            state: State::Headers,
            head: FrameHeader::parser(),
            prefix: StreamHeader::parser(),
            encoder: qpack::EncoderStream::new(),
            decoder: qpack::DecoderStream::new(),
            frame: false,
            frame_kind: 0,
            left: 0,
            assembled: Vec::new(),
            rx: VecDeque::new(),
            held: 0,
            lower_credit: 0,
            read_more: capacity,
            read: 0,
            tx: Vec::new(),
            sent: 0,
            wire_credit: 0,
            credit: 0,
            fields: Vec::new(),
            request: false,
            trailers: false,
            pending: false,
            answered: false,
            finish: false,
            finish_sent: false,
            peer_end: false,
            end: false,
            reset: false,
            stop: false,
            error: 0,
            reset_event: false,
            closed: false,
            settings: false,
            content_length: None,
            received: 0,
            response_length: None,
            written: 0,
            head_request: false,
            body_allowed: true,
        }
    }
}

impl<B: Bytes> Http3<B> {
    pub(super) fn control_frame(&mut self, i: usize) -> Result<(), u64> {
        let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
        if !slot.settings && slot.frame_kind != 4 {
            return Err(code::MISSING_SETTINGS);
        }
        match slot.frame_kind {
            4 => {
                if slot.settings {
                    return Err(code::FRAME_UNEXPECTED);
                }
                self.peer_fields = settings_valid(&slot.assembled)?;
                slot.settings = true;
            }
            7 | 0x0d | 3 => {
                let mut parser = fictionet_protocols::quic::Integer::default();
                let mut input = Piece::new(slot.assembled.as_slice());
                parser.step(Time(0), &mut input);
                let value = match parser.next() {
                    Some(Ok(value)) => value.found().value,
                    _ => return Err(code::FRAME_ERROR),
                };
                if !input.is_empty() {
                    return Err(code::FRAME_ERROR);
                }
                if slot.frame_kind == 7 {
                    if let Some(previous) = self.goaway {
                        if value > previous {
                            return Err(code::ID_ERROR);
                        }
                    }
                    self.goaway = Some(value);
                } else if slot.frame_kind == 0x0d {
                    if let Some(previous) = self.max_push {
                        if value < previous {
                            return Err(code::ID_ERROR);
                        }
                    }
                    self.max_push = Some(value);
                } else if slot.frame_kind == 3 {
                    // This server never promises pushes.
                    return Err(code::ID_ERROR);
                }
            }
            0 | 1 | 5 => return Err(code::FRAME_UNEXPECTED),
            _ => {}
        }
        Ok(())
    }

    pub(super) fn complete(&mut self, i: usize) -> Result<(), u64> {
        let kind = self.slots.get(i).ok_or(code::INTERNAL_ERROR)?.kind;
        if kind == Kind::Control {
            self.control_frame(i)?;
        }
        let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
        if kind == Kind::Request && slot.frame_kind == 1 {
            let trailers = slot.state == State::Trailers;
            let fields = decode(&slot.assembled, self.settings.buffer)?;
            match fields_valid(&fields, trailers, false) {
                Ok(length) => {
                    if !trailers {
                        slot.content_length = length;
                        for field in &fields {
                            if field.name == b":method" && field.value == b"HEAD" {
                                slot.head_request = true;
                            }
                        }
                    }
                    slot.fields = fields;
                    slot.request = !trailers;
                    slot.trailers = trailers;
                }
                Err(error) => {
                    slot.reset(error);
                    self.timers.cancel(&slot.id);
                }
            }
        }
        slot.assembled.clear();
        slot.frame = false;
        slot.head.reset();
        Ok(())
    }

    pub(super) fn process_piece(&mut self, i: usize) -> Result<bool, u64> {
        let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
        let bytes = match slot.rx.front() {
            Some(piece) => piece.as_ref(),
            None => &[],
        };
        let mut input = Piece::new(bytes);
        let mut emitted = false;
        if slot.kind == Kind::Prefix {
            slot.prefix.step(Time(0), &mut input);
            if let Some(result) = slot.prefix.next() {
                emitted = true;
                let prefix = result.or(Err(code::STREAM_CREATION_ERROR))?.found();
                slot.kind = match prefix.kind.value {
                    0 => {
                        if self.control {
                            return Err(code::STREAM_CREATION_ERROR);
                        }
                        self.control = true;
                        Kind::Control
                    }
                    2 => {
                        if self.encoder {
                            return Err(code::STREAM_CREATION_ERROR);
                        }
                        self.encoder = true;
                        Kind::Encoder
                    }
                    3 => {
                        if self.decoder {
                            return Err(code::STREAM_CREATION_ERROR);
                        }
                        self.decoder = true;
                        Kind::Decoder
                    }
                    1 => return Err(code::STREAM_CREATION_ERROR),
                    _ => Kind::Ignore,
                };
            }
        } else if slot.kind == Kind::Encoder {
            // With maximum capacity zero only Set Capacity zero is legal.
            slot.encoder.step(Time(0), &mut input);
            if let Some(instruction) = slot.encoder.next() {
                emitted = true;
                match instruction {
                    Ok(Fed::Last(qpack::EncoderInstruction::SetCapacity(0))) => {
                        slot.encoder.reset()
                    }
                    _ => return Err(code::QPACK_ENCODER_STREAM_ERROR),
                }
            }
        } else if slot.kind == Kind::Decoder {
            slot.decoder.step(Time(0), &mut input);
            if let Some(instruction) = slot.decoder.next() {
                emitted = true;
                match instruction {
                    Ok(Fed::Last(qpack::DecoderInstruction::StreamCancel(_))) => {
                        slot.decoder.reset()
                    }
                    _ => return Err(code::QPACK_DECODER_STREAM_ERROR),
                }
            }
        } else if slot.kind == Kind::Ignore {
            let count = input.len();
            input.skip(count);
        } else {
            if !slot.frame {
                slot.head.step(Time(0), &mut input);
                if let Some(result) = slot.head.next() {
                    emitted = true;
                    let header = result.or(Err(code::FRAME_ERROR))?.found();
                    slot.frame = true;
                    slot.frame_kind = header.kind.value;
                    slot.left =
                        usize::try_from(header.length.value).or(Err(code::EXCESSIVE_LOAD))?;
                    if slot.left > self.settings.buffer {
                        return Err(code::EXCESSIVE_LOAD);
                    }
                    if slot.kind == Kind::Request {
                        let signal = match slot.frame_kind {
                            0 => Signal::Data,
                            1 => Signal::Headers,
                            3 | 4 | 5 | 7 | 0x0d => return Err(code::FRAME_UNEXPECTED),
                            _ => Signal::Extension,
                        };
                        slot.state.advance(signal)?;
                    } else if matches!(slot.frame_kind, 0 | 1 | 5) {
                        return Err(code::FRAME_UNEXPECTED);
                    }
                }
            } else {
                if matches!(slot.frame_kind, 1 | 3 | 4 | 7 | 0x0d) {
                    let count = input.len().min(slot.left);
                    let bytes = input.as_ref().get(..count).ok_or(code::INTERNAL_ERROR)?;
                    append(&mut slot.assembled, bytes, self.settings.buffer)?;
                }
                let count = input.len().min(slot.left);
                input.skip(count);
                slot.left = slot.left.saturating_sub(count);
            }
        }
        let used = input.start();
        if let Some(piece) = slot.rx.front_mut() {
            piece.skip(used);
            if piece.is_empty() {
                slot.rx.pop_front();
            }
        }
        slot.held = slot.held.saturating_sub(used);
        slot.read_more = slot.read_more.saturating_add(used);
        if slot.frame && slot.left == 0 {
            self.complete(i)?;
            emitted = true;
        }
        Ok(used != 0 || emitted)
    }

    pub(super) fn process(&mut self, i: usize) -> Result<(), u64> {
        let mut running = true;
        let mut error = None;
        while running && error.is_none() {
            let ready = match self.slots.get(i) {
                Some(slot) => {
                    slot.state != State::Resetting
                        && !slot.request
                        && !slot.trailers
                        && slot.held != 0
                        && !(slot.kind == Kind::Request && slot.frame && slot.frame_kind == 0)
                }
                None => false,
            };
            if !ready {
                running = false;
            } else {
                match self.process_piece(i) {
                    Ok(progress) => running = progress,
                    Err(failure) => error = Some(failure),
                }
            }
        }
        if let Some(error) = error {
            return Err(error);
        }
        let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
        if slot.peer_end
            && slot.held == 0
            && !slot.request
            && !slot.trailers
            && slot.state != State::Resetting
            && slot.state != State::Finished
        {
            if matches!(slot.kind, Kind::Control | Kind::Encoder | Kind::Decoder) {
                return Err(code::CLOSED_CRITICAL_STREAM);
            }
            if slot.kind == Kind::Request {
                if slot.frame || slot.head.end().is_err() {
                    return Err(code::FRAME_ERROR);
                }
                match transition(slot.state, Signal::Finish) {
                    Ok(_) => {
                        if let Some(length) = slot.content_length {
                            if length != slot.received {
                                slot.reset(code::MESSAGE_ERROR);
                            }
                        }
                        if slot.state != State::Resetting {
                            slot.state.advance(Signal::Finish)?;
                            slot.end = true;
                        }
                    }
                    Err(error) => slot.reset(error),
                }
            }
        }
        Ok(())
    }
}

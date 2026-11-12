//! A controller's memory: process images, markers, data blocks, timers
//! and counters.
//!
//! The byte areas are [`Image`]s addressed by byte offset and bit, with
//! multi-byte values stored most significant byte first, as Modbus
//! registers and S7 memory hold them. [`Memory::read`] and
//! [`Memory::write`] take an [`Item`] (area, byte, bit, size, count) and
//! answer each item on its own, so a protocol that reads several items in
//! one request returns a code per item.
//!
//! Timers and counters are typed: each holds its preset, its running value
//! and its output, updated by the program through
//! [`Scan`](super::plc::Scan). A protocol that encodes them (S7 encodes a
//! timer as a BCD time value) reads [`Memory::timers`] and
//! [`Memory::counters`] and encodes them itself.
//!
//! Peripheral input and output access names the same bytes as the input
//! and output images: the model samples the field once per scan.
//! Protocol tables such as Modbus coils and registers are windows onto
//! these areas ([`modbus::MemoryMap`](super::modbus::MemoryMap)), never a
//! second copy.

use std::collections::BTreeMap;
use std::time::Duration;

use fictionet::time::Instant;

/// A byte area of a controller's memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Area {
    /// The process input image, latched from the field at the start of
    /// each scan.
    Inputs,
    /// The process output image, written to the field at the end of each
    /// scan.
    Outputs,
    /// Markers (flags): the program's own retained bits and words.
    Markers,
    /// The data block with this number.
    DataBlock(u16),
}

/// The width of each value an [`Item`] names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Size {
    /// One bit. Each bit travels as one byte, 0 or 1.
    Bit,
    /// One byte.
    Byte,
    /// Two bytes.
    Word,
    /// Four bytes.
    DWord,
}

impl Size {
    /// The bytes one value of this size takes in a read or a write.
    pub fn bytes(self) -> usize {
        match self {
            Size::Bit | Size::Byte => 1,
            Size::Word => 2,
            Size::DWord => 4,
        }
    }
}

/// One read or write: `count` values of `size` from `byte` (and `bit`,
/// for bits) of `area`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Item {
    /// The area.
    pub area: Area,
    /// The byte offset of the first value.
    pub byte: u32,
    /// The bit of the first value, 0 to 7. Zero for any size but bits.
    pub bit: u8,
    /// The width of each value.
    pub size: Size,
    /// How many values.
    pub count: u16,
}

/// Why an item could not be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AccessError {
    /// The area does not exist, such as a data block never created.
    NoArea,
    /// The item runs past the end of its area.
    OutOfRange,
    /// A bit number above 7, or a bit number on an item that is not bits.
    InvalidBit,
    /// The data given to a write is not `size` times `count` bytes.
    DataLength,
}

impl std::fmt::Display for AccessError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            AccessError::NoArea => "no such area",
            AccessError::OutOfRange => "address out of range",
            AccessError::InvalidBit => "invalid bit number",
            AccessError::DataLength => "data length does not match the item",
        })
    }
}

impl std::error::Error for AccessError {}

/// A byte area. Bits number from 0 (least significant) to 7 within a
/// byte; words and double words are stored most significant byte first.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Image {
    bytes: Vec<u8>,
}

impl Image {
    /// An area of `len` zero bytes.
    pub fn zeroed(len: usize) -> Image {
        Image {
            bytes: vec![0; len],
        }
    }

    /// An area holding `bytes`.
    pub fn from_bytes(bytes: Vec<u8>) -> Image {
        Image { bytes }
    }

    /// The area's bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The area's length in bytes.
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Whether the area has no bytes.
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    fn range(&self, byte: u32, len: usize) -> Result<std::ops::Range<usize>, AccessError> {
        let start = usize::try_from(byte).map_err(|_| AccessError::OutOfRange)?;
        let end = start.checked_add(len).ok_or(AccessError::OutOfRange)?;
        if end > self.bytes.len() {
            return Err(AccessError::OutOfRange);
        }
        Ok(start..end)
    }

    /// The bit `bit` of byte `byte`.
    pub fn bit(&self, byte: u32, bit: u8) -> Result<bool, AccessError> {
        if bit > 7 {
            return Err(AccessError::InvalidBit);
        }
        let at = self.range(byte, 1)?.start;
        Ok(self.bytes[at] >> bit & 1 == 1)
    }

    /// Sets bit `bit` of byte `byte`.
    pub fn set_bit(&mut self, byte: u32, bit: u8, on: bool) -> Result<(), AccessError> {
        if bit > 7 {
            return Err(AccessError::InvalidBit);
        }
        let at = self.range(byte, 1)?.start;
        if on {
            self.bytes[at] |= 1 << bit;
        } else {
            self.bytes[at] &= !(1 << bit);
        }
        Ok(())
    }

    /// `N` bytes from `byte`.
    pub fn get<const N: usize>(&self, byte: u32) -> Result<[u8; N], AccessError> {
        let range = self.range(byte, N)?;
        let mut out = [0; N];
        out.copy_from_slice(&self.bytes[range]);
        Ok(out)
    }

    /// Writes `value` from `byte`.
    pub fn put(&mut self, byte: u32, value: &[u8]) -> Result<(), AccessError> {
        let range = self.range(byte, value.len())?;
        self.bytes[range].copy_from_slice(value);
        Ok(())
    }

    /// The byte at `byte`.
    pub fn byte(&self, byte: u32) -> Result<u8, AccessError> {
        Ok(self.get::<1>(byte)?[0])
    }

    /// The word at `byte`.
    pub fn word(&self, byte: u32) -> Result<u16, AccessError> {
        self.get(byte).map(u16::from_be_bytes)
    }

    /// Sets the word at `byte`.
    pub fn set_word(&mut self, byte: u32, value: u16) -> Result<(), AccessError> {
        self.put(byte, &value.to_be_bytes())
    }

    /// The double word at `byte`.
    pub fn dword(&self, byte: u32) -> Result<u32, AccessError> {
        self.get(byte).map(u32::from_be_bytes)
    }

    /// Sets the double word at `byte`.
    pub fn set_dword(&mut self, byte: u32, value: u32) -> Result<(), AccessError> {
        self.put(byte, &value.to_be_bytes())
    }

    /// The IEEE 754 single at `byte`.
    pub fn real(&self, byte: u32) -> Result<f32, AccessError> {
        self.dword(byte).map(f32::from_bits)
    }

    /// Sets the IEEE 754 single at `byte`.
    pub fn set_real(&mut self, byte: u32, value: f32) -> Result<(), AccessError> {
        self.set_dword(byte, value.to_bits())
    }

    fn read(&self, item: &Item) -> Result<Vec<u8>, AccessError> {
        if item.size != Size::Bit {
            if item.bit != 0 {
                return Err(AccessError::InvalidBit);
            }
            let len = item.size.bytes() * usize::from(item.count);
            return Ok(self.bytes[self.range(item.byte, len)?].to_vec());
        }
        if item.bit > 7 {
            return Err(AccessError::InvalidBit);
        }
        let first = u64::from(item.byte) * 8 + u64::from(item.bit);
        let last = first + u64::from(item.count);
        if last > self.bytes.len() as u64 * 8 {
            return Err(AccessError::OutOfRange);
        }
        Ok((first..last)
            .map(|at| self.bytes[(at / 8) as usize] >> (at % 8) & 1)
            .collect())
    }

    fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), AccessError> {
        if data.len() != item.size.bytes() * usize::from(item.count) {
            return Err(AccessError::DataLength);
        }
        if item.size != Size::Bit {
            if item.bit != 0 {
                return Err(AccessError::InvalidBit);
            }
            return self.put(item.byte, data);
        }
        if item.bit > 7 {
            return Err(AccessError::InvalidBit);
        }
        let first = u64::from(item.byte) * 8 + u64::from(item.bit);
        if first + data.len() as u64 > self.bytes.len() as u64 * 8 {
            return Err(AccessError::OutOfRange);
        }
        for (i, &value) in data.iter().enumerate() {
            let at = first + i as u64;
            let (byte, bit) = ((at / 8) as usize, at % 8);
            if value != 0 {
                self.bytes[byte] |= 1 << bit;
            } else {
                self.bytes[byte] &= !(1 << bit);
            }
        }
        Ok(())
    }
}

/// How a timer behaves, as IEC 61131-3 defines its standard timers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum TimerKind {
    /// On delay (TON): the output turns on once the input has been on for
    /// the preset.
    #[default]
    OnDelay,
    /// Off delay (TOF): the output follows the input on, and turns off once
    /// the input has been off for the preset.
    OffDelay,
    /// Pulse (TP): a rising input starts an output pulse of the preset's
    /// length.
    Pulse,
}

/// One timer: its kind, preset, the time it has run and its output.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Timer {
    /// How the timer behaves, set by the program's last call.
    pub kind: TimerKind,
    /// The time the timer runs for.
    pub preset: Duration,
    /// The time it has run, at most the preset.
    pub elapsed: Duration,
    /// The input at the last update.
    pub input: bool,
    /// The output.
    pub output: bool,
    started: Option<Instant>,
}

impl Timer {
    /// Updates the timer at `now` with `input`, as a timer of `kind` with
    /// `preset`, and returns its output.
    pub fn update(&mut self, kind: TimerKind, input: bool, preset: Duration, now: Instant) -> bool {
        let rising = input && !self.input;
        let falling = !input && self.input;
        self.kind = kind;
        self.preset = preset;
        let ran = |started: Option<Instant>| {
            started.map_or(Duration::ZERO, |at: Instant| {
                now.since_start()
                    .saturating_sub(at.since_start())
                    .min(preset)
            })
        };
        match kind {
            TimerKind::OnDelay => {
                if rising {
                    self.started = Some(now);
                }
                if input {
                    self.elapsed = ran(self.started);
                    self.output = self.elapsed >= preset;
                } else {
                    self.started = None;
                    self.elapsed = Duration::ZERO;
                    self.output = false;
                }
            }
            TimerKind::OffDelay => {
                if falling {
                    self.started = Some(now);
                }
                if input {
                    self.started = None;
                    self.elapsed = Duration::ZERO;
                    self.output = true;
                } else if self.started.is_some() {
                    self.elapsed = ran(self.started);
                    self.output = self.elapsed < preset;
                }
            }
            TimerKind::Pulse => {
                if rising && !self.output {
                    self.started = Some(now);
                }
                if self.started.is_some() {
                    self.elapsed = ran(self.started);
                    self.output = self.elapsed < preset;
                    if !self.output && !input {
                        self.started = None;
                        self.elapsed = Duration::ZERO;
                    }
                }
            }
        }
        self.input = input;
        self.output
    }
}

/// One counter: its value, preset and the inputs at its last update.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Counter {
    /// The count.
    pub value: i32,
    /// The preset, set by the program's last call.
    pub preset: i32,
    up: bool,
    down: bool,
}

impl Counter {
    /// Counts one on each rising edge of `up` (IEC 61131-3 CTU), zeroes the
    /// count while `reset` is on, and returns whether the count has reached
    /// `preset`.
    pub fn count_up(&mut self, up: bool, reset: bool, preset: i32) -> bool {
        self.preset = preset;
        if reset {
            self.value = 0;
        } else if up && !self.up {
            self.value = self.value.saturating_add(1);
        }
        self.up = up;
        self.value >= preset
    }

    /// Counts one down on each rising edge of `down` (CTD), loads the
    /// preset while `load` is on, and returns whether the count is at or
    /// below zero.
    pub fn count_down(&mut self, down: bool, load: bool, preset: i32) -> bool {
        self.preset = preset;
        if load {
            self.value = preset;
        } else if down && !self.down {
            self.value = self.value.saturating_sub(1);
        }
        self.down = down;
        self.value <= 0
    }
}

/// The sizes of a controller's memory. The sizes are the device's: a
/// profile sets them to the model it plays.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Layout {
    /// Bytes of the input image.
    pub inputs: usize,
    /// Bytes of the output image.
    pub outputs: usize,
    /// Bytes of markers.
    pub markers: usize,
    /// The number of timers.
    pub timers: usize,
    /// The number of counters.
    pub counters: usize,
    /// Each data block's number and size in bytes.
    pub data_blocks: Vec<(u16, usize)>,
}

/// A controller's memory.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Memory {
    inputs: Image,
    outputs: Image,
    markers: Image,
    data_blocks: BTreeMap<u16, Image>,
    timers: Vec<Timer>,
    counters: Vec<Counter>,
}

impl Memory {
    /// Zeroed memory of `layout`'s sizes.
    pub fn new(layout: &Layout) -> Memory {
        Memory {
            inputs: Image::zeroed(layout.inputs),
            outputs: Image::zeroed(layout.outputs),
            markers: Image::zeroed(layout.markers),
            data_blocks: layout
                .data_blocks
                .iter()
                .map(|&(number, len)| (number, Image::zeroed(len)))
                .collect(),
            timers: vec![Timer::default(); layout.timers],
            counters: vec![Counter::default(); layout.counters],
        }
    }

    /// The area, if it exists.
    pub fn area(&self, area: Area) -> Option<&Image> {
        match area {
            Area::Inputs => Some(&self.inputs),
            Area::Outputs => Some(&self.outputs),
            Area::Markers => Some(&self.markers),
            Area::DataBlock(n) => self.data_blocks.get(&n),
        }
    }

    /// The area, if it exists, to change.
    pub fn area_mut(&mut self, area: Area) -> Option<&mut Image> {
        match area {
            Area::Inputs => Some(&mut self.inputs),
            Area::Outputs => Some(&mut self.outputs),
            Area::Markers => Some(&mut self.markers),
            Area::DataBlock(n) => self.data_blocks.get_mut(&n),
        }
    }

    /// The input image.
    pub fn inputs(&self) -> &Image {
        &self.inputs
    }

    /// The output image.
    pub fn outputs(&self) -> &Image {
        &self.outputs
    }

    pub(super) fn inputs_mut(&mut self) -> &mut Image {
        &mut self.inputs
    }

    /// Reads `item`: its values' bytes, one byte per bit for bits.
    pub fn read(&self, item: &Item) -> Result<Vec<u8>, AccessError> {
        self.area(item.area).ok_or(AccessError::NoArea)?.read(item)
    }

    /// Writes `data` to `item`: `size` times `count` bytes, one byte per bit
    /// for bits, any nonzero byte setting its bit.
    pub fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), AccessError> {
        self.area_mut(item.area)
            .ok_or(AccessError::NoArea)?
            .write(item, data)
    }

    /// The data blocks' numbers, in order.
    pub fn data_blocks(&self) -> impl Iterator<Item = u16> + '_ {
        self.data_blocks.keys().copied()
    }

    /// Creates data block `number` holding `bytes`, or replaces it.
    pub fn put_data_block(&mut self, number: u16, bytes: Vec<u8>) {
        self.data_blocks.insert(number, Image::from_bytes(bytes));
    }

    /// Removes data block `number`. Returns whether it existed.
    pub fn remove_data_block(&mut self, number: u16) -> bool {
        self.data_blocks.remove(&number).is_some()
    }

    /// The timers.
    pub fn timers(&self) -> &[Timer] {
        &self.timers
    }

    /// The timers, to change.
    pub fn timers_mut(&mut self) -> &mut [Timer] {
        &mut self.timers
    }

    /// The counters.
    pub fn counters(&self) -> &[Counter] {
        &self.counters
    }

    /// The counters, to change.
    pub fn counters_mut(&mut self) -> &mut [Counter] {
        &mut self.counters
    }
}

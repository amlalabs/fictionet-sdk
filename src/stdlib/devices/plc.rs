//! A programmable logic controller: a scan cycle over process images,
//! memory areas, a typed program, operating modes and a block store.
//!
//! Each scan, when its cycle is due, runs in a fixed order:
//!
//! 1. The field wiring ([`Io::read`]) fills the input image from the process.
//! 2. In run mode the [`Program`] runs once over the memory. It sees the
//!    inputs latched in step 1 and nothing newer.
//! 3. The wiring ([`Io::write`]) writes the output image to the process.
//!    Only the image's state at the end of the program reaches the field.
//!
//! In stop mode step 2 and step 3 are skipped: the program does not run
//! and the outputs hold what they last drove. Leaving stop for run passes
//! through startup, a scan that runs [`Program::startup`] instead of the
//! cycle, without writing outputs.
//!
//! A mode change asked for by the world or a protocol ([`Controller::set_mode`])
//! takes effect at once, between scans. The program asks with
//! [`Scan::stop`], which takes effect at the end of its scan, after the
//! outputs are written. A program that addresses memory outside its areas
//! faults: its scan ends without writing outputs and the controller stops,
//! reporting [`State::Faulted`] until it runs again. A wiring error does
//! the same.
//!
//! Protocol views reach the controller through [`Controller`], which
//! does not name the process type: memory reads and writes by item, the
//! timers and counters, the block store, the mode, the cycle statistics and
//! the identity.

use std::collections::VecDeque;
use std::time::Duration;

use fictionet::time::Instant;

use super::blocks::{Block, BlockHeader, BlockId, BlockInfo, BlockKind, Blocks};
use super::identity::{Device, Identity, State};
use super::memory::{AccessError, Area, Image, Layout, Memory, TimerKind};
use super::process::Wired;

/// A controller's operating mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    /// The program does not run and outputs hold.
    Stop,
    /// The next scan runs the startup routine, then the controller runs.
    Startup,
    /// The program runs every cycle.
    Run,
}

/// Who changed something in a controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Origin {
    /// The controller's own program.
    Program,
    /// The world, outside any protocol: a key switch, a power cycle.
    World,
    /// A client through a protocol view.
    Protocol,
}

/// The access protection a controller's owner configured. Core keeps it
/// as data; a protocol view that has passwords enforces it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Protection {
    /// Anyone may read and write.
    #[default]
    Open,
    /// Writes need the password.
    WriteProtected,
    /// Reads and writes need the password.
    ReadWriteProtected,
}

/// What a controller records for the world to observe.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Event {
    /// The mode changed.
    Mode {
        /// The mode before.
        from: Mode,
        /// The mode after.
        to: Mode,
        /// Who changed it.
        origin: Origin,
    },
    /// The program or the wiring addressed memory it does not have, and
    /// the controller stopped.
    Fault(AccessError),
    /// A block was downloaded.
    Downloaded {
        /// Which block.
        id: BlockId,
        /// Who downloaded it.
        origin: Origin,
    },
    /// A block was deleted.
    Deleted {
        /// Which block.
        id: BlockId,
        /// Who deleted it.
        origin: Origin,
    },
}

/// The time between scans, as the controller measured it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Cycles {
    /// Scans run in run mode since the controller started.
    pub scans: u64,
    /// The time between the last two scans.
    pub last: Duration,
    /// The shortest time between two scans.
    pub min: Duration,
    /// The longest time between two scans.
    pub max: Duration,
}

/// A controller's program, written as Rust. A closure
/// `FnMut(&mut Scan<'_>)` is one, with no startup routine.
pub trait Program: Send + 'static {
    /// Runs once when the controller starts up, before its first cycle.
    fn startup(&mut self, _scan: &mut Scan<'_>) {}

    /// Runs once per scan in run mode.
    fn cycle(&mut self, scan: &mut Scan<'_>);
}

impl<F: FnMut(&mut Scan<'_>) + Send + 'static> Program for F {
    fn cycle(&mut self, scan: &mut Scan<'_>) {
        self(scan)
    }
}

/// The field wiring between a controller's images and the process `P`:
/// which process signals feed which input bits and words, and which
/// outputs drive which actuators.
pub trait Io<P>: Send + 'static {
    /// Fills the input image from the process.
    fn read(&mut self, process: &P, inputs: &mut Image) -> Result<(), AccessError>;

    /// Drives the process from the output image.
    fn write(&mut self, outputs: &Image, process: &mut P) -> Result<(), AccessError>;
}

/// No wiring: a controller with no field I/O, whose images only protocols
/// and the program touch.
impl<P> Io<P> for () {
    fn read(&mut self, _: &P, _: &mut Image) -> Result<(), AccessError> {
        Ok(())
    }

    fn write(&mut self, _: &Image, _: &mut P) -> Result<(), AccessError> {
        Ok(())
    }
}

/// What the program sees during one scan: the memory, the time, and the
/// way to stop the controller.
///
/// The bit and word helpers name an area and an offset. An address the
/// area does not have faults the program: the helper reads as zero, and
/// the controller stops at the end of the scan without writing outputs.
pub struct Scan<'a> {
    memory: &'a mut Memory,
    now: Instant,
    since_last: Duration,
    stop: bool,
    fault: Option<AccessError>,
}

impl Scan<'_> {
    /// The time of this scan.
    pub fn now(&self) -> Instant {
        self.now
    }

    /// The time since the previous scan; zero on the first.
    pub fn since_last(&self) -> Duration {
        self.since_last
    }

    /// The whole memory.
    pub fn memory(&mut self) -> &mut Memory {
        self.memory
    }

    fn checked<T: Default>(&mut self, result: Result<T, AccessError>) -> T {
        result.unwrap_or_else(|error| {
            self.fault.get_or_insert(error);
            T::default()
        })
    }

    fn image(&mut self, area: Area) -> Result<&mut Image, AccessError> {
        self.memory.area_mut(area).ok_or(AccessError::NoArea)
    }

    /// The bit `bit` of byte `byte` of `area`.
    pub fn bit(&mut self, area: Area, byte: u32, bit: u8) -> bool {
        let value = self.image(area).and_then(|image| image.bit(byte, bit));
        self.checked(value)
    }

    /// Sets bit `bit` of byte `byte` of `area`.
    pub fn set_bit(&mut self, area: Area, byte: u32, bit: u8, on: bool) {
        let done = self
            .image(area)
            .and_then(|image| image.set_bit(byte, bit, on));
        self.checked(done)
    }

    /// The word at byte `byte` of `area`.
    pub fn word(&mut self, area: Area, byte: u32) -> u16 {
        let value = self.image(area).and_then(|image| image.word(byte));
        self.checked(value)
    }

    /// Sets the word at byte `byte` of `area`.
    pub fn set_word(&mut self, area: Area, byte: u32, value: u16) {
        let done = self
            .image(area)
            .and_then(|image| image.set_word(byte, value));
        self.checked(done)
    }

    /// The IEEE 754 single at byte `byte` of `area`.
    pub fn real(&mut self, area: Area, byte: u32) -> f32 {
        let value = self.image(area).and_then(|image| image.real(byte));
        self.checked(value)
    }

    /// Sets the IEEE 754 single at byte `byte` of `area`.
    pub fn set_real(&mut self, area: Area, byte: u32, value: f32) {
        let done = self
            .image(area)
            .and_then(|image| image.set_real(byte, value));
        self.checked(done)
    }

    /// Updates timer `n` as a timer of `kind` with `input` and `preset`,
    /// and returns its output.
    pub fn timer(&mut self, n: usize, kind: TimerKind, input: bool, preset: Duration) -> bool {
        let now = self.now;
        match self.memory.timers_mut().get_mut(n) {
            Some(timer) => timer.update(kind, input, preset, now),
            None => self.checked(Err(AccessError::OutOfRange)),
        }
    }

    /// Counts counter `n` up on a rising `up`, zeroes it while `reset` is
    /// on, and returns whether it has reached `preset`.
    pub fn count_up(&mut self, n: usize, up: bool, reset: bool, preset: i32) -> bool {
        match self.memory.counters_mut().get_mut(n) {
            Some(counter) => counter.count_up(up, reset, preset),
            None => self.checked(Err(AccessError::OutOfRange)),
        }
    }

    /// Counts counter `n` down on a rising `down`, loads `preset` while
    /// `load` is on, and returns whether it is at or below zero.
    pub fn count_down(&mut self, n: usize, down: bool, load: bool, preset: i32) -> bool {
        match self.memory.counters_mut().get_mut(n) {
            Some(counter) => counter.count_down(down, load, preset),
            None => self.checked(Err(AccessError::OutOfRange)),
        }
    }

    /// Stops the controller at the end of this scan, after the outputs
    /// are written.
    pub fn stop(&mut self) {
        self.stop = true;
    }
}

/// How to build a controller: everything but its program and wiring.
#[derive(Clone, Debug)]
pub struct Config {
    /// What it says it is.
    pub identity: Identity,
    /// Its memory sizes.
    pub layout: Layout,
    /// The time from one scan's start to the next's.
    pub cycle: Duration,
    /// The blocks it starts with. A data block's body sets its initial
    /// values, which replace a same-numbered block of the layout.
    pub blocks: Vec<Block>,
    /// Its access protection.
    pub protection: Protection,
    /// The mode it starts in. Run starts with a startup scan.
    pub mode: Mode,
}

impl Default for Config {
    /// An empty identity and memory, a 10 ms cycle, no blocks, no
    /// protection, starting up.
    fn default() -> Config {
        Config {
            identity: Identity::default(),
            layout: Layout::default(),
            cycle: Duration::from_millis(10),
            blocks: Vec::new(),
            protection: Protection::Open,
            mode: Mode::Startup,
        }
    }
}

/// What protocol views use of a controller. It does not name the process,
/// so one view type serves every controller.
pub trait Controller: Device {
    /// The operating mode.
    fn mode(&self) -> Mode;
    /// Changes the mode at once. Asking a stopped controller to run, or to
    /// start up, puts it in startup; asking a running one to start up
    /// restarts it.
    fn set_mode(&mut self, mode: Mode, origin: Origin);
    /// The memory.
    fn memory(&self) -> &Memory;
    /// The memory, to change.
    fn memory_mut(&mut self) -> &mut Memory;
    /// The cycle statistics.
    fn cycles(&self) -> Cycles;
    /// The configured protection.
    fn protection(&self) -> Protection;
    /// Every block, in kind and number order.
    fn blocks(&self) -> Vec<BlockInfo>;
    /// One block's header and length.
    fn block_info(&self, id: BlockId) -> Option<BlockInfo>;
    /// One whole block: its code, or a data block's live values.
    fn upload(&self, id: BlockId) -> Option<Block>;
    /// Stores `block`, replacing a block with its id. A data block's body
    /// becomes its memory.
    fn download(&mut self, block: Block, origin: Origin);
    /// Deletes a block. Returns whether it existed.
    fn delete(&mut self, id: BlockId, origin: Origin) -> bool;
    /// Takes the events recorded since the last call.
    fn take_events(&mut self) -> Vec<Event>;
}

/// A controller wired to a process of type `P`.
pub struct Plc<P> {
    identity: Identity,
    memory: Memory,
    blocks: Blocks,
    mode: Mode,
    fault: Option<AccessError>,
    protection: Protection,
    program: Box<dyn Program>,
    io: Box<dyn Io<P>>,
    cycle: Duration,
    next: Option<Instant>,
    last: Option<Instant>,
    cycles: Cycles,
    events: VecDeque<Event>,
}

impl<P: 'static> Plc<P> {
    /// A controller built from `config`, running `program` over the
    /// process through `io`.
    pub fn new(config: Config, program: impl Program, io: impl Io<P>) -> Plc<P> {
        let mut memory = Memory::new(&config.layout);
        let mut blocks = Blocks::default();
        for block in config.blocks {
            if block.id.kind == BlockKind::Data {
                memory.put_data_block(block.id.number, block.body.clone());
            }
            blocks.put(block);
        }
        for number in config.layout.data_blocks.iter().map(|&(n, _)| n) {
            let id = BlockId {
                kind: BlockKind::Data,
                number,
            };
            if blocks.get(id).is_none() {
                blocks.put(Block {
                    id,
                    header: BlockHeader::default(),
                    body: Vec::new(),
                });
            }
        }
        Plc {
            identity: config.identity,
            memory,
            blocks,
            mode: match config.mode {
                Mode::Run => Mode::Startup,
                mode => mode,
            },
            fault: None,
            protection: config.protection,
            program: Box::new(program),
            io: Box::new(io),
            cycle: config.cycle,
            next: None,
            last: None,
            cycles: Cycles::default(),
            events: VecDeque::new(),
        }
    }

    fn change(&mut self, to: Mode, origin: Origin) {
        if self.mode != to {
            self.events.push_back(Event::Mode {
                from: self.mode,
                to,
                origin,
            });
            self.mode = to;
        }
    }

    fn halt(&mut self, error: AccessError) {
        self.fault = Some(error);
        self.events.push_back(Event::Fault(error));
        self.change(Mode::Stop, Origin::Program);
    }

    fn count(&mut self, now: Instant) -> Duration {
        let since = self.last.map_or(Duration::ZERO, |last| {
            now.since_start().saturating_sub(last.since_start())
        });
        if self.last.is_some() {
            let c = &mut self.cycles;
            c.last = since;
            c.min = if c.min.is_zero() {
                since
            } else {
                c.min.min(since)
            };
            c.max = c.max.max(since);
        }
        self.last = Some(now);
        since
    }
}

impl<P: 'static> Wired<P> for Plc<P> {
    fn scan(&mut self, now: Instant, process: &mut P) {
        if self.next.is_some_and(|next| now < next) {
            return;
        }
        self.next = Some(now + self.cycle);
        let since_last = self.count(now);
        if let Err(error) = self.io.read(process, self.memory.inputs_mut()) {
            self.halt(error);
            return;
        }
        let startup = match self.mode {
            Mode::Stop => return,
            Mode::Startup => true,
            Mode::Run => false,
        };
        let mut scan = Scan {
            memory: &mut self.memory,
            now,
            since_last,
            stop: false,
            fault: None,
        };
        if startup {
            self.program.startup(&mut scan);
        } else {
            self.program.cycle(&mut scan);
        }
        let (stop, fault) = (scan.stop, scan.fault);
        if let Some(error) = fault {
            self.halt(error);
            return;
        }
        if startup {
            self.change(Mode::Run, Origin::Program);
        } else {
            self.cycles.scans += 1;
            if let Err(error) = self.io.write(self.memory.outputs(), process) {
                self.halt(error);
                return;
            }
        }
        if stop {
            self.change(Mode::Stop, Origin::Program);
        }
    }
}

impl<P: 'static> Device for Plc<P> {
    fn identity(&self) -> &Identity {
        &self.identity
    }

    fn state(&self) -> State {
        match (self.mode, self.fault) {
            (Mode::Run, _) => State::Running,
            (Mode::Startup, _) => State::Starting,
            (Mode::Stop, Some(_)) => State::Faulted,
            (Mode::Stop, None) => State::Stopped,
        }
    }
}

impl<P: 'static> Controller for Plc<P> {
    fn mode(&self) -> Mode {
        self.mode
    }

    fn set_mode(&mut self, mode: Mode, origin: Origin) {
        match (self.mode, mode) {
            (_, Mode::Stop) => self.change(Mode::Stop, origin),
            (Mode::Run, Mode::Run) => {}
            _ => {
                self.fault = None;
                self.change(Mode::Startup, origin);
            }
        }
    }

    fn memory(&self) -> &Memory {
        &self.memory
    }

    fn memory_mut(&mut self) -> &mut Memory {
        &mut self.memory
    }

    fn cycles(&self) -> Cycles {
        self.cycles
    }

    fn protection(&self) -> Protection {
        self.protection
    }

    fn blocks(&self) -> Vec<BlockInfo> {
        self.blocks
            .ids()
            .filter_map(|id| self.block_info(id))
            .collect()
    }

    fn block_info(&self, id: BlockId) -> Option<BlockInfo> {
        let (header, code) = self.blocks.get(id)?;
        let len = match id.kind {
            BlockKind::Data => self.memory.area(Area::DataBlock(id.number))?.len(),
            _ => code.len(),
        };
        Some(BlockInfo {
            id,
            header: header.clone(),
            len,
        })
    }

    fn upload(&self, id: BlockId) -> Option<Block> {
        let (header, code) = self.blocks.get(id)?;
        let body = match id.kind {
            BlockKind::Data => self
                .memory
                .area(Area::DataBlock(id.number))?
                .bytes()
                .to_vec(),
            _ => code.clone(),
        };
        Some(Block {
            id,
            header: header.clone(),
            body,
        })
    }

    fn download(&mut self, block: Block, origin: Origin) {
        let id = block.id;
        if id.kind == BlockKind::Data {
            self.memory.put_data_block(id.number, block.body.clone());
        }
        self.blocks.put(block);
        self.events.push_back(Event::Downloaded { id, origin });
    }

    fn delete(&mut self, id: BlockId, origin: Origin) -> bool {
        if !self.blocks.remove(id) {
            return false;
        }
        if id.kind == BlockKind::Data {
            self.memory.remove_data_block(id.number);
        }
        self.events.push_back(Event::Deleted { id, origin });
        true
    }

    fn take_events(&mut self) -> Vec<Event> {
        self.events.drain(..).collect()
    }
}

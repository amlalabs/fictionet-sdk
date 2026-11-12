//! A controller's block store: its program and data blocks as typed
//! records with their bytes, which a protocol lists, uploads and
//! downloads.
//!
//! A controller's behavior is the typed Rust [`Program`](super::plc::Program)
//! the world gives it. The blocks are what an engineering tool sees: each
//! one's header and the bytes an upload returns. Downloading a code block
//! replaces its bytes and records a
//! [`plc::Event::Downloaded`](super::plc::Event::Downloaded), which the
//! world can act on. A data block's bytes are its memory area
//! ([`Area::DataBlock`](super::memory::Area::DataBlock)): the store keeps
//! only its header, and an upload reads the live values.

use std::collections::BTreeMap;
use std::time::SystemTime;

use super::identity::Version;

/// What a block is. The program kinds are IEC 61131-3's program
/// organization units; a protocol maps them to its own type codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BlockKind {
    /// A block the operating system calls: the cyclic program, startup,
    /// interrupts and error handlers.
    Organization,
    /// A function: code with no memory of its own.
    Function,
    /// A function block: code with an instance data block.
    FunctionBlock,
    /// A data block: memory the program and protocols read and write.
    Data,
    /// A function the firmware provides.
    SystemFunction,
    /// A function block the firmware provides.
    SystemFunctionBlock,
    /// Configuration data the firmware keeps.
    SystemData,
}

/// The language a block was written in, as IEC 61131-3 names them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Language {
    /// Ladder diagram.
    Ladder,
    /// Function block diagram.
    FunctionBlockDiagram,
    /// Structured text.
    StructuredText,
    /// Instruction list.
    InstructionList,
    /// Sequential function chart.
    SequentialFunctionChart,
    /// Data, for a data block.
    Data,
    /// Not known.
    #[default]
    Unknown,
}

/// A block's identity: its kind and number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BlockId {
    /// The kind.
    pub kind: BlockKind,
    /// The number.
    pub number: u16,
}

/// What a block's header says about it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BlockHeader {
    /// The language it was written in.
    pub language: Language,
    /// Its name.
    pub name: String,
    /// Its family.
    pub family: String,
    /// Its author.
    pub author: String,
    /// Its version.
    pub version: Version,
    /// When its code last changed.
    pub modified: SystemTime,
    /// When its interface last changed.
    pub interface_modified: SystemTime,
    /// Whether its author protected its code from being read.
    pub protected: bool,
}

impl Default for BlockHeader {
    fn default() -> BlockHeader {
        BlockHeader {
            language: Language::Unknown,
            name: String::new(),
            family: String::new(),
            author: String::new(),
            version: Version::default(),
            modified: SystemTime::UNIX_EPOCH,
            interface_modified: SystemTime::UNIX_EPOCH,
            protected: false,
        }
    }
}

/// A whole block: what an upload returns and a download gives.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    /// Which block.
    pub id: BlockId,
    /// Its header.
    pub header: BlockHeader,
    /// Its bytes: the code, or a data block's values.
    pub body: Vec<u8>,
}

/// What a block list or block info reports about one block.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BlockInfo {
    /// Which block.
    pub id: BlockId,
    /// Its header.
    pub header: BlockHeader,
    /// The length of its bytes.
    pub len: usize,
}

/// The headers of every block, and the code of the code blocks. A data
/// block's bytes live in memory.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Blocks {
    stored: BTreeMap<BlockId, (BlockHeader, Vec<u8>)>,
}

impl Blocks {
    pub(super) fn ids(&self) -> impl Iterator<Item = BlockId> + '_ {
        self.stored.keys().copied()
    }

    pub(super) fn get(&self, id: BlockId) -> Option<&(BlockHeader, Vec<u8>)> {
        self.stored.get(&id)
    }

    /// Stores `block`. A data block keeps only its header here.
    pub(super) fn put(&mut self, block: Block) {
        let code = if block.id.kind == BlockKind::Data {
            Vec::new()
        } else {
            block.body
        };
        self.stored.insert(block.id, (block.header, code));
    }

    pub(super) fn remove(&mut self, id: BlockId) -> bool {
        self.stored.remove(&id).is_some()
    }
}

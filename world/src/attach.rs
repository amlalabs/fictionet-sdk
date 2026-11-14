/// Why an attach was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
pub enum AttachError {
    /// A sandbox with this name is attached.
    Taken,
    /// The name is empty or longer than 255 bytes.
    BadName,
    /// The world holds the most links or attachments it can. Only an
    /// attach to a [`World`](crate::world::World) fails this way.
    ArenaFull(crate::world::Arena),
}

impl std::fmt::Display for AttachError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AttachError::Taken => f.write_str("name is already attached"),
            AttachError::BadName => f.write_str("name must be 1 to 255 bytes"),
            AttachError::ArenaFull(arena) => {
                write!(f, "the world's {arena:?} arena is full")
            }
        }
    }
}

impl std::error::Error for AttachError {}

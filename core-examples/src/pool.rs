//! An example engine on a pool, whose connections own the buffers they
//! were opened with.
//!
//! This is the shape TCP's connections take: whoever opens a connection
//! hands over its receive and send buffers with the command, the engine
//! keeps them in the connection's row in its pool, and closing the
//! connection hands them back. The engine has no buffer pool of its own and
//! no buffer size in its type; the buffer type is any `B: AsMut<[u8]>`, so
//! the caller picks a borrowed slice, an array, or a boxed slice.

use fictionet_core::pool::Pool;

/// One connection: the two buffers it was opened with, and how much of the
/// receive buffer is filled.
#[derive(Debug)]
pub struct Connection<B> {
    receive: B,
    send: B,
    filled: usize,
}

/// The two buffers a connection was opened with.
#[derive(Debug, PartialEq, Eq)]
pub struct Buffers<B> {
    /// The receive buffer.
    pub receive: B,
    /// The send buffer.
    pub send: B,
}

/// Connections in a pool the caller provides.
#[derive(Debug)]
pub struct Connections<B, P> {
    rows: P,
    marker: core::marker::PhantomData<B>,
}

impl<B: AsMut<[u8]>, P: Pool<Connection<B>>> Connections<B, P> {
    /// An engine over the caller's pool of connections.
    pub const fn new(rows: P) -> Self {
        Self {
            rows,
            marker: core::marker::PhantomData,
        }
    }

    /// Opens a connection on the two buffers handed over.
    ///
    /// # Errors
    ///
    /// The two buffers, unchanged, when the pool has no room.
    pub fn open(&mut self, buffers: Buffers<B>) -> Result<P::Handle, Buffers<B>> {
        match self.rows.take(Connection {
            receive: buffers.receive,
            send: buffers.send,
            filled: 0,
        }) {
            Ok(handle) => Ok(handle),
            Err(row) => Err(Buffers {
                receive: row.receive,
                send: row.send,
            }),
        }
    }

    /// Copies `data` into the connection's receive buffer after what is
    /// there, and says how many octets fit.
    pub fn arrive(&mut self, connection: &P::Handle, data: &[u8]) -> usize {
        let Some(row) = self.rows.get_mut(connection) else {
            return 0;
        };
        let window: &mut [u8] = row.receive.as_mut();
        let mut copied = 0;
        while copied < data.len() && row.filled < window.len() {
            window[row.filled] = data[copied];
            row.filled += 1;
            copied += 1;
        }
        copied
    }

    /// Closes the connection. Its two buffers go back to whoever opened it.
    pub fn close(&mut self, connection: P::Handle) -> Option<Buffers<B>> {
        match self.rows.give(connection) {
            Some(row) => Some(Buffers {
                receive: row.receive,
                send: row.send,
            }),
            None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Buffers, Connection, Connections};
    use fictionet_core::pool::{FreeList, Slot};

    #[test]
    fn buffers_come_with_the_open_and_go_back_on_close() {
        let mut first = [0_u8; 4];
        let mut second = [0_u8; 8];
        let (mut a, mut b) = ([0_u8; 4], [0_u8; 8]);
        let mut slots: [Slot<Connection<&mut [u8]>>; 1] = [const { Slot::empty() }; 1];
        let mut engine = Connections::new(FreeList::new(&mut slots[..]));
        let opened = engine.open(Buffers {
            receive: &mut first[..],
            send: &mut second[..],
        });
        let connection = opened.expect("room");
        assert_eq!(engine.arrive(&connection, &[1, 2, 3, 4, 5]), 4);
        // No room for a second connection: its buffers come straight back.
        assert!(
            engine
                .open(Buffers {
                    receive: &mut a[..],
                    send: &mut b[..],
                })
                .is_err()
        );
        let back = engine.close(connection).expect("open");
        assert_eq!(back.receive, [1, 2, 3, 4]);
        assert_eq!(back.send.len(), 8);
        assert!(engine.close(connection).is_none());
    }
}

//! What a socket set needs of the caller's memory, from the limits the
//! caller sets: one count per arena, each arena of one type.
//!
//! The caller makes each arena once, of at least these lengths, and hands
//! them to the set's constructor, which cuts every row's buffers and run
//! tables from them; the set allocates nothing after.

/// The limits of a socket set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SocketConfig {
    /// Tells this set's handles from another's: give each set whose handles
    /// may meet another's a distinct one.
    pub id: u32,
    /// The TCP layer's limits; zero connections for no TCP sockets.
    pub tcp: fictionet_layer_tcp::Config,
    /// The UDP layer's limits; zero sockets for no UDP sockets.
    pub udp: fictionet_layer_udp::Config,
}

/// What a [`SocketConfig`] needs: the length of each arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SocketLayout {
    /// TCP rows, one per connection.
    pub tcp_rows: usize,
    /// TCP entries, one per row.
    pub tcp_entries: usize,
    /// Octets of every TCP row's two buffers.
    pub tcp_bytes: usize,
    /// Runs of every TCP row's three run tables: early text, the
    /// scoreboard, and the boundaries of sent packets.
    pub tcp_runs: usize,
    /// Places for the resets the TCP layer owes.
    pub tcp_owed: usize,
    /// UDP rows, one per socket.
    pub udp_rows: usize,
    /// UDP entries, one per row.
    pub udp_entries: usize,
    /// Entries of every UDP row's two queues.
    pub udp_meta: usize,
    /// Octets of every UDP row's two queues.
    pub udp_bytes: usize,
}

/// Why a configuration has no layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// A limit the layers refuse: no reset place, a TCP buffer over
    /// `MAX_HALF`, no UDP queue entry, or a UDP queue under
    /// `MIN_RECEIVE_BUFFER` octets.
    InvalidConfig,
    /// An arena's length does not fit a `usize`.
    Overflow,
}

/// `a + b`, or `None` past `usize::MAX`.
#[must_use]
pub const fn add(a: usize, b: usize) -> Option<usize> {
    if a > usize::MAX - b {
        None
    } else {
        Some(a + b)
    }
}

/// `a * b`, or `None` past `usize::MAX`.
#[must_use]
pub const fn mul(a: usize, b: usize) -> Option<usize> {
    if (a != 0) && (b > usize::MAX / a) {
        None
    } else {
        Some(a * b)
    }
}

/// The runs of one TCP row: its early text, its scoreboard and its sent
/// packets' boundaries.
#[must_use]
pub const fn tcp_row_runs(cfg: &fictionet_layer_tcp::Config) -> Option<usize> {
    match add(cfg.early_runs, cfg.runs) {
        Some(n) => add(n, fictionet_layer_tcp::flight_runs_for(cfg.send_bytes)),
        None => None,
    }
}

/// What `cfg` needs.
///
/// # Errors
///
/// `InvalidConfig` for limits the layers refuse, `Overflow` when an
/// arena's length does not fit a `usize`.
pub const fn socket_layout(cfg: &SocketConfig) -> Result<SocketLayout, LayoutError> {
    let t = &cfg.tcp;
    let u = &cfg.udp;
    if (t.resets == 0)
        | (t.receive_bytes > fictionet_layer_tcp::MAX_HALF)
        | (t.send_bytes > fictionet_layer_tcp::MAX_HALF)
        | (u.entries == 0)
        | (u.payload_bytes < fictionet_layer_udp::MIN_RECEIVE_BUFFER)
    {
        return Err(LayoutError::InvalidConfig);
    }
    let Some(per_row_bytes) = add(t.receive_bytes, t.send_bytes) else {
        return Err(LayoutError::Overflow);
    };
    let Some(tcp_bytes) = mul(t.connections, per_row_bytes) else {
        return Err(LayoutError::Overflow);
    };
    let Some(per_row_runs) = tcp_row_runs(t) else {
        return Err(LayoutError::Overflow);
    };
    let Some(tcp_runs) = mul(t.connections, per_row_runs) else {
        return Err(LayoutError::Overflow);
    };
    let Some(queues) = mul(2, u.sockets) else {
        return Err(LayoutError::Overflow);
    };
    let Some(udp_meta) = mul(queues, u.entries) else {
        return Err(LayoutError::Overflow);
    };
    let Some(udp_bytes) = mul(queues, u.payload_bytes) else {
        return Err(LayoutError::Overflow);
    };
    Ok(SocketLayout {
        tcp_rows: t.connections,
        tcp_entries: t.connections,
        tcp_bytes,
        tcp_runs,
        tcp_owed: t.resets,
        udp_rows: u.sockets,
        udp_entries: u.sockets,
        udp_meta,
        udp_bytes,
    })
}

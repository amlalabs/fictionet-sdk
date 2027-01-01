//! The secrets a network is made with.

use core::fmt;

/// Six random values that make a network hard to attack.
///
/// Port numbers and other numbers in the packets are computed from them, so that
/// a stranger can't guess them and slip packets into your connections.
///
/// Draw 32 bytes for each field from a secure random source, such as the
/// `getrandom` crate or your machine's random number generator:
///
/// ```
/// use fictionet_net::Secrets;
///
/// fn secrets() -> Result<Secrets, getrandom::Error> {
///     let random = || {
///         let mut bytes = [0; 32];
///         getrandom::fill(&mut bytes).map(|()| bytes)
///     };
///     Ok(Secrets {
///         tcp_sequence_numbers: random()?,
///         tcp_ports: random()?,
///         udp_ports: random()?,
///         ipv4_identifications: random()?,
///         neighbor_times: random()?,
///         duplicate_address_nonces: random()?,
///     })
/// }
/// # secrets()?;
/// # Ok::<(), getrandom::Error>(())
/// ```
///
/// # New ones for every network and every start
///
/// Never store them, and never give two networks the same. A network that starts
/// again with the same secrets uses the same numbers again: some at once, the
/// others when its clock shows the same time. Whoever saw them can predict the new
/// ones, and pieces of two different packets can be put together into one wrong
/// packet.
///
/// Fixed values such as `[1; 32]` are for tests, which then run the same way each
/// time.
pub struct Secrets {
    /// Hides the number that each TCP connection starts counting its bytes from
    /// (RFC 6528).
    pub tcp_sequence_numbers: [u8; 32],
    /// Picks the port when you `connect` from
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any) (RFC 6056).
    pub tcp_ports: [u8; 32],
    /// Picks the port when you bind a UDP socket to
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any) (RFC 6056).
    pub udp_ports: [u8; 32],
    /// Hides the numbers by which the pieces of a packet that was cut are put
    /// together, for IPv4 and for IPv6 (RFC 6864, RFC 7739).
    pub ipv4_identifications: [u8; 32],
    /// Picks the random waiting times with which IPv6 looks for other machines on
    /// the cable (RFC 4861).
    pub neighbor_times: [u8; 32],
    /// Marks the questions by which IPv6 finds out whether its address is taken
    /// (RFC 7527).
    pub duplicate_address_nonces: [u8; 32],
}

/// Shows none of the values.
impl fmt::Debug for Secrets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Secrets").finish_non_exhaustive()
    }
}

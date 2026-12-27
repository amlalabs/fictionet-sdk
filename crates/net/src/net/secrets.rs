//! The secrets a network is made with.

use core::fmt;

/// The secrets of a network. Each field needs its own 32 fresh random
/// octets, which the program draws from its platform's secure randomness.
///
/// ```
/// use fictionet_net::Secrets;
///
/// fn secrets<E>(mut random: impl FnMut() -> Result<[u8; 32], E>) -> Result<Secrets, E> {
///     Ok(Secrets {
///         tcp_sequence_numbers: random()?,
///         tcp_ports: random()?,
///         udp_ports: random()?,
///         ipv4_identifications: random()?,
///         neighbor_times: random()?,
///         duplicate_address_nonces: random()?,
///     })
/// }
/// # let _ = secrets(|| Ok::<_, ()>([1; 32]));
/// ```
///
/// One left out does not compile:
///
/// ```compile_fail,E0063
/// let _ = fictionet_net::Secrets {
///     tcp_sequence_numbers: [1; 32],
///     tcp_ports: [2; 32],
///     ipv4_identifications: [4; 32],
///     neighbor_times: [5; 32],
///     duplicate_address_nonces: [6; 32],
/// };
/// ```
pub struct Secrets {
    /// Hides TCP's initial sequence numbers (RFC 6528).
    pub tcp_sequence_numbers: [u8; 32],
    /// Picks TCP's ephemeral ports (RFC 6056).
    pub tcp_ports: [u8; 32],
    /// Picks UDP's ephemeral ports (RFC 6056).
    pub udp_ports: [u8; 32],
    /// Hides IPv4's Identifications (RFC 6864).
    pub ipv4_identifications: [u8; 32],
    /// Picks Neighbor Discovery's random times (RFC 4861).
    pub neighbor_times: [u8; 32],
    /// Makes the nonces of duplicate address detection (RFC 7527).
    pub duplicate_address_nonces: [u8; 32],
}

/// Shows none of the octets.
impl fmt::Debug for Secrets {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Secrets").finish_non_exhaustive()
    }
}

//! What a congestion controller is told and what it answers.

use fictionet_core::{Fork, Time};

use super::rtt::Rtt;

/// What the recovery machine knows when it calls its controller.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flight {
    /// bytes_in_flight. In [`Controller::sent`] it does not yet count the
    /// packet being sent. In [`Controller::acked`] and
    /// [`Controller::lost`] the packet is already taken off.
    pub in_flight: u64,
    /// True while the sender has less to send than the window allows, or
    /// is held by flow control (RFC 9002 section 7.8).
    pub limited: bool,
    /// The round-trip time estimate.
    pub rtt: Rtt,
    /// The round-trip sample the acknowledgment being handled gave, if it
    /// gave one.
    pub sample: Option<u64>,
}

/// One packet that counted toward bytes in flight, as its controller sees
/// it when the packet is acknowledged or lost.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Flown<M> {
    /// When it was sent.
    pub sent: Time,
    /// Its size.
    pub bytes: u64,
    /// What the controller noted when it was sent.
    pub mark: M,
}

/// A congestion controller: the part of RFC 9002 Appendix B that decides
/// the window. The recovery machine keeps bytes in flight, finds the lost
/// packets, and finds persistent congestion. It tells the controller, and
/// the controller keeps the window.
///
/// Only packets that count toward bytes in flight are reported.
pub trait Controller {
    /// What it notes about a packet when the packet is sent, and is given
    /// back when the packet is acknowledged or lost.
    type Mark: Copy + core::fmt::Debug + Fork;

    /// A packet of `bytes` bytes was sent.
    fn sent(&mut self, now: Time, bytes: u64, flight: &Flight) -> Self::Mark;

    /// A packet was acknowledged (`OnPacketAcked`). Called once for each
    /// packet an ACK frame newly acknowledges, lowest packet number first,
    /// after the losses that frame showed.
    fn acked(&mut self, now: Time, packet: &Flown<Self::Mark>, flight: &Flight);

    /// A packet was declared lost. Called once for each, lowest packet
    /// number first, before [`Controller::congestion`].
    fn lost(&mut self, now: Time, packet: &Flown<Self::Mark>, flight: &Flight);

    /// Congestion was seen (`OnCongestionEvent`): packets were lost, the
    /// last of them sent at `sent`, or the peer reported an ECN-CE mark
    /// while acknowledging a packet sent at `sent`.
    fn congestion(&mut self, now: Time, sent: Time, flight: &Flight);

    /// The losses just reported establish persistent congestion (RFC 9002
    /// section 7.6).
    fn persistent(&mut self, now: Time, flight: &Flight);

    /// Every packet of one ACK frame has been reported.
    fn ack_end(&mut self, now: Time, flight: &Flight);

    /// congestion_window: the most bytes that may be in flight.
    fn window(&self) -> u64;

    /// The rate to send at, in bytes per second, when the controller sets
    /// one.
    fn pace(&self) -> Option<u64>;
}

/// The least max_datagram_size, RFC 9002 Appendix B.2.
pub(crate) const LEAST_DATAGRAM: u16 = 1200;

/// kInitialWindow for a datagram size, RFC 9002 section 7.2: ten
/// datagrams, limited to the larger of 14,720 bytes and two datagrams.
pub(crate) fn initial_window(datagram: u64) -> u64 {
    datagram
        .saturating_mul(10)
        .min(datagram.saturating_mul(2).max(14_720))
}

/// kMinimumWindow for a datagram size: two datagrams.
pub(crate) fn minimum_window(datagram: u64) -> u64 {
    datagram.saturating_mul(2)
}

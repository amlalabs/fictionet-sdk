//! Logic for controlling the rate at which data is sent

use crate::connection::RttEstimator;
use crate::Instant;
use fictionet_buf::Fork;
use std::sync::Arc;

mod bbr;
mod cubic;
mod new_reno;

pub use bbr::{Bbr, BbrConfig};
pub use cubic::{Cubic, CubicConfig};
pub use new_reno::{NewReno, NewRenoConfig};

/// A congestion controller: one of the three this crate has
///
/// A fork goes on as the original would under the same events.
#[derive(Debug, Clone, Fork)]
pub enum Controller {
    /// NewReno (RFC 9002 section 7)
    NewReno(NewReno),
    /// CUBIC (RFC 9438)
    Cubic(Cubic),
    /// BBR, boxed since it keeps far more state than the others
    Bbr(Box<Bbr>),
}

impl Controller {
    /// One or more packets were just sent
    pub fn on_sent(&mut self, now: Instant, bytes: u64, last_packet_number: u64) {
        match self {
            Self::NewReno(_) | Self::Cubic(_) => {}
            Self::Bbr(bbr) => bbr.on_sent(now, bytes, last_packet_number),
        }
    }

    /// Packet deliveries were confirmed
    ///
    /// `app_limited` indicates whether the connection was blocked on outgoing
    /// application data prior to receiving these acknowledgements.
    pub fn on_ack(
        &mut self,
        now: Instant,
        sent: Instant,
        bytes: u64,
        app_limited: bool,
        rtt: &RttEstimator,
    ) {
        match self {
            Self::NewReno(reno) => reno.on_ack(now, sent, bytes, app_limited, rtt),
            Self::Cubic(cubic) => cubic.on_ack(now, sent, bytes, app_limited, rtt),
            Self::Bbr(bbr) => bbr.on_ack(now, sent, bytes, app_limited, rtt),
        }
    }

    /// Packets are acked in batches, all with the same `now` argument. This indicates one of those batches has completed.
    pub fn on_end_acks(
        &mut self,
        now: Instant,
        in_flight: u64,
        app_limited: bool,
        largest_packet_num_acked: Option<u64>,
    ) {
        match self {
            Self::NewReno(_) | Self::Cubic(_) => {}
            Self::Bbr(bbr) => {
                bbr.on_end_acks(now, in_flight, app_limited, largest_packet_num_acked)
            }
        }
    }

    /// Packets were deemed lost or marked congested
    ///
    /// `in_persistent_congestion` indicates whether all packets sent within the persistent
    /// congestion threshold period ending when the most recent packet in this batch was sent were
    /// lost.
    /// `lost_bytes` indicates how many bytes were lost. This value will be 0 for ECN triggers.
    pub fn on_congestion_event(
        &mut self,
        now: Instant,
        sent: Instant,
        is_persistent_congestion: bool,
        lost_bytes: u64,
    ) {
        match self {
            Self::NewReno(reno) => {
                reno.on_congestion_event(now, sent, is_persistent_congestion, lost_bytes)
            }
            Self::Cubic(cubic) => {
                cubic.on_congestion_event(now, sent, is_persistent_congestion, lost_bytes)
            }
            Self::Bbr(bbr) => {
                bbr.on_congestion_event(now, sent, is_persistent_congestion, lost_bytes)
            }
        }
    }

    /// The known MTU for the current network path has been updated
    pub fn on_mtu_update(&mut self, new_mtu: u16) {
        match self {
            Self::NewReno(reno) => reno.on_mtu_update(new_mtu),
            Self::Cubic(cubic) => cubic.on_mtu_update(new_mtu),
            Self::Bbr(bbr) => bbr.on_mtu_update(new_mtu),
        }
    }

    /// Number of ack-eliciting bytes that may be in flight
    pub fn window(&self) -> u64 {
        match self {
            Self::NewReno(reno) => reno.window(),
            Self::Cubic(cubic) => cubic.window(),
            Self::Bbr(bbr) => bbr.window(),
        }
    }

    /// Implementation-specific metrics used to populate `qlog` traces when they are enabled
    pub fn metrics(&self) -> ControllerMetrics {
        match self {
            Self::NewReno(reno) => reno.metrics(),
            Self::Cubic(cubic) => cubic.metrics(),
            Self::Bbr(bbr) => bbr.metrics(),
        }
    }

    /// Initial congestion window
    pub fn initial_window(&self) -> u64 {
        match self {
            Self::NewReno(reno) => reno.initial_window(),
            Self::Cubic(cubic) => cubic.initial_window(),
            Self::Bbr(bbr) => bbr.initial_window(),
        }
    }
}

/// Common congestion controller metrics
#[derive(Default)]
#[non_exhaustive]
pub struct ControllerMetrics {
    /// Congestion window (bytes)
    pub congestion_window: u64,
    /// Slow start threshold (bytes)
    pub ssthresh: Option<u64>,
    /// Pacing rate (bits/s)
    pub pacing_rate: Option<u64>,
}

/// Which controller a connection's paths run, and its configuration
///
/// The configuration is shared by every controller made from it, and
/// never written once they are.
#[derive(Debug, Clone)]
pub enum ControllerConfig {
    /// NewReno
    NewReno(Arc<NewRenoConfig>),
    /// CUBIC, the default
    Cubic(Arc<CubicConfig>),
    /// BBR
    Bbr(Arc<BbrConfig>),
}

impl ControllerConfig {
    /// Construct a fresh controller using the connection's entropy source.
    /// Only BBR draws from it.
    pub(crate) fn build(
        &self,
        now: Instant,
        current_mtu: u16,
        rng: &mut dyn rand::Rng,
    ) -> Controller {
        match self {
            Self::NewReno(config) => {
                Controller::NewReno(NewReno::new(config.clone(), now, current_mtu))
            }
            Self::Cubic(config) => Controller::Cubic(Cubic::new(config.clone(), now, current_mtu)),
            Self::Bbr(config) => {
                Controller::Bbr(Box::new(Bbr::new(config.clone(), current_mtu, rng)))
            }
        }
    }
}

impl Default for ControllerConfig {
    fn default() -> Self {
        Self::Cubic(Arc::new(CubicConfig::default()))
    }
}

const BASE_DATAGRAM_SIZE: u64 = 1200;

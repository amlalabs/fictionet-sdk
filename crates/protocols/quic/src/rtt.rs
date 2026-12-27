//! RFC 9002 path estimates and connection-lifetime-aware probe timers.

use fictionet_core::rtt::{TimerOutcome, maximum, minimum};
use fictionet_core::{Fold, Table};

/// The packet number space of an acknowledgment or timer.
#[derive(Clone, Copy)]
pub enum Space {
    /// Initial packets.
    Initial,
    /// Handshake packets.
    Handshake,
    /// 0-RTT and 1-RTT packets.
    Application,
}

const fn is_application(space: Space) -> bool {
    matches!(space, Space::Application)
}

/// A remembered initial estimate and a positive clock resolution, in milliseconds.
pub struct Config {
    initial_rtt: u64,
    granularity: u64,
}

impl Config {
    /// Reject a zero timer resolution.
    #[must_use]
    pub const fn new(initial_rtt: u64, granularity: u64) -> Option<Self> {
        if granularity == 0 {
            return None;
        }
        Some(Self {
            initial_rtt,
            granularity,
        })
    }
}

impl Default for Config {
    fn default() -> Self {
        Self {
            initial_rtt: 333,
            granularity: 1,
        }
    }
}

/// The two optional ACK-delay policies from RFC 9002 section 5.3.
pub struct Choice {
    /// Treat the ACK delay of an Initial ACK as zero.
    pub ignore_initial_delay: bool,
    /// Before the handshake is confirmed, leave the smoothed RTT and its
    /// variation unchanged when the ACK delay would take a sample below the
    /// minimum RTT.
    pub skip_undercut: bool,
}

/// Transmission facts retained by the engine in one packet number space.
pub struct Packet {
    /// The path the packet was sent on.
    pub path: u64,
    /// When it was sent, in milliseconds.
    pub sent_at: u64,
    /// Whether it is ack-eliciting.
    pub eliciting: bool,
}

/// Whether processing an ACK waited for its decryption keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Keys {
    /// The keys were there when the ACK arrived.
    Available,
    /// Processing waited for the keys.
    Awaited,
}

/// Whether the handshake is confirmed (RFC 9001 section 4.1.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Confirmation {
    /// Not confirmed yet.
    Unconfirmed,
    /// Confirmed.
    Confirmed,
}

/// Which end of the connection this endpoint is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// The client.
    Client,
    /// The server.
    Server,
}

/// Whether a client knows the server has completed address validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeerValidation {
    /// Not known yet.
    Pending,
    /// The server has completed it.
    Complete,
}

/// One ACK frame's facts and the sent packets it newly acknowledges.
pub struct Ack<'a, const N: usize> {
    /// The packet number space the ACK acknowledges.
    pub space: Space,
    /// The path a sample must come from: the largest acknowledged packet
    /// gives a sample only if it was sent on this path.
    pub path: u64,
    /// The frame's Largest Acknowledged field.
    pub largest: u64,
    /// RFC 9002 Appendix A.7 `newly_acked_packets`: the engine's own sent
    /// records, keyed by packet number, that this ACK acknowledges for the
    /// first time. The engine finds them once while walking the ACK ranges
    /// against its sent history and removing them.
    pub newly: &'a Table<u64, Packet, N>,
    /// When the ACK arrived, in milliseconds.
    pub received_at: u64,
    /// When the engine processed it, in milliseconds.
    pub processed_at: u64,
    /// Whether processing waited for decryption keys. Before the handshake
    /// is confirmed, a sample after waiting ends at `received_at`, not
    /// `processed_at`.
    pub keys: Keys,
    /// Whether the handshake is confirmed.
    pub confirmation: Confirmation,
    /// The decoded ACK delay in milliseconds, retaining wide scaled values.
    pub delay: u128,
    /// The peer's `max_ack_delay` in milliseconds. Once the handshake is
    /// confirmed, the ACK delay used is at most this.
    pub max_ack_delay: u64,
    /// Which end this endpoint is.
    pub role: Role,
    /// Whether a client knows the server has completed address validation.
    pub peer_validation: PeerValidation,
}

/// The highest-numbered newly acknowledged packet seen so far.
struct Top {
    number: u64,
    path: u64,
    sent_at: u64,
}

/// What one pass over the newly acknowledged packets yields.
struct Acknowledged {
    eliciting: bool,
    top: Option<Top>,
}

struct Newly;

impl Fold<u64, Packet, Acknowledged> for Newly {
    fn row(&self, acc: Acknowledged, key: &u64, packet: &Packet) -> Acknowledged {
        let eliciting = acc.eliciting | packet.eliciting;
        let top = match acc.top {
            Some(top) if *key <= top.number => top,
            _ => Top {
                number: *key,
                path: packet.path,
                sent_at: packet.sent_at,
            },
        };
        Acknowledged {
            eliciting,
            top: Some(top),
        }
    }
}

fn sample<const N: usize>(ack: &Ack<'_, N>, acknowledged: &Acknowledged) -> Option<u64> {
    if ack.received_at > ack.processed_at {
        return None;
    }
    if !acknowledged.eliciting {
        return None;
    }
    let Some(top) = &acknowledged.top else {
        return None;
    };
    if top.number != ack.largest {
        return None;
    }
    if top.path != ack.path {
        return None;
    }
    if ack.received_at < top.sent_at {
        return None;
    }
    let confirmation = ack.confirmation;
    let keys = ack.keys;
    if matches!(confirmation, Confirmation::Unconfirmed) & matches!(keys, Keys::Awaited) {
        Some(ack.received_at - top.sent_at)
    } else {
        Some(ack.processed_at - top.sent_at)
    }
}

/// One path's estimates, in milliseconds, and the shared PTO backoff.
#[derive(Clone, Copy)]
pub struct Quic {
    sampled: bool,
    latest: u64,
    minimum: u64,
    smoothed: u64,
    variation: u64,
    count: u8,
}

fn used_delay(choice: &Choice, space: Space, confirmed: bool, delay: u128, cap: u64) -> u128 {
    let initial = matches!(space, Space::Initial);
    if initial & choice.ignore_initial_delay {
        return 0;
    }
    if confirmed {
        minimum(delay, u128::from(cap))
    } else {
        delay
    }
}

const fn adjusted_value(sample: u64, gap: u64, delay: u128) -> u64 {
    if delay <= gap as u128 {
        sample - delay as u64
    } else {
        sample
    }
}

impl Quic {
    /// Start a fresh path, using 333 ms or a remembered same-network RTT.
    #[must_use]
    pub const fn new(cfg: &Config) -> Self {
        Self {
            sampled: false,
            latest: 0,
            minimum: 0,
            smoothed: cfg.initial_rtt,
            variation: (cfg.initial_rtt as u128).div_ceil(2) as u64,
            count: 0,
        }
    }

    fn update(
        mut before: Self,
        choice: &Choice,
        space: Space,
        confirmed: bool,
        sample: u64,
        delay: u128,
        cap: u64,
    ) -> Self {
        before.latest = sample;
        if !before.sampled {
            before.sampled = true;
            before.minimum = sample;
            before.smoothed = sample;
            before.variation = sample / 2;
            return before;
        }
        before.minimum = minimum(u128::from(before.minimum), u128::from(sample)) as u64;
        let used = used_delay(choice, space, confirmed, delay, cap);
        let gap = sample - before.minimum;
        if !confirmed & choice.skip_undercut & (used > u128::from(gap)) {
            return before;
        }
        let value = adjusted_value(sample, gap, used);
        Self::average(before, value)
    }

    const fn average(mut before: Self, value: u64) -> Self {
        let difference = if before.smoothed < value {
            value - before.smoothed
        } else {
            before.smoothed - value
        };
        before.variation = ((3 * before.variation as u128 + difference as u128) / 4) as u64;
        before.smoothed = ((7 * before.smoothed as u128 + value as u128) / 8) as u64;
        before
    }

    fn sample_update(
        before: Self,
        choice: &Choice,
        space: Space,
        confirmed: bool,
        sample: Option<u64>,
        delay: u128,
        max_ack_delay: u64,
    ) -> Self {
        match sample {
            None => before,
            Some(value) => Self::update(
                before,
                choice,
                space,
                confirmed,
                value,
                delay,
                max_ack_delay,
            ),
        }
    }

    /// Admit a sample from actual ACK history and apply the validation-aware reset.
    #[must_use]
    pub fn receive<const N: usize>(before: Self, choice: &Choice, ack: &Ack<'_, N>) -> Self {
        let acknowledged = ack.newly.fold(
            &Newly,
            Acknowledged {
                eliciting: false,
                top: None,
            },
        );
        let confirmation = ack.confirmation;
        let confirmed = matches!(confirmation, Confirmation::Confirmed);
        let mut next = Self::sample_update(
            before,
            choice,
            ack.space,
            confirmed,
            sample(ack, &acknowledged),
            ack.delay,
            ack.max_ack_delay,
        );
        let role = ack.role;
        let peer_validation = ack.peer_validation;
        if acknowledged.top.is_some()
            & (matches!(role, Role::Server) | matches!(peer_validation, PeerValidation::Complete))
        {
            next.count = 0;
        }
        next
    }

    /// Discarding Initial or Handshake keys shows progress: clear the backoff.
    #[must_use]
    pub const fn discard_keys(mut before: Self) -> Self {
        before.count = 0;
        before
    }

    /// Refresh the minimum from the engine's newest actual RTT observation.
    #[must_use]
    pub const fn refresh_minimum(mut before: Self, newest: u64) -> Self {
        before.minimum = newest;
        before
    }

    /// The latest unadjusted sample, once one has been admitted.
    #[must_use]
    pub const fn latest_rtt(&self) -> Option<u64> {
        if self.sampled {
            Some(self.latest)
        } else {
            None
        }
    }

    /// The unadjusted minimum, once a sample has been admitted.
    #[must_use]
    pub const fn minimum_rtt(&self) -> Option<u64> {
        if self.sampled {
            Some(self.minimum)
        } else {
            None
        }
    }

    /// The moving average, or the initial estimate before the first sample.
    #[must_use]
    pub const fn smoothed_rtt(&self) -> u64 {
        self.smoothed
    }

    /// The moving deviation used by loss detection and PTO.
    #[must_use]
    pub const fn rtt_variation(&self) -> u64 {
        self.variation
    }

    /// Retain every backoff distinguishable before a representable idle deadline.
    #[must_use]
    pub const fn expire(mut before: Self) -> Self {
        if before.count < 64 {
            before.count += 1;
        }
        before
    }

    /// The unbacked period for recovery observers and persistent-congestion rules.
    #[must_use]
    pub fn base_pto(&self, cfg: &Config, space: Space, confirmed: bool, cap: u64) -> u128 {
        let base = u128::from(self.smoothed)
            + maximum(4 * u128::from(self.variation), u128::from(cfg.granularity));
        let application = matches!(space, Space::Application);
        if application & confirmed {
            return base + u128::from(cap);
        }
        base
    }

    /// Return an exact pre-idle probe deadline or the connection's idle expiry.
    #[must_use]
    pub fn pto(
        &self,
        cfg: &Config,
        space: Space,
        confirmed: bool,
        cap: u64,
        idle: u64,
        start: u64,
    ) -> TimerOutcome {
        if start >= idle {
            return TimerOutcome::Lifetime(idle);
        }
        let base = self.base_pto(cfg, space, confirmed, cap);
        if self.count >= 64 {
            return TimerOutcome::Lifetime(idle);
        }
        let factor = 1u128 << self.count;
        let room = u128::from(idle - start - 1);
        if base > room / factor {
            return TimerOutcome::Lifetime(idle);
        }
        TimerOutcome::Deadline((u128::from(start) + base * factor) as u64)
    }

    /// Preserve loss-timer priority, then select the earliest eligible space.
    #[must_use]
    pub fn arm(
        &self,
        cfg: &Config,
        confirmed: bool,
        cap: u64,
        loss: Option<u64>,
        candidates: &Table<Space, u64, 3>,
        idle: u64,
    ) -> Option<ArmOutcome> {
        if loss.is_some() {
            return None;
        }
        candidates.fold(
            &Arm {
                state: self,
                cfg,
                confirmed,
                cap,
                idle,
            },
            None,
        )
    }
}

/// An eligible space's probe deadline or the connection's idle expiry.
pub enum ArmOutcome {
    /// The earliest probe deadline among the eligible spaces.
    Deadline {
        /// The space whose probe fires first.
        space: Space,
        /// When it fires, in milliseconds.
        time: u64,
    },
    /// No eligible space has a probe before the idle deadline, which is at
    /// this time.
    Lifetime(u64),
}

struct Arm<'a> {
    state: &'a Quic,
    cfg: &'a Config,
    confirmed: bool,
    cap: u64,
    idle: u64,
}

impl Fold<Space, u64, Option<ArmOutcome>> for Arm<'_> {
    fn row(&self, acc: Option<ArmOutcome>, space: &Space, last: &u64) -> Option<ArmOutcome> {
        let application = is_application(*space);
        if application & !self.confirmed {
            return acc;
        }
        let next = self
            .state
            .pto(self.cfg, *space, self.confirmed, self.cap, self.idle, *last);
        match next {
            TimerOutcome::Lifetime(time) => match acc {
                None => Some(ArmOutcome::Lifetime(time)),
                Some(previous) => Some(previous),
            },
            TimerOutcome::Deadline(time) => match acc {
                Some(ArmOutcome::Deadline {
                    space: old,
                    time: earlier,
                }) if earlier <= time => Some(ArmOutcome::Deadline {
                    space: old,
                    time: earlier,
                }),
                _ => Some(ArmOutcome::Deadline {
                    space: *space,
                    time,
                }),
            },
        }
    }
}

/// Decode a valid QUIC ACK delay without narrowing its scaled value.
#[must_use]
pub const fn decode_ack_delay(exponent: u8, field: u64) -> Option<u128> {
    if exponent > 20 {
        return None;
    }
    if field >= 4_611_686_018_427_387_904 {
        return None;
    }
    Some((field as u128 * (1u128 << exponent)) / 1000)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn initial(value: u64) -> Quic {
        Quic::new(&Config::new(value, 1).unwrap())
    }

    fn policies() -> Choice {
        Choice {
            ignore_initial_delay: false,
            skip_undercut: false,
        }
    }

    fn observation(newly: &Table<u64, Packet, 2>) -> Ack<'_, 2> {
        Ack {
            space: Space::Handshake,
            path: 1,
            largest: 7,
            newly,
            received_at: 110,
            processed_at: 120,
            keys: Keys::Awaited,
            confirmation: Confirmation::Unconfirmed,
            delay: 0,
            max_ack_delay: 25,
            role: Role::Client,
            peer_validation: PeerValidation::Pending,
        }
    }

    #[test]
    fn variance_uses_the_old_mean_and_delay_cannot_undercut_the_minimum() {
        let first = Quic::update(
            initial(333),
            &policies(),
            Space::Initial,
            false,
            100,
            u128::MAX,
            25,
        );
        assert_eq!(
            (first.latest, first.minimum, first.smoothed, first.variation),
            (100, 100, 100, 50)
        );
        let later = Quic::update(first, &policies(), Space::Application, true, 200, 0, 25);
        assert_eq!((later.smoothed, later.variation), (112, 62));
        let skipped = Quic::update(
            later,
            &Choice {
                ignore_initial_delay: false,
                skip_undercut: true,
            },
            Space::Handshake,
            false,
            20,
            u128::MAX,
            25,
        );
        assert_eq!(
            (
                skipped.latest,
                skipped.minimum,
                skipped.smoothed,
                skipped.variation
            ),
            (20, 20, 112, 62)
        );
        let adjusted = Quic::update(
            skipped,
            &policies(),
            Space::Application,
            true,
            45,
            u128::MAX,
            25,
        );
        assert_eq!(
            (
                adjusted.latest,
                adjusted.minimum,
                adjusted.smoothed,
                adjusted.variation
            ),
            (45, 20, 100, 69)
        );
        let maximum = Quic::update(
            initial(u64::MAX),
            &policies(),
            Space::Initial,
            false,
            u64::MAX,
            0,
            0,
        );
        let maximum = Quic::update(maximum, &policies(), Space::Handshake, true, u64::MAX, 0, 0);
        assert_eq!(maximum.smoothed, u64::MAX);
    }

    #[test]
    fn sample_provenance_and_client_validation_are_derived_from_history() {
        let mut newly = Table::<u64, Packet, 2>::new();
        assert!(
            newly
                .insert(
                    7,
                    Packet {
                        path: 1,
                        sent_at: 10,
                        eliciting: true
                    }
                )
                .is_ok()
        );
        let mut state = Quic::expire(Quic::expire(initial(333)));
        {
            let mut ack = observation(&newly);
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 2));
            ack.peer_validation = PeerValidation::Complete;
            ack.path = 2;
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 0));
        }
        {
            let none = Table::<u64, Packet, 2>::new();
            let ack = observation(&none);
            state = Quic::expire(state);
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 1));
        }
        assert!(
            newly
                .insert(
                    8,
                    Packet {
                        path: 1,
                        sent_at: 50,
                        eliciting: false
                    }
                )
                .is_ok()
        );
        let mut ack = observation(&newly);
        ack.peer_validation = PeerValidation::Complete;
        state = Quic::receive(state, &policies(), &ack);
        assert_eq!((state.latest, state.count), (100, 0));
        ack.largest = 8;
        state = Quic::expire(state);
        state = Quic::receive(state, &policies(), &ack);
        assert_eq!((state.latest, state.count), (60, 0));
        state = Quic::discard_keys(Quic::expire(Quic::expire(state)));
        assert_eq!((state.latest, state.smoothed, state.count), (60, 95, 0));
    }

    #[test]
    fn timers_stop_at_connection_expiry_without_overflow() {
        let cfg = Config::default();
        let mut state = Quic::new(&cfg);
        for _ in 0..54 {
            state = Quic::expire(state);
        }
        assert!(matches!(
            state.pto(&cfg, Space::Initial, false, 0, u64::MAX, 0),
            TimerOutcome::Deadline(18_032_412_907_991_465_984)
        ));
        state = Quic::expire(state);
        assert!(matches!(
            state.pto(&cfg, Space::Initial, false, 0, u64::MAX, 0),
            TimerOutcome::Lifetime(u64::MAX)
        ));
        for _ in 0..100 {
            state = Quic::expire(state);
        }
        assert_eq!(state.count, 64);
        let zero_cfg = Config::new(0, 1).unwrap();
        let zero = Quic::new(&zero_cfg);
        assert!(matches!(
            zero.pto(&zero_cfg, Space::Handshake, false, 0, 100, 98),
            TimerOutcome::Deadline(99)
        ));
        assert!(matches!(
            zero.pto(&zero_cfg, Space::Handshake, false, 0, 100, 99),
            TimerOutcome::Lifetime(100)
        ));
        let huge_cfg = Config::new(u64::MAX, u64::MAX).unwrap();
        let huge = Quic::new(&huge_cfg);
        assert!(matches!(
            huge.pto(&huge_cfg, Space::Application, true, u64::MAX, u64::MAX, 0),
            TimerOutcome::Lifetime(u64::MAX)
        ));
    }

    #[test]
    fn timer_selection_preserves_loss_priority_and_space_order() {
        let cfg = Config::default();
        let state = Quic::new(&cfg);
        let mut candidates = Table::<Space, u64, 3>::new();
        assert!(candidates.insert(Space::Initial, 100).is_ok());
        assert!(candidates.insert(Space::Handshake, 0).is_ok());
        assert!(candidates.insert(Space::Application, 0).is_ok());
        assert!(
            state
                .arm(&cfg, false, 25, Some(5), &candidates, 10000)
                .is_none()
        );
        assert!(matches!(
            state.arm(&cfg, false, 25, None, &candidates, 10000),
            Some(ArmOutcome::Deadline {
                space: Space::Handshake,
                time: 1001
            })
        ));
        assert!(matches!(
            state.arm(&cfg, true, 0, None, &candidates, 10000),
            Some(ArmOutcome::Deadline {
                space: Space::Handshake,
                time: 1001
            })
        ));
        assert!(matches!(
            state.arm(&cfg, true, 25, None, &candidates, 1000),
            Some(ArmOutcome::Lifetime(1000))
        ));
        let refreshed = Quic::refresh_minimum(state, 30);
        assert_eq!((refreshed.minimum, refreshed.smoothed), (30, 333));
    }

    #[test]
    fn acknowledgment_delay_keeps_valid_wide_values_and_rejects_invalid_fields() {
        assert!(Config::new(333, 0).is_none());
        assert_eq!(
            decode_ack_delay(20, 4_611_686_018_427_387_903),
            Some(4_835_703_278_458_516_697_776)
        );
        assert_eq!(decode_ack_delay(21, 1), None);
        assert_eq!(decode_ack_delay(0, 4_611_686_018_427_387_904), None);
        assert_eq!(decode_ack_delay(0, 999), Some(0));
    }
}

//! RFC 9002 path estimates and connection-lifetime-aware probe timers.

use super::{TimerOutcome, maximum, minimum};
use crate::{Matches, Table, table::Fold};

/// The packet number space of an acknowledgment or timer.
#[derive(Clone, Copy)]
pub enum Space {
    Initial,
    Handshake,
    Application,
}

/// A remembered initial estimate and a positive clock resolution, in milliseconds.
pub struct Config {
    initial_rtt: u64,
    granularity: u64,
}

impl Config {
    /// Reject a zero timer resolution.
    pub fn new(initial_rtt: u64, granularity: u64) -> Option<Self> {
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
    pub ignore_initial_delay: bool,
    pub skip_undercut: bool,
}

/// Transmission facts retained by the engine in one packet number space.
pub struct Packet {
    pub path: u64,
    pub sent_at: u64,
    pub eliciting: bool,
}

/// Decoded ACK coverage, prior history, and actual transmission records.
pub struct Ack<'a, const A: usize, const P: usize, const S: usize> {
    pub space: Space,
    pub path: u64,
    pub largest: u64,
    pub numbers: &'a Table<u64, (), A>,
    pub previous: &'a Table<u64, (), P>,
    pub sent: &'a Table<u64, Packet, S>,
    pub received_at: u64,
    pub processed_at: u64,
    pub delayed_for_keys: bool,
    pub confirmed: bool,
    /// The decoded ACK delay in milliseconds, retaining wide scaled values.
    pub delay: u128,
    pub max_ack_delay: u64,
    pub client: bool,
    /// A client knows the server has completed address validation.
    pub peer_validated: bool,
}

struct Number(u64);

impl Matches<u64> for Number {
    fn matches(&self, key: &u64) -> bool {
        self.0 == *key
    }
}

struct Above(u64);

impl Matches<u64> for Above {
    fn matches(&self, key: &u64) -> bool {
        self.0 < *key
    }
}

struct Acknowledged {
    any: bool,
    eliciting: bool,
}

struct Newly<'a, const A: usize, const P: usize> {
    numbers: &'a Table<u64, (), A>,
    previous: &'a Table<u64, (), P>,
}

impl<const A: usize, const P: usize> Fold<u64, Packet, Acknowledged> for Newly<'_, A, P> {
    fn row(&self, acc: Acknowledged, key: &u64, packet: &Packet) -> Acknowledged {
        if self.numbers.find(&Number(*key)).is_none() {
            return acc;
        }
        if self.previous.find(&Number(*key)).is_some() {
            return acc;
        }
        Acknowledged {
            any: true,
            eliciting: acc.eliciting | packet.eliciting,
        }
    }
}

fn sample<const A: usize, const P: usize, const S: usize>(
    ack: &Ack<'_, A, P, S>,
    eliciting: bool,
) -> Option<u64> {
    if ack.received_at > ack.processed_at {
        return None;
    }
    if ack.numbers.find(&Number(ack.largest)).is_none() {
        return None;
    }
    if ack.numbers.find(&Above(ack.largest)).is_some() {
        return None;
    }
    if ack.previous.find(&Number(ack.largest)).is_some() {
        return None;
    }
    if !eliciting {
        return None;
    }
    let at = match ack.sent.find(&Number(ack.largest)) {
        Some(at) => at,
        None => return None,
    };
    let packet = match ack.sent.get(at) {
        Some(packet) => packet,
        None => return None,
    };
    if packet.path != ack.path {
        return None;
    }
    if ack.received_at < packet.sent_at {
        return None;
    }
    if !ack.confirmed & ack.delayed_for_keys {
        Some(ack.received_at - packet.sent_at)
    } else {
        Some(ack.processed_at - packet.sent_at)
    }
}

/// One path's estimates, in milliseconds, and the shared PTO backoff.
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
        minimum(delay, cap as u128)
    } else {
        delay
    }
}

fn adjusted_value(sample: u64, gap: u64, delay: u128) -> u64 {
    if delay <= gap as u128 {
        sample - delay as u64
    } else {
        sample
    }
}

impl Quic {
    /// Start a fresh path, using 333 ms or a remembered same-network RTT.
    pub fn new(cfg: &Config) -> Self {
        Self {
            sampled: false,
            latest: 0,
            minimum: 0,
            smoothed: cfg.initial_rtt,
            variation: ((cfg.initial_rtt as u128 + 1) / 2) as u64,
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
        before.minimum = minimum(before.minimum as u128, sample as u128) as u64;
        let used = used_delay(choice, space, confirmed, delay, cap);
        let gap = sample - before.minimum;
        if !confirmed & choice.skip_undercut & (used > gap as u128) {
            return before;
        }
        let value = adjusted_value(sample, gap, used);
        Self::average(before, value)
    }

    fn average(mut before: Self, value: u64) -> Self {
        let difference = if before.smoothed < value {
            value - before.smoothed
        } else {
            before.smoothed - value
        };
        before.variation = ((3 * before.variation as u128 + difference as u128) / 4) as u64;
        before.smoothed = ((7 * before.smoothed as u128 + value as u128) / 8) as u64;
        before
    }

    /// Admit a sample from actual ACK history and apply the validation-aware reset.
    pub fn receive<const A: usize, const P: usize, const S: usize>(
        before: Self,
        choice: &Choice,
        ack: &Ack<'_, A, P, S>,
    ) -> Self {
        let acknowledged = ack.sent.fold(
            &Newly {
                numbers: ack.numbers,
                previous: ack.previous,
            },
            Acknowledged {
                any: false,
                eliciting: false,
            },
        );
        let mut next = match sample(ack, acknowledged.eliciting) {
            None => before,
            Some(value) => Self::update(
                before,
                choice,
                ack.space,
                ack.confirmed,
                value,
                ack.delay,
                ack.max_ack_delay,
            ),
        };
        if acknowledged.any & (!ack.client | ack.peer_validated) {
            next.count = 0;
        }
        next
    }

    /// Refresh the minimum from the engine's newest actual RTT observation.
    pub fn refresh_minimum(mut before: Self, newest: u64) -> Self {
        before.minimum = newest;
        before
    }

    /// The latest unadjusted sample, once one has been admitted.
    pub fn latest_rtt(&self) -> Option<u64> {
        if self.sampled {
            Some(self.latest)
        } else {
            None
        }
    }

    /// The unadjusted minimum, once a sample has been admitted.
    pub fn minimum_rtt(&self) -> Option<u64> {
        if self.sampled {
            Some(self.minimum)
        } else {
            None
        }
    }

    /// The moving average, or the initial estimate before the first sample.
    pub fn smoothed_rtt(&self) -> u64 {
        self.smoothed
    }

    /// The moving deviation used by loss detection and PTO.
    pub fn rtt_variation(&self) -> u64 {
        self.variation
    }

    /// Retain every backoff distinguishable before a representable idle deadline.
    pub fn expire(mut before: Self) -> Self {
        if before.count < 64 {
            before.count += 1;
        }
        before
    }

    /// The unbacked period for recovery observers and persistent-congestion rules.
    pub fn base_pto(&self, cfg: &Config, space: Space, confirmed: bool, cap: u64) -> u128 {
        let base =
            self.smoothed as u128 + maximum(4 * self.variation as u128, cfg.granularity as u128);
        let application = matches!(space, Space::Application);
        if application & confirmed {
            return base + cap as u128;
        }
        base
    }

    /// Return an exact pre-idle probe deadline or the connection's idle expiry.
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
        if base == 0 {
            return TimerOutcome::Deadline(start);
        }
        if self.count >= 64 {
            return TimerOutcome::Lifetime(idle);
        }
        let factor = 1u128 << self.count;
        let room = (idle - start - 1) as u128;
        if base > room / factor {
            return TimerOutcome::Lifetime(idle);
        }
        TimerOutcome::Deadline((start as u128 + base * factor) as u64)
    }

    /// Preserve loss-timer priority, then select the earliest eligible space.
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
    Deadline { space: Space, time: u64 },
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
        let application = matches!(space, Space::Application);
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
pub fn decode_ack_delay(exponent: u8, field: u64) -> Option<u128> {
    if exponent > 20 {
        return None;
    }
    if field >= 4611686018427387904 {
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

    fn observation<'a>(
        numbers: &'a Table<u64, (), 2>,
        previous: &'a Table<u64, (), 1>,
        sent: &'a Table<u64, Packet, 2>,
    ) -> Ack<'a, 2, 1, 2> {
        Ack {
            space: Space::Handshake,
            path: 1,
            largest: 7,
            numbers,
            previous,
            sent,
            received_at: 110,
            processed_at: 120,
            delayed_for_keys: true,
            confirmed: false,
            delay: 0,
            max_ack_delay: 25,
            client: true,
            peer_validated: false,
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
        let mut numbers = Table::<u64, (), 2>::new();
        assert!(numbers.insert(7, ()).is_ok());
        let mut previous = Table::<u64, (), 1>::new();
        let mut sent = Table::<u64, Packet, 2>::new();
        assert!(
            sent.insert(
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
            let mut ack = observation(&numbers, &previous, &sent);
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 2));
            ack.peer_validated = true;
            ack.path = 2;
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 0));
        }
        assert!(previous.insert(7, ()).is_ok());
        {
            let ack = observation(&numbers, &previous, &sent);
            state = Quic::expire(state);
            state = Quic::receive(state, &policies(), &ack);
            assert_eq!((state.latest, state.count), (100, 1));
        }
        assert!(numbers.insert(8, ()).is_ok());
        let ack = observation(&numbers, &previous, &sent);
        assert!(sample(&ack, true).is_none());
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
            TimerOutcome::Deadline(18032412907991465984)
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
        let zero = Quic {
            count: 64,
            ..initial(0)
        };
        assert!(matches!(
            zero.pto(
                &Config {
                    initial_rtt: 0,
                    granularity: 0
                },
                Space::Handshake,
                false,
                0,
                100,
                99
            ),
            TimerOutcome::Deadline(99)
        ));
        assert!(matches!(
            zero.pto(
                &Config {
                    initial_rtt: 0,
                    granularity: 0
                },
                Space::Handshake,
                false,
                0,
                100,
                100
            ),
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
            decode_ack_delay(20, 4611686018427387903),
            Some(4835703278458516697776)
        );
        assert_eq!(decode_ack_delay(21, 1), None);
        assert_eq!(decode_ack_delay(0, 4611686018427387904), None);
        assert_eq!(decode_ack_delay(0, 999), Some(0));
    }
}

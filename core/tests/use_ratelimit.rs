//! A token-bucket rate limit built from core machines: bursts are bounded,
//! refills keep order, and idle credit is capped.

use core::num::NonZeroU32;
use fictionet_core::{FromIter, SM, Source, Time};

struct Bucket<'a> {
    capacity: u32,
    rate: NonZeroU32,
    period: NonZeroU32,
    credit: u128,
    now: Time,
    held: Option<&'a [u8]>,
    error: Option<&'static str>,
}

impl Bucket<'_> {
    fn new(capacity: u32, rate: u32, period: u32) -> Result<Self, &'static str> {
        if capacity == 0 {
            return Err("empty bucket");
        }
        let rate = NonZeroU32::new(rate).ok_or("zero rate")?;
        let period = NonZeroU32::new(period).ok_or("zero period")?;
        Ok(Self {
            capacity,
            rate,
            period,
            credit: u128::from(capacity) * u128::from(period.get()),
            now: Time(0),
            held: None,
            error: None,
        })
    }

    fn cost(&self) -> u128 {
        self.held.map_or(0, |frame| {
            frame.len() as u128 * u128::from(self.period.get())
        })
    }

    fn advance(&mut self, now: Time) -> Result<(), &'static str> {
        let elapsed = now.0.checked_sub(self.now.0).ok_or("time went backwards")?;
        let capacity = u128::from(self.capacity) * u128::from(self.period.get());
        self.credit = capacity.min(self.credit + u128::from(elapsed) * u128::from(self.rate.get()));
        self.now = now;
        Ok(())
    }

    fn deadline(&self) -> Result<Option<Time>, &'static str> {
        if self.held.is_none() || self.cost() <= self.credit {
            return Ok(None);
        }
        let delay = (self.cost() - self.credit).div_ceil(u128::from(self.rate.get()));
        let delay = u64::try_from(delay).map_err(|_| "delay exceeds time")?;
        self.now
            .0
            .checked_add(delay)
            .map(|at| Some(Time(at)))
            .ok_or("deadline exceeds time")
    }
}

impl<'a> SM<&'a [u8]> for Bucket<'a> {
    fn step<I: Source<&'a [u8]>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.error.is_some() {
            return None;
        }
        let ready = self.held.is_some() && self.cost() <= self.credit;
        if let Err(error) = self.advance(now) {
            self.error = Some(error);
            return None;
        }
        if self.held.is_none() {
            self.held = inputs.next();
            if self
                .held
                .is_some_and(|frame| frame.len() as u128 > u128::from(self.capacity))
            {
                self.error = Some("packet exceeds burst capacity");
                return None;
            }
            if self.held.is_some() {
                return Some(now);
            }
        }
        if !ready && self.held.is_some() && self.cost() <= self.credit {
            return Some(now);
        }
        match self.deadline() {
            Ok(at) => at,
            Err(error) => {
                self.error = Some(error);
                None
            }
        }
    }
}

impl<'a> Source<&'a [u8]> for Bucket<'a> {
    fn next(&mut self) -> Option<&'a [u8]> {
        if self.error.is_some() || self.cost() > self.credit {
            return None;
        }
        self.credit -= self.cost();
        self.held.take()
    }
}

#[test]
fn burst_is_bounded_and_blocked_traffic_stays_at_the_host() -> Result<(), &'static str> {
    let packet = [0; 8];
    for capacity in [8, 16, 24] {
        let traffic = [&packet[..]; 8];
        let mut host = FromIter(traffic.into_iter());
        let mut bucket = Bucket::new(capacity, 1, 3)?;
        let mut sent = 0usize;
        let deadline = loop {
            let at = bucket.step(Time(0), &mut host);
            if let Some(frame) = bucket.next() {
                sent = sent.checked_add(frame.len()).ok_or("byte count overflow")?;
            }
            if at.is_none_or(|at| at > Time(0)) {
                break at.ok_or("missing deadline")?;
            }
        };
        assert!(sent > 0 && sent <= capacity as usize);
        assert!(bucket.held.is_some() && host.0.len() > 0);
        let remaining = host.0.len();
        for now in 0..deadline.0 {
            let at = bucket.step(Time(now), &mut host);
            assert_eq!(at, Some(deadline));
            assert!(bucket.next().is_none());
            assert_eq!(host.0.len(), remaining);
        }
        bucket.step(deadline, &mut host);
        assert!(bucket.next().is_some());
        assert!(bucket.error.is_none());
    }
    Ok(())
}

#[test]
fn fractional_refills_preserve_order_and_obey_the_token_envelope() -> Result<(), &'static str> {
    let payload = [7; 32];
    let traffic = [
        &payload[..3],
        &payload[..5],
        &payload[..11],
        &payload[..17],
        &payload[..31],
    ];
    for capacity in [31, 47] {
        for rate in [1, 7, 19] {
            for period in [3, 13] {
                let mut bucket = Bucket::new(capacity, rate, period)?;
                let mut host = FromIter(traffic.into_iter());
                let mut expected = traffic.into_iter();
                let mut now = Time(0);
                let mut previous = Time(0);
                let mut available = u128::from(capacity) * u128::from(period);
                let mut sent = 0u128;
                loop {
                    let at = bucket.step(now, &mut host);
                    if let Some(frame) = bucket.next() {
                        let original = expected.next().ok_or("extra frame")?;
                        assert!(core::ptr::eq(frame, original));
                        let elapsed = now.0.checked_sub(previous.0).ok_or("time went backwards")?;
                        let cost = frame.len() as u128 * u128::from(period);
                        if let Some(before) = elapsed.checked_sub(1) {
                            assert!(available + u128::from(before) * u128::from(rate) < cost);
                        }
                        available = (available + u128::from(elapsed) * u128::from(rate))
                            .min(u128::from(capacity) * u128::from(period));
                        assert!(cost <= available);
                        available -= cost;
                        sent = sent
                            .checked_add(frame.len() as u128)
                            .ok_or("byte count overflow")?;
                        assert!(
                            sent * u128::from(period)
                                <= u128::from(capacity) * u128::from(period)
                                    + u128::from(now.0) * u128::from(rate)
                        );
                        previous = now;
                        continue;
                    }
                    if at == Some(now) {
                        continue;
                    }
                    match at {
                        Some(at) => {
                            assert!(at > now);
                            now = at;
                        }
                        None => break,
                    }
                }
                assert!(expected.next().is_none() && host.next().is_none());
                assert!(bucket.held.is_none() && bucket.error.is_none());
            }
        }
    }
    Ok(())
}

#[test]
fn idle_credit_is_capped_and_invalid_inputs_report_errors() -> Result<(), &'static str> {
    let packet = [0; 8];
    let mut host = FromIter([&packet[..]; 4].into_iter());
    let mut bucket = Bucket::new(8, 1, 2)?;
    let now = Time(u64::MAX - 1);
    bucket.step(now, &mut host);
    assert!(bucket.next().is_some());
    bucket.step(now, &mut host);
    assert!(bucket.next().is_none());
    bucket.step(now, &mut host);
    assert!(bucket.error.is_some());
    assert!(Bucket::new(0, 1, 1).is_err());
    assert!(Bucket::new(1, 0, 1).is_err());
    assert!(Bucket::new(1, 1, 0).is_err());
    let mut bucket = Bucket::new(8, 1, 2)?;
    bucket.step(Time(1), &mut host);
    bucket.step(Time(0), &mut host);
    assert!(bucket.error.is_some());
    let mut bucket = Bucket::new(1, 1, 1)?;
    bucket.step(Time(0), &mut FromIter([&packet[..]].into_iter()));
    assert!(bucket.error.is_some());
    Ok(())
}

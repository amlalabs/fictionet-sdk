use core::convert::Infallible;
use core::num::NonZeroU32;

use fictionet_core::{
    Cx, Driver, Gave, Gives, In, Input, Machine, Next, Out, Output, Over, Rise, Side, Takes, Time,
};

// The host creates a frame only when pulled. Unsent traffic stays here as
// borrowed application data, rather than in a buffer between machines.
struct Host<'a> {
    remaining: &'a [&'a [u8]],
    error: Option<&'static str>,
}

impl<'a> Machine for Host<'a> {
    type FromBelow = Rise<&'a [u8], Infallible>;
    type ToBelow = &'a [u8];
    type FromAbove = Infallible;
    type ToAbove = Infallible;
    type Fact = Infallible;

    fn step(&mut self, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        let mut gave = Gave::Nothing;
        match input {
            Input::PullDown(Takes::Next) if self.error.is_none() => {
                if let Some((payload, rest)) = self.remaining.split_first() {
                    self.remaining = rest;
                    gave = Gave::Down(*payload);
                }
            }
            Input::Above(never) | Input::Below(Rise::Fact(never)) => match never {},
            Input::Below(Rise::Item(_)) => {
                self.error = Some("unexpected inbound frame");
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                below: Side {
                    takes: Takes::Nothing,
                    gives: if self.remaining.is_empty() || self.error.is_some() {
                        Gives::Nothing
                    } else {
                        Gives::Item
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

struct Bucket<'a> {
    capacity: u32,
    rate: NonZeroU32,
    period: NonZeroU32,
    // Credit is measured in byte periods, preserving fractional tokens.
    credit: u128,
    last: Time,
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
            last: Time(0),
            held: None,
            error: None,
        })
    }

    fn cost(&self) -> u128 {
        self.held.as_ref().map_or(0, |frame| {
            frame.len() as u128 * u128::from(self.period.get())
        })
    }

    fn advance(&mut self, now: Time) -> Result<(), &'static str> {
        let elapsed = now
            .0
            .checked_sub(self.last.0)
            .ok_or("time went backwards")?;
        let capacity = u128::from(self.capacity) * u128::from(self.period.get());
        // The largest product is a u64 time span times a u32 rate.
        self.credit = capacity.min(self.credit + u128::from(elapsed) * u128::from(self.rate.get()));
        self.last = now;
        Ok(())
    }
}

impl<'a> Machine for Bucket<'a> {
    type FromBelow = Rise<&'a [u8], Infallible>;
    type ToBelow = &'a [u8];
    type FromAbove = &'a [u8];
    type ToAbove = Rise<&'a [u8], Infallible>;
    type Fact = Infallible;

    fn step(&mut self, cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if let Err(error) = self.advance(cx.now) {
            self.error = Some(error);
        }
        let mut gave = Gave::Nothing;
        match input {
            Input::Above(frame) => {
                if self.error.is_some() || self.held.is_some() {
                    self.error = Some("packet offered while blocked");
                } else if frame.len() as u128 > u128::from(self.capacity) {
                    self.error = Some("packet exceeds burst capacity");
                } else {
                    self.held = Some(frame);
                }
            }
            Input::PullDown(Takes::Next) if self.error.is_none() && self.cost() <= self.credit => {
                if let Some(frame) = self.held.take() {
                    self.credit -= frame.len() as u128 * u128::from(self.period.get());
                    gave = Gave::Down(frame);
                }
            }
            Input::Below(Rise::Item(_)) => {
                self.error = Some("unexpected inbound frame");
            }
            Input::Below(Rise::Fact(never)) => match never {},
            _ => {}
        }
        if self.error.is_some() {
            return Output::of(Next::IDLE);
        }
        let ready = self.held.is_some() && self.cost() <= self.credit;
        let at = if self.held.is_some() && !ready {
            let delay = (self.cost() - self.credit).div_ceil(u128::from(self.rate.get()));
            match u64::try_from(delay)
                .ok()
                .and_then(|delay| cx.now.0.checked_add(delay))
            {
                Some(at) => Some(Time(at)),
                None => {
                    self.error = Some("deadline exceeds simulated time");
                    return Output::of(Next::IDLE);
                }
            }
        } else {
            None
        };
        Output {
            gave,
            next: Next {
                at,
                below: Side {
                    takes: Takes::Nothing,
                    gives: if ready { Gives::Item } else { Gives::Nothing },
                },
                above: Side {
                    takes: if self.held.is_none() {
                        Takes::Next
                    } else {
                        Takes::Nothing
                    },
                    gives: Gives::Nothing,
                },
                ..Next::IDLE
            },
        }
    }
}

fn world<'a>(
    payloads: &'a [&'a [u8]],
    capacity: u32,
    rate: u32,
    period: u32,
) -> Result<Driver<Over<Host<'a>, Bucket<'a>>>, &'static str> {
    Ok(Driver::new(Over::new(
        Host {
            remaining: payloads,
            error: None,
        },
        Bucket::new(capacity, rate, period)?,
    )))
}

#[test]
fn burst_is_bounded_and_blocked_traffic_stays_at_the_host() -> Result<(), &'static str> {
    let packet = [0; 8];
    let traffic = [&packet[..]; 5];
    let capacity = 16;
    let mut world = world(&traffic, capacity, 1, 3)?;
    let mut sent = 0usize;
    let deadline = world.step(
        Time(0),
        core::iter::empty(),
        || true,
        |frame| sent += frame.len(),
    );
    assert!(sent > 0 && sent <= capacity as usize);
    assert!(world.root.lower.held.is_some());
    assert!(!world.root.upper.remaining.is_empty());
    let unsent = world.root.upper.remaining.len();
    let held = world.root.lower.held;
    let deadline = deadline.ok_or("blocked packet has no deadline")?;
    let mut premature = false;
    for now in 0..deadline.0 {
        world.step(
            Time(now),
            core::iter::empty(),
            || true,
            |_| premature = true,
        );
        assert!(!premature);
        assert!(sent <= capacity as usize);
        assert!(world.root.upper.remaining.len() == unsent);
        assert!(world.root.lower.held == held);
    }
    let before = sent;
    world.step(
        deadline,
        core::iter::empty(),
        || true,
        |frame| sent += frame.len(),
    );
    assert!(sent > before);
    assert!(world.root.upper.error.is_none() && world.root.lower.error.is_none());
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
                let mut world = world(&traffic, capacity, rate, period)?;
                let mut sent = 0u128;
                let mut count = 0usize;
                let mut previous_len = 0usize;
                let mut previous_time = Time(0);
                let mut available = u128::from(capacity) * u128::from(period);
                world.run_until(
                    Time(0),
                    Time(10_000),
                    || true,
                    |at, frame| {
                        assert!(frame.len() > previous_len);
                        assert!(frame.iter().all(|byte| Some(byte) == frame.first()));
                        assert!(at >= previous_time);
                        let elapsed = at.0.saturating_sub(previous_time.0);
                        let cost = frame.len() as u128 * u128::from(period);
                        if let Some(before) = elapsed.checked_sub(1) {
                            // With a continuously ready host, the packet must
                            // still have been unaffordable one nanosecond earlier.
                            assert!(available + u128::from(before) * u128::from(rate) < cost);
                        }
                        available = (available + u128::from(elapsed) * u128::from(rate))
                            .min(u128::from(capacity) * u128::from(period));
                        assert!(cost <= available);
                        available -= cost;
                        sent += frame.len() as u128;
                        assert!(
                            sent * u128::from(period)
                                <= u128::from(capacity) * u128::from(period)
                                    + u128::from(at.0) * u128::from(rate)
                        );
                        previous_len = frame.len();
                        previous_time = at;
                        count += 1;
                    },
                );
                assert!(count == traffic.len());
                assert!(sent == traffic.iter().map(|frame| frame.len() as u128).sum());
                assert!(world.root.upper.remaining.is_empty() && world.root.lower.held.is_none());
                assert!(world.root.upper.error.is_none() && world.root.lower.error.is_none());
            }
        }
    }
    Ok(())
}

#[test]
fn idle_credit_is_capped_and_time_limits_report_errors() -> Result<(), &'static str> {
    let packet = [0; 8];
    let traffic = [&packet[..]; 4];
    let mut world = world(&traffic, 8, 1, 2)?;
    let mut sent = 0usize;
    world.step(
        Time(u64::MAX - 1),
        core::iter::empty(),
        || true,
        |frame| sent += frame.len(),
    );
    assert!(sent > 0 && sent <= packet.len());
    assert!(world.root.lower.error.is_some());
    assert!(Bucket::new(0, 1, 1).is_err());
    assert!(Bucket::new(1, 0, 1).is_err());
    assert!(Bucket::new(1, 1, 0).is_err());
    Ok(())
}

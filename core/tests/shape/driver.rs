//! Host backpressure leaves output in the machine while its clock runs.

use fictionet_core::{Cx, Machine};

struct Frames<'a> {
    remaining: &'a [&'a [u8]],
    held: Option<&'a [u8]>,
    pulls: usize,
    times: usize,
    at: Option<fictionet_core::Time>,
    error: Option<&'static str>,
}

impl<'a> Machine for Frames<'a> {
    type FromBelow = fictionet_core::Rise<&'a [u8], core::convert::Infallible>;
    type ToBelow = &'a [u8];
    type FromAbove = core::convert::Infallible;
    type ToAbove = core::convert::Infallible;
    type Fact = core::convert::Infallible;

    fn step(&mut self, cx: &mut Cx, input: fictionet_core::In<Self>) -> fictionet_core::Out<Self> {
        use fictionet_core::{Gave, Gives, Input, Next, Output, Rise, Side, Takes};

        let mut gave = Gave::Nothing;
        match input {
            Input::Time => {
                self.times = self.times.saturating_add(1);
                self.at = self.at.filter(|at| *at > cx.now);
                if self.held.is_none()
                    && let Some((payload, rest)) = self.remaining.split_first()
                {
                    self.held = Some(*payload);
                    self.remaining = rest;
                }
            }
            Input::PullDown(Takes::Next) => {
                self.pulls = self.pulls.saturating_add(1);
                if let Some(frame) = self.held.take() {
                    gave = Gave::Down(frame);
                } else {
                    self.error = Some("pulled an empty source");
                }
            }
            Input::Above(never) | Input::Below(Rise::Fact(never)) => match never {},
            Input::Below(Rise::Item(_)) => {
                self.error = Some("unexpected incoming frame");
            }
            _ => {}
        }
        Output {
            gave,
            next: Next {
                at: self.at,
                more: self.error.is_none() && self.held.is_none() && !self.remaining.is_empty(),
                below: Side {
                    takes: Takes::Nothing,
                    gives: if self.held.is_some() {
                        Gives::Item
                    } else {
                        Gives::Nothing
                    },
                },
                ..Next::IDLE
            },
        }
    }
}

#[test]
fn a_full_host_keeps_frames_in_the_machine_and_receives_them_all_in_order()
-> Result<(), &'static str> {
    use fictionet_core::{Driver, Time};

    let payload = [7; 32];
    let traffic = [
        &payload[..1],
        &payload[..3],
        &payload[..7],
        &payload[..15],
        &payload[..31],
    ];
    for capacity in 1..=traffic.len() {
        let mut driver = Driver::new(Frames {
            remaining: &traffic,
            held: None,
            pulls: 0,
            times: 0,
            at: None,
            error: None,
        });
        let mut received = 0usize;
        let mut bytes = 0usize;
        let mut previous_len = None;
        while received < traffic.len() {
            for _ in 0..3 {
                let pulls = driver.root.pulls;
                let received_before = received;
                driver.step(
                    Time(0),
                    core::iter::empty(),
                    || false,
                    |_| received = received.saturating_add(1),
                );
                assert!(driver.root.pulls == pulls);
                assert!(received == received_before);
                assert!(driver.root.held.is_some());
                assert!(driver.root.error.is_none());
                let held = driver.root.held.as_ref().ok_or("missing pending frame")?;
                assert!(!held.is_empty());
            }
            let before = received;
            let mut room = capacity;
            driver.step(
                Time(0),
                core::iter::empty(),
                || {
                    if let Some(left) = room.checked_sub(1) {
                        room = left;
                        true
                    } else {
                        false
                    }
                },
                |frame| {
                    assert!(previous_len.is_none_or(|len| frame.len() > len));
                    previous_len = Some(frame.len());
                    bytes = bytes.saturating_add(frame.len());
                    received = received.saturating_add(1);
                },
            );
            assert!(received > before);
            assert!(received.saturating_sub(before) <= capacity);
            assert!(driver.root.pulls == received);
            assert!(driver.root.error.is_none());
        }
        assert!(received == traffic.len());
        assert!(bytes == traffic.iter().map(|frame| frame.len()).sum());
        assert!(driver.root.remaining.is_empty() && driver.root.held.is_none());
    }
    Ok(())
}

#[test]
fn a_full_host_still_allows_time_to_run_and_run_until_resumes_the_pending_frame()
-> Result<(), &'static str> {
    use fictionet_core::{Driver, Time};

    let payload = [0; 8];
    let traffic = [&payload[..]];
    let mut driver = Driver::new(Frames {
        remaining: &traffic,
        held: None,
        pulls: 0,
        times: 0,
        at: Some(Time(5)),
        error: None,
    });
    let mut received = false;
    driver.step(Time(0), core::iter::empty(), || false, |_| received = true);
    let times = driver.root.times;
    let pulls = driver.root.pulls;
    let held = driver.root.held;
    driver.run_until(Time(0), Time(5), || false, |_, _| received = true);
    assert!(!received);
    assert!(driver.root.times > times);
    assert!(driver.root.pulls == pulls);
    assert!(driver.root.held.is_some());
    assert!(driver.root.held == held);
    assert!(driver.next().at.is_none());
    driver.run_until(
        Time(5),
        Time(5),
        || true,
        |_, frame| {
            assert!(!received);
            assert!(!frame.is_empty());
            received = true;
        },
    );
    assert!(received);
    assert!(driver.root.held.is_none() && driver.root.remaining.is_empty());
    assert!(driver.root.error.is_none());
    Ok(())
}

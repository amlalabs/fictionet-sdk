use super::Flight;

#[kani::proof]
#[kani::unwind(10)]
fn one_datagram_waits_for_its_completion() {
    let mut flight = Flight::default();
    let mut handed = 0u64;
    let mut retired = 0u64;
    for _ in 0..8 {
        if kani::any() {
            let admitted = flight.handoff();
            assert_eq!(admitted, handed == retired);
            if admitted {
                handed += 1;
            }
        } else {
            let count: u64 = kani::any();
            let result = flight.complete(count);
            assert_eq!(result.is_ok(), count <= handed - retired);
            if result.is_ok() {
                retired += count;
            }
        }
        assert!(retired <= handed);
        assert!(handed - retired <= 1);
        assert_eq!(flight.0, handed > retired);
    }
}

#[kani::proof]
#[kani::unwind(10)]
fn application_completion_requires_retirement_and_is_taken_once() {
    use super::DatagramSend;
    let tracked: bool = kani::any();
    let mut send = DatagramSend::Queued(tracked);
    let mut handed = false;
    let mut retired = false;
    let mut reported = false;
    for _ in 0..8 {
        match kani::any::<u8>() {
            0 => {
                send.packet(false);
                handed = true;
            }
            1 => {
                send.completed();
                retired |= handed;
            }
            2 => {
                if !handed {
                    send.retired();
                    retired = true;
                }
            }
            _ => {
                let taken = send.take();
                assert_eq!(taken, tracked && retired && !reported);
                reported |= taken;
            }
        }
        if !retired {
            assert_ne!(send, DatagramSend::Ready);
        }
    }
}

/// A time of at most 255 ns, or none.
fn any_deadline() -> Option<fictionet::time::Instant> {
    kani::any::<bool>().then(any_time)
}

fn any_time() -> fictionet::time::Instant {
    fictionet::time::Instant::ZERO + core::time::Duration::from_nanos(kani::any::<u8>().into())
}

/// The deadline rule for the layer's deadline, after any six calls in any
/// order, with any engine timeouts: a due deadline is acted on and then
/// moves to the engine's next timeout, a timer that did nothing leaves no
/// deadline due, and an ended carrier holds no deadline.
#[kani::proof]
#[kani::unwind(8)]
fn a_deadline_is_one_the_layer_acts_on() {
    use super::Deadline;
    let mut deadline = Deadline::Open(any_deadline());
    for _ in 0..6 {
        match kani::any::<u8>() % 4 {
            0 => deadline.refresh(any_deadline()),
            1 => deadline.end(),
            2 => {
                let now = any_time();
                let due = deadline.get().is_some_and(|at| at <= now);
                let engine = any_deadline();
                let fired = deadline.fire(now, || Ok::<_, ()>(engine)).unwrap();
                assert_eq!(fired, due, "a due deadline is acted on");
                if fired {
                    assert_eq!(
                        deadline.get(),
                        engine,
                        "a fired deadline has moved to the engine's next timeout"
                    );
                } else {
                    assert!(
                        deadline.get().is_none_or(|at| at > now),
                        "a timer that did nothing leaves no deadline due"
                    );
                }
            }
            _ => {
                let now = any_time();
                let before = deadline;
                let due = before.get().is_some_and(|at| at <= now);
                let answer = deadline.fire(now, || Err::<Option<_>, ()>(()));
                assert_eq!(answer, if due { Err(()) } else { Ok(false) });
                assert_eq!(deadline, before, "a failed timeout changes nothing");
            }
        }
        assert!(
            !deadline.over() || deadline.get().is_none(),
            "an ended carrier holds no deadline"
        );
    }
}

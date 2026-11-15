//! The machine with NewReno does what the pseudocode does: after every
//! event of every run, the timer, the window, and the bytes in flight are
//! the model's, and the same packets were acknowledged and lost and the
//! same spaces probed.

use fictionet_core::{Fork, Time};
use fictionet_quic::recovery::{Controller, Flight, Flown, Gave, NewReno, Role};

use crate::model::Model;
use crate::schedule::{Event, Run, events, index};

const DATAGRAM: u16 = 1200;

/// Where a run parted from the model.
#[derive(Debug)]
pub struct Parted {
    pub at: usize,
    pub what: &'static str,
}

/// What a run reached, counted from the model.
#[derive(Default, Debug)]
struct Reached {
    /// Congestion events that reduced the window.
    reductions: u64,
    /// Findings of persistent congestion.
    persistent: u64,
    /// Rises of the ECN-CE count.
    marks: u64,
    /// Packets the timer showed lost.
    late: u64,
    /// Packets lost.
    lost: u64,
    /// Probes, by space.
    probes: [u64; 3],
    /// Runs that discarded a space with packets in flight.
    discards: u64,
}

/// Plays `run` into a machine with `controller` and into the model, and
/// adds what the run reached to `reached`. Says where the machine first
/// differed, if it did.
fn compare<C: Controller>(
    server: bool,
    controller: C,
    run: &[Event],
    reached: &mut Reached,
) -> Result<(), Parted> {
    let role = if server { Role::Server } else { Role::Client };
    let mut machine = Run::new(role, controller);
    let mut model = Model::new(server, DATAGRAM);
    for (at, event) in run.iter().enumerate() {
        let output = machine.play(event).expect("the run has only valid inputs");
        let now = machine.now;
        match event {
            Event::Wait(_) | Event::WaitForDeadline => {
                if model
                    .loss_detection_timer
                    .is_some_and(|timer| timer <= i128::from(now))
                {
                    model.on_loss_detection_timeout(now);
                }
            }
            Event::Send(packet) => model.on_packet_sent(
                now,
                packet.number,
                packet.space,
                packet.ack_eliciting,
                packet.in_flight,
                packet.bytes,
            ),
            Event::Ack {
                space,
                ranges,
                delay,
                ce,
            } => model.on_ack_received(now, *space, ranges, *delay, *ce),
            Event::Keys => model.set_handshake_keys(),
            Event::Confirmed => model.set_handshake_confirmed(now),
            Event::MaxAckDelay(delay) => model.set_max_ack_delay(*delay),
            Event::Blocked(blocked) => model.set_at_limit(now, *blocked),
            Event::Limited(limited) => model.set_limited(*limited),
            Event::Discard(space) => {
                reached.discards += u64::from(model.bytes_in_flight > 0);
                model.on_packet_number_space_discarded(now, *space);
            }
        }
        let parted = |what| Err(Parted { at, what });
        if output.deadline.map(|at| i128::from(at.0)) != model.loss_detection_timer {
            return parted("the timer");
        }
        if i128::from(output.window) != model.congestion_window {
            return parted("the window");
        }
        if i128::from(output.in_flight) != model.bytes_in_flight {
            return parted("the bytes in flight");
        }
        let mut told = machine.drain();
        let mut expected = model.take();
        let order = |gave: &Gave| match *gave {
            Gave::Nothing => (0, 0, 0),
            Gave::Acked { space, number } => (1, index(space), number),
            Gave::Lost { space, number } => (2, index(space), number),
            Gave::Probe(space) => (3, index(space), 0),
        };
        told.sort_by_key(order);
        expected.sort_by_key(order);
        if told != expected {
            return parted("the packets acknowledged and lost, and the probes");
        }
        for told in told {
            match told {
                Gave::Nothing => return parted("an empty notification"),
                Gave::Acked { .. } => {}
                Gave::Lost { .. } => reached.lost += 1,
                Gave::Probe(space) => reached.probes[index(space)] += 1,
            }
        }
    }
    reached.reductions += model.reductions;
    reached.persistent += model.persistent;
    reached.marks += model.marks;
    reached.late += model.late;
    Ok(())
}

#[test]
fn new_reno_follows_the_pseudocode() {
    let mut reached = Reached::default();
    for seed in 0..3000 {
        let run = events(seed, 400);
        if let Err(parted) = compare(seed % 2 == 0, NewReno::new(DATAGRAM), &run, &mut reached) {
            panic!("seed {seed}: {parted:?}: {:?}", run.get(parted.at));
        }
    }
    // The runs must reach what they are meant to check.
    assert!(reached.reductions > 3000, "{reached:?}");
    assert!(reached.persistent > 100, "{reached:?}");
    assert!(reached.marks > 1000, "{reached:?}");
    assert!(reached.late > 1000, "{reached:?}");
    assert!(reached.lost > 10_000, "{reached:?}");
    assert!(
        reached.probes.iter().all(|&probes| probes > 500),
        "{reached:?}"
    );
    assert!(reached.discards > 300, "{reached:?}");
}

/// The control: NewReno, except that congestion leaves the window as it
/// was.
#[derive(Clone, Debug, Fork)]
struct Unmoved(NewReno);

impl Controller for Unmoved {
    type Mark = ();

    fn sent(&mut self, now: Time, bytes: u64, flight: &Flight) {
        self.0.sent(now, bytes, flight);
    }

    fn acked(&mut self, now: Time, packet: &Flown<()>, flight: &Flight) {
        self.0.acked(now, packet, flight);
    }

    fn lost(&mut self, now: Time, packet: &Flown<()>, flight: &Flight) {
        self.0.lost(now, packet, flight);
    }

    fn congestion(&mut self, _now: Time, _sent: Time, _flight: &Flight) {}

    fn persistent(&mut self, _now: Time, _flight: &Flight) {}

    fn ack_end(&mut self, now: Time, flight: &Flight) {
        self.0.ack_end(now, flight);
    }

    fn window(&self) -> u64 {
        self.0.window()
    }

    fn pace(&self) -> Option<u64> {
        self.0.pace()
    }
}

#[test]
fn a_window_left_unchanged_on_a_loss_is_caught() {
    let mut reduced = 0;
    for seed in 0..300 {
        let run = events(seed, 400);
        let server = seed % 2 == 0;
        // What the pseudocode does on this run.
        let mut reached = Reached::default();
        compare(server, NewReno::new(DATAGRAM), &run, &mut reached).expect("NewReno follows");
        let unmoved = compare(
            server,
            Unmoved(NewReno::new(DATAGRAM)),
            &run,
            &mut Reached::default(),
        );
        if reached.reductions == 0 {
            // No congestion: the two controllers are the same.
            assert!(unmoved.is_ok(), "seed {seed}: {unmoved:?}");
        } else {
            reduced += 1;
            let parted = unmoved.expect_err("the control must not pass");
            assert_eq!(parted.what, "the window", "seed {seed}");
        }
    }
    assert!(reduced > 100, "only {reduced} runs had congestion");
}

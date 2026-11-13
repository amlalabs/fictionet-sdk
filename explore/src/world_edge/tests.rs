use super::*;
use crate::{Bounds, Verdict, explore, replay};

const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 10_000,
};

fn choices(model: &WorldEdge, run: &Run) -> Vec<Choice> {
    let mut out = Vec::new();
    model.choices(run, &mut out);
    out
}

/// With the devices handing frames back only once each lane is full, the
/// world refuses a frame on each side, and every frame still comes back
/// in order.
#[test]
fn a_world_that_refuses_holds_frames_back_in_order() {
    let model = WorldEdge::new(Adapter::Edge, Device::Waits);
    let mut run = model.start();
    let mut refused = [false; SIDES];
    for _ in 0..1000 {
        assert_eq!(model.check(&run), Ok(()));
        for (at, side) in run.sides.iter().enumerate() {
            refused[at] |= !run.world.wants(side.attachment);
        }
        let options = choices(&model, &run);
        // Fill the lanes and turn before taking anything back.
        let Some(&choice) = options
            .iter()
            .find(|choice| !matches!(choice, Choice::Take(_)))
            .or(options.first())
        else {
            break;
        };
        model.apply(&mut run, choice);
    }
    assert!(model.settled(&run), "every frame came back");
    assert_eq!(
        refused, [true; SIDES],
        "the world refused frames on each side"
    );
    for at in 0..SIDES {
        assert_eq!(run.world.state().read[at], [0, 1, 2, 3]);
        assert_eq!(run.sides[at].back, [0, 1, 2, 3]);
    }
}

#[test]
fn every_frame_comes_back_in_order_within_bounds() {
    let report = explore(&WorldEdge::new(Adapter::Edge, Device::Waits), BOUNDS);
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
}

/// The shared queue lets a later frame of a side into the world before an
/// earlier one it refused.
#[test]
fn one_shared_queue_that_skips_a_refused_frame_breaks_in_order() {
    let model = WorldEdge::new(Adapter::SharedQueue, Device::Waits);
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    let Broken::InOrder { side, read, .. } = violation else {
        panic!("{report}");
    };
    assert!(!rising(read), "{report}");
    let run = replay(&model, path);
    assert_eq!(&run.world.state().read[*side], read);
}

/// A device that takes from its sandbox with the lane full holds more
/// than the lane.
#[test]
fn a_device_that_pulls_into_a_full_lane_breaks_bounded() {
    let model = WorldEdge::new(Adapter::Edge, Device::Pulls);
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    let Broken::Bounded { side, outside, .. } = violation else {
        panic!("{report}");
    };
    let run = replay(&model, path);
    let device = &run.sides[*side];
    assert!(!device.ingress.has_room() && !device.hand.is_empty());
    assert_eq!(*outside, device.hand.len() + device.ingress.len());
}

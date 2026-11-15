//! Fair turns: in one turn an `Each` gives each child at most `TURN` units
//! of work, and says whether more is waiting.

use fictionet_core::{By, Cx, Driver, Each, Keys, Mem, Over, TURN, Time};

use crate::machines::{Alarm, Carry, Echo, Mux};
use crate::stack::{Framer, Reply};
use crate::{T0, byte, of_key, run, step};

fn echo(_key: &u8, _cx: &Cx) -> Option<Echo> {
    Some(Echo::default())
}

/// One key has a long line and its sibling has one frame behind it. In
/// one turn the busy child is given `TURN` frames and no more, the sibling
/// is served in that same turn, and the `Each` asks to be stepped again.
/// Over the next turns the busy child gets the rest, in order.
#[test]
fn a_busy_child_does_not_starve_its_sibling() {
    let root = Over::new(Each::new(Keys(echo)), Mux::new(0, usize::MAX));
    let mut driver = Driver::new(root, Mem::heap(1 << 18));
    let busy: Vec<Vec<u8>> = (0..300u16)
        .map(|n| [&[1][..], &n.to_be_bytes()].concat())
        .collect();
    let quiet = vec![vec![2, 0xAA]];
    let (mut back, next) = step(&mut driver, T0, &[&busy[..], &quiet[..]].concat());

    macro_rules! seen {
        ($key:expr) => {
            driver.root.upper.get(&$key).map_or(0, |echo| echo.seen)
        };
    }
    assert_eq!(seen!(1), u64::from(TURN), "one turn of work and no more");
    assert_eq!(seen!(2), 1, "the sibling was served in the same turn");
    assert_eq!(of_key(&back, 2), quiet);
    assert_eq!(
        next,
        Some(T0),
        "more is waiting, so the world asks for the next turn now"
    );

    let mut turns = 1;
    while seen!(1) < 300 {
        let before = seen!(1);
        back.extend(step(&mut driver, T0, &[]).0);
        assert!(seen!(1) - before <= u64::from(TURN));
        turns += 1;
        assert!(turns < 100, "the busy child never finished");
    }
    back.extend(run(&mut driver, T0, &[]));
    assert_eq!(turns, 300usize.div_ceil(TURN as usize));
    assert_eq!(of_key(&back, 1), busy);
}

/// A child that is itself a stack counts its own transfers. One frame
/// with many small messages is more than one turn of work: the child
/// stops part-way, says more is waiting, and finishes over the next
/// turns with nothing lost or reordered.
#[test]
fn a_stack_spends_its_turn_on_its_own_transfers() {
    let make = |key: &u8, _cx: &Cx| {
        Some(Over::new(
            Reply::default(),
            Over::new(Framer::default(), Carry::tagged(*key)),
        ))
    };
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make,
        }),
        Mem::heap(1 << 18),
    );
    let sent: Vec<[u8; 3]> = (0..60u8).map(|n| [0, 1, n]).collect();
    let frame = [&[7][..], sent.as_flattened()].concat();

    let (mut back, next) = step(&mut driver, T0, &[frame]);
    macro_rules! seen {
        () => {
            driver.root.get(&7).map_or(0, |child| child.upper.seen)
        };
    }
    let first = seen!();
    assert!(
        first > 0 && first < 60,
        "one turn did some of the work, not all: {first}"
    );
    assert_eq!(next, Some(T0));
    back.extend(run(&mut driver, T0, &[]));
    assert_eq!(seen!(), 60);
    let stream: Vec<u8> = back.iter().flat_map(|frame| frame[1..].to_vec()).collect();
    assert_eq!(stream, sent.as_flattened());
}

/// One child asks, every time it is told the time, for that same time
/// again. Its sibling asked for a later time. When that time comes the
/// sibling is told it in that turn, the eager child is told the time once
/// in the turn and no more, and the `Each` asks for the next turn now.
#[test]
fn a_child_that_always_wants_the_time_now_does_not_keep_its_sibling_from_its_time() {
    let make = |key: &u8, _cx: &Cx| Some(Alarm::new(*key == 1));
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make,
        }),
        Mem::heap(1 << 16),
    );
    macro_rules! rang {
        ($key:expr) => {
            driver.root.get(&$key).map_or(0, |alarm| alarm.rang)
        };
    }
    step(&mut driver, T0, &[vec![1, 0], vec![2, 10]]);
    assert_eq!(rang!(2), 0, "the sibling's time has not come");

    let later = Time(T0.0 + 10);
    for turn in 1..=5 {
        let before = rang!(1);
        let (_, next) = step(&mut driver, later, &[]);
        assert_eq!(rang!(2), 1, "the sibling was told its time, once");
        assert!(rang!(1) - before <= 1, "one telling of the time in a turn");
        assert!(rang!(1) >= turn, "the eager child is told in every turn");
        assert_eq!(next, Some(later), "the eager child wants the next turn");
    }
}

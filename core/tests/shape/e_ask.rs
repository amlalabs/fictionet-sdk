//! (e) A machine that asks the outside for something and waits with a
//! time limit. No select and no timeout combinator: the limit is a field
//! of the machine and the time it returns.

use fictionet_core::{By, Cx, Driver, Each, Mem, Rise, Takes, Time, Told, lab};

use crate::machines::{Answer, Asker, Outcome, Question};
use crate::{T0, byte, step};

const LIMIT: u64 = 5_000;

fn asked() -> Driver<'static, Asker> {
    let mut driver = Driver::new(Asker::new(LIMIT), Mem::heap(1 << 12));
    let (_, next) = step(&mut driver, T0, &[vec![7]]);
    assert_eq!(
        next,
        Some(Time(T0.0 + LIMIT)),
        "it asks to run at its time limit"
    );
    assert_eq!(driver.pull(T0, None), Some(Rise::Item(Question(7))));
    assert_eq!(driver.pull(T0, None), None, "it asked once");
    driver
}

#[test]
fn the_answer_arrives_before_the_time() {
    let mut driver = asked();
    let soon = Time(T0.0 + LIMIT / 2);
    assert_eq!(driver.give(soon, Answer(42)), Ok(()));
    assert_eq!(driver.root.outcome, Some(Outcome::Answered(Answer(42))));
    let stopped = lab(&mut driver, soon, Time(u64::MAX), |_, _| {});
    assert_eq!(stopped, soon, "with the answer in, it wants no more time");
    assert_eq!(driver.root.outcome, Some(Outcome::Answered(Answer(42))));
}

#[test]
fn the_time_arrives_before_the_answer() {
    let mut driver = asked();
    let stopped = lab(&mut driver, T0, Time(u64::MAX), |_, _| {});
    let limit = Time(T0.0 + LIMIT);
    assert_eq!(
        stopped, limit,
        "the lab's clock jumped to the limit and stopped"
    );
    assert_eq!(driver.root.outcome, Some(Outcome::TimedOut(limit)));
    assert_eq!(
        driver.give(Time(limit.0 + 1), Answer(42)),
        Err(Answer(42)),
        "a late answer is not taken"
    );
    assert_eq!(driver.root.outcome, Some(Outcome::TimedOut(limit)));
}

/// The same machine under an `Each`: the root's upper side is keyed. The
/// outside is told which key has a question, pulls it by name, and answers
/// by name. Each child keeps its own time: the `Each` reports the earliest,
/// and each child that is not answered times out at its own limit.
#[test]
fn each_asker_keeps_its_own_time() {
    let make = |_key: &u8, _cx: &mut Cx<'_, '_>| Some(Asker::new(LIMIT));
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make,
        }),
        Mem::heap(1 << 14),
    );
    let asked: [(u8, u64); 4] = [(4, 300), (2, 0), (9, 100), (6, 200)];
    let mut sorted = asked;
    sorted.sort_by_key(|(_, at)| *at);
    for (key, at) in sorted {
        step(&mut driver, Time(T0.0 + at), &[vec![key]]);
        assert_eq!(
            driver.next().at,
            Some(Time(T0.0 + LIMIT)),
            "the earliest limit is reported"
        );
    }

    // The outside hears of each key once, and pulls each question by name.
    let now = Time(T0.0 + 400);
    let mut ready = Vec::new();
    while let Some(Told::Ready(key)) = driver.pull(now, None) {
        ready.push(key);
    }
    ready.sort();
    assert_eq!(ready, [2, 4, 6, 9]);
    for key in ready {
        assert_eq!(
            driver.pull(now, Some(key)),
            Some(Told::Item(key, Rise::Item(Question(key))))
        );
        assert_eq!(driver.pull(now, Some(key)), Some(Told::Dry(key)));
    }

    // It answers key 9 by name: says the key's line has something, and
    // gives the answer when the `Each` asks for that key.
    assert_eq!(driver.give(now, Told::Ready(9)), Ok(()));
    assert_eq!(driver.next().above.takes, Takes::Key(9));
    assert_eq!(driver.give(now, Told::Item(9, Answer(1))), Ok(()));
    assert_eq!(driver.give(now, Told::Dry(9)), Ok(()));
    assert_eq!(driver.next().above.takes, Takes::Next);

    // The lab's clock visits each remaining limit in turn.
    let stopped = lab(&mut driver, now, Time(u64::MAX), |_, _| {});
    assert_eq!(stopped, Time(T0.0 + 300 + LIMIT), "the last limit");
    for (key, at) in asked {
        let outcome = driver.root.get(&key).expect("the key has a child").outcome;
        let expected = if key == 9 {
            Outcome::Answered(Answer(1))
        } else {
            Outcome::TimedOut(Time(T0.0 + at + LIMIT))
        };
        assert_eq!(outcome, Some(expected));
    }
}

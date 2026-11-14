//! Scripts that exercise binding scopes and state transitions.

use super::*;
use crate::world::core::Declared;

steps! {
    struct Replaced: Step<Log, super::super::super::tests::Proc<Log>>() -> u32 {
        let value = String::from("hello");
        let value = <- done(value.len() as u32): Done<u32>;
        <- sleep(ms(1)): Sleep;
        value
    }
}

#[test]
fn a_wait_output_replaces_the_old_binding_after_building_its_step() {
    let mut world = logged();
    run(&mut world, &[], Replaced::new(), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(5, at(1))]);
}

steps! {
    struct Scoped: Step<Log, super::super::super::tests::Proc<Log>>() -> u32 {
        let block = String::from("block");
        let argument = String::from("argument");
        let arm = String::from("arm");
        let iteration = String::from("iteration");
        let conditional = String::from("conditional");
        let item = String::from("item");
        drop((block, argument, arm, iteration, conditional, item));
        let outer: u32 = 7;
        <- sleep(ms(1)): Sleep;
        let a = { let block = [1]; block[0] };
        let b = Some(1).map_or(0, |argument| argument + 1);
        let c = match Some(2) { Some(arm) => arm + 1, None => 0 };
        let mut d = 0;
        for iteration in [1, 3] { d += iteration; }
        let e = if let Some(conditional) = Some(4) { conditional + 1 } else { 0 };
        fn local(item: u32) -> u32 { item }
        let f = { let outer = [outer, 1]; outer.into_iter().sum::<u32>() };
        a + b + c + d + e + local(6) + f + outer
    }
}

#[test]
fn inner_bindings_do_not_keep_consumed_outer_values() {
    let mut world = logged();
    run(&mut world, &[], Scoped::new(), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(36, at(1))]);
}

#[derive(Fork)]
struct Record(u32);

impl<S: AsMut<Log>, P> Step<S, P> for Record {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        note(env, self.0);
        Poll::Ready(())
    }
}

impl Rebase for Record {
    fn rebase(&mut self, _: &mut Basis) {}
}

steps! {
    struct Generic<S, P>: Step<S, P>(mut number: u32) -> u32
    where S: AsMut<Log>
    {
        <- sleep(ms(2)): Sleep;
        number += 1;
        let doubled = <- done(number * 2): Done<u32>;
        <- Record(doubled): Record;
        <- sleep(ms(3)): Sleep;
        doubled
    }
}

#[test]
fn generic_scripts_run_ready_steps_and_arm_the_next_wait_in_the_same_call() {
    let mut world = logged();
    run(&mut world, &[], Generic::new(4), |value| value);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(world.state().0.is_empty());
    assert_eq!(world.deadline(), Some(at(2)));
    assert_eq!(world.step(at(2)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(10, at(2))]);
    assert_eq!(world.deadline(), Some(at(5)));
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(10, at(2)), (10, at(5))]);
    assert_eq!(world.live(), 0);
}

/// Acquires room on its first call, holds it while sleeping, then hands it on.
#[derive(Fork)]
struct Acquire {
    held: Option<Charge>,
    sleep: Sleep,
}

impl<S, P> Step<S, P> for Acquire {
    type Output = Charge;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Charge> {
        if self.held.is_none() {
            self.held = env.charge(17);
            if self.held.is_none() {
                return Poll::Pending;
            }
        }
        self.sleep.step(env).map(|()| self.held.take().unwrap())
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.held.give_back(env);
    }
}

impl Rebase for Acquire {
    fn rebase(&mut self, basis: &mut Basis) {
        self.sleep.rebase(basis);
    }
}

#[derive(Fork)]
struct ReleaseAfter {
    held: Option<Charge>,
    sleep: Sleep,
}

impl ReleaseAfter {
    fn new(held: Charge) -> Self {
        Self {
            held: Some(held),
            sleep: sleep(ms(1)),
        }
    }
}

impl<S: AsMut<Log>, P> Step<S, P> for ReleaseAfter {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.sleep
            .step(env)
            .map(|()| self.held.take().give_back(env))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        note(env, 99);
        self.held.give_back(env);
    }
}

impl Rebase for ReleaseAfter {
    fn rebase(&mut self, basis: &mut Basis) {
        self.sleep.rebase(basis);
    }
}

steps! {
    struct Resources<S, P>: Step<S, P>(initial: Charge) -> ()
    where S: AsMut<Log>
    {
        <- sleep(ms(1)): Sleep;
        let acquired = <- Acquire { held: None, sleep: sleep(ms(1)) }: Acquire;
        <- sleep(ms(1)): Sleep;
        <- ReleaseAfter::new(acquired): ReleaseAfter;
        <- ReleaseAfter::new(initial): ReleaseAfter;
    }
}

#[test]
fn cancelling_at_the_start_and_each_wait_returns_both_carried_and_active_charges() {
    for cut in [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)] {
        let mut world = logged();
        let id = world.spawn(
            None,
            script(|env| {
                env.wake_at(at(10)).unwrap();
                Poll::Pending
            }),
        );
        assert_eq!(world.step(at(0)), Ok(Turn::Settled));
        let mut spawned =
            fictionet_buf::Fifo::<(ProcId, super::super::super::tests::Proc<Log>), _>::new();
        let mut program = {
            let mut declared = Declared::default();
            let mut env = Env::new(
                &mut world.core,
                &mut world.state,
                &mut spawned,
                &mut declared,
                id,
                false,
            );
            Some(Resources::new(env.charge(11).unwrap()))
        };
        // The owner stays parked while these calls exercise the script directly.
        // As in the world, cancellation receives its own environment.
        for turn in 0..=cut.unwrap_or(0) {
            world.advance(at(turn)).unwrap();
            if cut.is_some() {
                let mut declared = Declared::default();
                let mut env = Env::new(
                    &mut world.core,
                    &mut world.state,
                    &mut spawned,
                    &mut declared,
                    id,
                    false,
                );
                let ready = program.as_mut().unwrap().step(&mut env).is_ready();
                assert_eq!(ready, turn == 5);
                assert_eq!(declared.wake, (turn < 5).then(|| at(turn + 1)));
            }
            if cut.is_none_or(|cut| cut == turn) {
                let mut declared = Declared::default();
                let mut env = Env::new(
                    &mut world.core,
                    &mut world.state,
                    &mut spawned,
                    &mut declared,
                    id,
                    true,
                );
                program.take().unwrap().cancel(&mut env);
                assert!(declared.wake.is_none());
            }
            let held = if Some(turn) == cut || cut.is_none() {
                0
            } else if turn == 0 || turn == 4 {
                11
            } else {
                28
            };
            assert_eq!(
                room_of(&world, id),
                usize::MAX - held,
                "cancel at {cut:?}, turn {turn}"
            );
        }
        assert_eq!(world.live(), 1, "room was returned before the proc retired");
        assert_eq!(
            world.deadline(),
            Some(at(10)),
            "the owner's timer is unchanged by cancelling its held script"
        );
        let expected = if matches!(cut, Some(3 | 4)) {
            vec![99]
        } else {
            vec![]
        };
        assert_eq!(
            world.state().tags(),
            expected,
            "only the running step is cancelled"
        );
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Until(Instant);

impl<S, P> Step<S, P> for Until {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        if env.wake_at(self.0).is_ok() {
            Poll::Pending
        } else {
            Poll::Ready(())
        }
    }
}

impl Rebase for Until {
    fn rebase(&mut self, basis: &mut Basis) {
        self.0.rebase(basis);
    }
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Stamp(Instant);

impl<P> Step<Vec<Instant>, P> for Stamp {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Vec<Instant>, P>) -> Poll<()> {
        assert_eq!(env.now(), self.0);
        env.state().push(self.0);
        Poll::Ready(())
    }
}

impl Rebase for Stamp {
    fn rebase(&mut self, basis: &mut Basis) {
        self.0.rebase(basis);
    }
}

steps! {
    #[derive(Debug, PartialEq, Eq, Hash, Fork)]
    struct Timeline: Step<Vec<Instant>, Timeline>(target: Instant) -> () {
        <- sleep(ms(2)): Sleep;
        let when = <- done(target): Done<Instant>;
        <- sleep(ms(3)): Sleep;
        <- Until(when): Until;
        <- Stamp(when): Stamp;
    }
}

fn timeline(start: u64, through: u64) -> World<Vec<Instant>, Timeline> {
    let mut world = World::new(Vec::new());
    world.spawn(None, Timeline::new(at(start + 7)));
    for elapsed in [0, 2, 5, 7]
        .into_iter()
        .filter(|elapsed| *elapsed <= through)
    {
        assert_eq!(world.step(at(start + elapsed)), Ok(Turn::Settled));
    }
    world
}

#[test]
fn forking_and_rebasing_each_suspended_state_preserves_its_continuation() {
    for elapsed in [0, 2, 5, 7] {
        let mut original = timeline(10, elapsed);
        let mut fork = original.fork();
        let relative = original.rebased();
        assert!(relative == timeline(0, elapsed).rebased());
        if elapsed < 7 {
            fork.state_mut().push(at(99));
            assert!(original.state().is_empty());
            lab(&mut fork, &mut Edge::new()).unwrap();
            assert_eq!(fork.state(), &[at(99), at(17)]);
            assert!(
                original.state().is_empty(),
                "running a fork does not run its source"
            );
            lab(&mut original, &mut Edge::new()).unwrap();
            assert_eq!(original.state(), &[at(17)]);
        }
    }
}

struct Decimal(f64);

impl std::fmt::Display for Decimal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.0, formatter)
    }
}

impl GiveBack for Decimal {
    fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
}

impl Rebase for Decimal {
    fn rebase(&mut self, _: &mut Basis) {}
}

steps! {
    struct Formatting: Step<Log, super::super::super::tests::Proc<Log>>(r#type: u32) -> String {
        let width: usize = 6;
        let precision: usize = 2;
        let value: Decimal = Decimal(1.25);
        <- sleep(ms(1)): Sleep;
        format!("{type}: {value:width$.precision$}")
    }
}

#[test]
fn formatting_keeps_captured_values_and_named_width_and_precision() {
    let mut world = logged();
    run(&mut world, &[], Formatting::new(3), |text| {
        let (kind, number) = text.split_once(':').unwrap();
        assert_eq!(kind.parse::<u32>().unwrap(), 3);
        assert_eq!(number.trim().parse::<f64>().unwrap(), 1.25);
        assert_eq!(
            number.len(),
            7,
            "the leading space and requested field width"
        );
        1
    });
    lab(&mut world, &mut Edge::new()).unwrap();
}

steps! {
    struct Escaped: Step<Log, super::super::super::tests::Proc<Log>>() -> u32 {
        use std::fmt::Write;
        let unused = String::from("not a capture");
        drop(unused);
        <- sleep(ms(1)): Sleep;
        let mut text = String::new();
        write!(&mut text, "{{unused}}").unwrap();
        text.len() as u32
    }
}

#[test]
fn escaped_format_braces_do_not_keep_a_consumed_value() {
    let mut world = logged();
    run(&mut world, &[], Escaped::new(), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(8, at(1))]);
}

steps! {
    struct Immediate: Step<Log, super::super::super::tests::Proc<Log>>(mut input: u32) -> u32 {
        let (left, right) = (input, 2);
        for value in [left, right] { input += value; }
        input
    }
}

#[test]
fn a_script_without_waits_runs_ordinary_statements_and_returns_its_tail() {
    let mut world = logged();
    run(&mut world, &[], Immediate::new(3), |value| value);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(8, at(0))]);
    assert_eq!(world.live(), 0);
}

steps! {
    struct LocalItem: Step<Log, super::super::super::tests::Proc<Log>>() -> u32 {
        fn twice(value: u32) -> u32 { value * 2 }
        <- sleep(ms(1)): Sleep;
        twice(3)
    }
}

#[test]
fn local_functions_remain_in_scope_after_a_wait() {
    let mut world = logged();
    run(&mut world, &[], LocalItem::new(), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(6, at(1))]);
}

struct NoClock;

impl<S, P> Step<S, P> for NoClock {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        Poll::Ready(())
    }
}

steps! {
    struct WithoutRebase: Step<Log, super::super::super::tests::Proc<Log>>() -> () {
        <- NoClock: NoClock;
    }
}

#[test]
fn a_script_can_run_when_its_step_does_not_implement_rebase() {
    let mut world = logged();
    run(&mut world, &[], WithoutRebase::new(), |()| 1);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 0);
}

steps! {
    struct BranchScopes: Step<Log, super::super::super::tests::Proc<Log>>(choose: bool) -> u32 {
        let fallback: u32 = 7;
        let iteration = String::from("consumed");
        drop(iteration);
        <- sleep(ms(1)): Sleep;
        let chosen = if let Some(fallback) = choose.then_some(2) && fallback > 0 {
            fallback
        } else {
            fallback
        };
        let mut values = vec![3, 4];
        let mut total = 0;
        while let Some(iteration) = values.pop() { total += iteration; }
        let captured = || chosen + total;
        captured()
    }
}

#[test]
fn let_chains_and_while_patterns_scope_names_without_hiding_else_uses() {
    for (choose, expected) in [(true, 9), (false, 14)] {
        let mut world = logged();
        run(&mut world, &[], BranchScopes::new(choose), |value| value);
        lab(&mut world, &mut Edge::new()).unwrap();
        assert_eq!(world.state().0, [(expected, at(1))]);
    }
}

steps! {
    struct Patterns: Step<Log, super::super::super::tests::Proc<Log>>(env: u32, step: u32, output: u32, now: u32) -> u32 {
        let (left, right): (u32, u32) = <- done((env, step)): Done<(u32, u32)>;
        let sum: u32 = left + right;
        <- sleep(ms(1)): Sleep;
        let step = sum + output + now;
        step
    }
}

#[test]
fn immediate_patterns_and_names_used_by_the_expansion_keep_their_meaning() {
    let mut world = logged();
    run(&mut world, &[], Patterns::new(1, 2, 3, 4), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(10, at(1))]);
}

steps! {
    struct RawShadow: Step<Log, super::super::super::tests::Proc<Log>>(value: u32) -> u32 {
        let r#value: u32 = value + 1;
        <- sleep(ms(1)): Sleep;
        value
    }
}

#[test]
fn raw_and_plain_spellings_shadow_the_same_binding() {
    let mut world = logged();
    run(&mut world, &[], RawShadow::new(6), |value| value);
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(7, at(1))]);
}

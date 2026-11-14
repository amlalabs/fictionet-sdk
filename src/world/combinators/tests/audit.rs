//! The audit of the combinators: each holds what its parts hold, while
//! they run and once they are done.

use std::ops::ControlFlow;
use std::task::Poll;

use fictionet_buf::{Audit, Budget, Charge, Held};

use super::super::super::tests::{Log, Proc, at, logged};
use super::super::super::{
    Env, GiveBack, Selected, Step, Turn, done, join, map, repeat, select, sleep, then, timeout,
};
use crate::time::ms;

/// A charge of today's budget, as a value a combinator may hold: it gives
/// itself back when it is dropped.
#[derive(Audit)]
struct Token(Charge);

impl GiveBack for Token {
    fn give_back<S, P>(self, _: &mut Env<'_, S, P>) {}
}

/// A step that holds a token, waits `naps` steps, and hands the token on
/// as its output.
#[derive(Audit)]
struct Paid {
    charge: Option<Token>,
    naps: u32,
}

fn paid(budget: &Budget, bytes: usize, naps: u32) -> Paid {
    Paid {
        charge: Some(Token(budget.charge(bytes).unwrap())),
        naps,
    }
}

impl<S, P> Step<S, P> for Paid {
    type Output = Token;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Token> {
        if self.naps == 0 {
            return Poll::Ready(self.charge.take().unwrap());
        }
        self.naps -= 1;
        env.wake_at(env.now() + ms(1)).unwrap();
        Poll::Pending
    }
}

/// What `value` holds of `budget`.
fn holds(value: &impl Audit, budget: &Budget) -> usize {
    let mut held = Held::new();
    value.audit(&mut held);
    held.of(budget)
}

/// Whether `value` holds everything `budget` counts.
fn holds_all(value: &impl Audit, budget: &Budget) -> bool {
    let mut held = Held::new();
    value.audit(&mut held);
    held.accounts_for(budget).is_ok()
}

/// Steps `step` once in a world of the tests' procs, as a proc would.
fn stepped<T: Step<Log, Proc<Log>>>(step: &mut T) -> Poll<T::Output> {
    let mut world = logged();
    let proc = world.spawn(None, Proc::Sleep(sleep(ms(1_000))));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.enter(proc, |env| step.step(env)).unwrap()
}

#[test]
fn a_combinator_holds_what_its_running_steps_and_its_carried_value_hold() {
    let budget = Budget::new(1_000);
    let carried = Token(budget.charge(8).unwrap());
    let mapped =
        map::<Log, Proc<Log>, _, _, _>(paid(&budget, 5, 1), carried, |carried: Token, charge| {
            (carried, charge)
        });
    assert!(holds_all(&mapped, &budget));
    assert_eq!(holds(&mapped, &budget), 13);
    drop(mapped);

    let carried = Token(budget.charge(8).unwrap());
    let chained =
        then::<Log, Proc<Log>, _, _, _>(paid(&budget, 3, 1), carried, |carried: Token, charge| {
            done((carried, charge))
        });
    assert!(holds_all(&chained, &budget));
    drop(chained);

    let raced = select(paid(&budget, 2, 1), timeout(ms(5), paid(&budget, 4, 1)));
    assert!(holds_all(&raced, &budget));
    assert_eq!(holds(&raced, &budget), 6);
    drop(raced);

    let looped = repeat(paid(&budget, 1, 1), |held: Paid| {
        map::<Log, Proc<Log>, _, _, _>(held, (), |(), charge| {
            ControlFlow::<Token, Paid>::Break(charge)
        })
    });
    let both = join::<_, _, Token, Token>(paid(&budget, 7, 1), looped);
    assert!(holds_all(&both, &budget));
    assert_eq!(holds(&both, &budget), 8);
}

#[test]
fn a_combinator_holds_the_outputs_it_keeps_until_it_hands_them_on() {
    let budget = Budget::new(1_000);
    // The first half is done at once and the second naps: the join keeps
    // the first half's output, a charge, until both are done.
    let mut both = join(paid(&budget, 7, 0), paid(&budget, 2, 1));
    assert!(stepped(&mut both).is_pending());
    assert!(holds_all(&both, &budget));
    drop(both);

    // The second step is made from what the first handed on, and holds
    // it. Once it is done the output holds it, and the combinator nothing.
    let mut chained =
        then::<Log, Proc<Log>, _, _, _>(paid(&budget, 3, 0), (), |(), charge| paid_with(charge));
    assert!(holds_all(&chained, &budget));
    let Poll::Ready(output) = stepped(&mut chained) else {
        panic!("both steps are done at once")
    };
    assert_eq!((holds(&chained, &budget), holds(&output, &budget)), (0, 3));

    // A done holds its value, and a selected output its side's.
    let kept = done(Selected::<Token, ()>::First(output));
    assert!(holds_all(&kept, &budget));
}

/// A [`Paid`] that holds `charge` and is done at its first step.
fn paid_with(charge: Token) -> Paid {
    Paid {
        charge: Some(charge),
        naps: 0,
    }
}

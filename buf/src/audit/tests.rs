use std::sync::Arc;

use crate::{Audit, Budget, Charge, Chunk, Held, Pool, Unaccounted};

/// A small deterministic stream of choices, so a failing sequence repeats.
struct Choices(u64);

impl Choices {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// Everything a sequence holds of two budgets.
#[derive(Audit)]
struct Holders {
    chunks: Vec<Chunk>,
    charges: Vec<Charge>,
    pool: Pool,
    window: Arc<Charge>,
}

/// After every step of a random mix of the ways bytes are held, the audit
/// of everything holding them finds exactly what each budget counts.
/// Pieces of one backing, a window shared by many backings and a pool's
/// clones are each counted once; payment that moves at a repay is found
/// where it went. The budget's own count is what the audit is checked
/// against.
#[test]
fn every_way_of_holding_bytes_is_found_by_the_audit() {
    for seed in 1..=64u64 {
        let mut choose = Choices(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let budgets = [Budget::new(4096), Budget::new(1024)];
        let pool = Pool::new(&budgets[0], 64, 4);
        assert!(pool.reserve_control(&budgets[0].view(), 1));
        let mut holders = Holders {
            chunks: Vec::new(),
            charges: Vec::new(),
            window: Arc::new(budgets[0].charge(512).unwrap()),
            pool,
        };
        for step in 0..400 {
            let budget = &budgets[choose.below(2)];
            let pick = |choose: &mut Choices, n: usize| (n > 0).then(|| choose.below(n));
            match choose.below(12) {
                0 => {
                    let bytes = vec![step as u8; choose.below(48)];
                    holders.chunks.extend(Chunk::copy_of(budget, &bytes));
                }
                1 => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        holders.chunks.push(holders.chunks[i].clone());
                    }
                }
                2 => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        let n = choose.below(holders.chunks[i].len() + 1);
                        let head = holders.chunks[i].split_to(n);
                        holders.chunks.push(head);
                    }
                }
                3 => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        let _ = holders.chunks[i].repay(budget);
                    }
                }
                4 | 5 => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        holders.chunks.swap_remove(i);
                    }
                }
                6 => holders.chunks.extend(holders.pool.take(budget, 0)),
                7 => holders.chunks.extend(holders.pool.take_control(0)),
                8 => holders.charges.extend(budget.charge(choose.below(100))),
                9 => {
                    if let Some(i) = pick(&mut choose, holders.charges.len()) {
                        let split = holders.charges[i].split(choose.below(8));
                        holders.charges.extend(split);
                        drop(holders.charges.swap_remove(i));
                    }
                }
                10 => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        holders.chunks[i].move_into_window(holders.window.clone());
                    }
                }
                _ => {
                    if let Some(i) = pick(&mut choose, holders.chunks.len()) {
                        let _ = holders.chunks[i].make_mut(budget);
                    }
                }
            }
            let mut held = Held::new();
            holders.audit(&mut held);
            for budget in &budgets {
                assert_eq!(
                    held.accounts_for(budget),
                    Ok(()),
                    "seed {seed}, step {step}"
                );
            }
        }
        drop(holders);
        assert_eq!(budgets.each_ref().map(Budget::used), [0, 0]);
    }
}

/// A charge forgotten instead of dropped stays counted with nothing
/// holding it: the audit finds the budget counting more than it held, by
/// exactly the forgotten bytes, and says they leaked.
#[test]
fn a_forgotten_charge_is_a_leak_of_its_bytes() {
    let budget = Budget::new(1024);
    let kept = Chunk::copy_of(&budget, &[7; 100]).unwrap();
    let lost = budget.charge(24).unwrap();
    std::mem::forget(lost);
    let mut held = Held::new();
    kept.audit(&mut held);
    let unaccounted = held.accounts_for(&budget).unwrap_err();
    assert_eq!(
        unaccounted,
        Unaccounted {
            counted: 124,
            held: 100,
            unseen: Vec::new(),
        }
    );
    assert!(unaccounted.to_string().starts_with("24 bytes leaked"));
}

/// A field the audit is told to skip, but that holds a charge, is no place
/// to hide one: the budget counts it, the audit does not find it, and the
/// check fails as it does for a leak.
#[test]
fn a_charge_kept_where_the_audit_cannot_reach_fails_the_check() {
    #[derive(Audit)]
    struct Hides {
        seen: Charge,
        #[audit(skip)]
        _hidden: Charge,
    }
    let budget = Budget::new(64);
    let hides = Hides {
        seen: budget.charge(10).unwrap(),
        _hidden: budget.charge(6).unwrap(),
    };
    let mut held = Held::new();
    hides.audit(&mut held);
    assert_eq!(held.of(&budget), 10);
    assert!(held.accounts_for(&budget).is_err());
}

/// A holder the audit cannot see into passes when it holds nothing, and
/// when it holds a charge the check fails and names it.
#[test]
fn a_holder_the_audit_cannot_see_into_is_named_when_the_check_fails() {
    struct Library(Option<Charge>);
    impl Audit for Library {
        fn audit(&self, held: &mut Held) {
            held.unseen::<Self>();
        }
    }
    let budget = Budget::new(64);
    let mut library = Library(None);
    let mut held = Held::new();
    library.audit(&mut held);
    assert_eq!(held.accounts_for(&budget), Ok(()));

    library.0 = budget.charge(9);
    let mut held = Held::new();
    library.audit(&mut held);
    let unaccounted = held.accounts_for(&budget).unwrap_err();
    assert_eq!((unaccounted.counted, unaccounted.held), (9, 0));
    assert!(unaccounted.to_string().contains("Library"));
}

/// An audit that counts one charge twice finds more than the budget
/// counts, and the check says so rather than passing.
#[test]
fn a_charge_counted_twice_fails_the_check() {
    struct Twice(Charge);
    impl Audit for Twice {
        fn audit(&self, held: &mut Held) {
            held.charge(&self.0);
            held.charge(&self.0);
        }
    }
    let budget = Budget::new(64);
    let twice = Twice(budget.charge(8).unwrap());
    let mut held = Held::new();
    twice.audit(&mut held);
    let unaccounted = held.accounts_for(&budget).unwrap_err();
    assert_eq!((unaccounted.counted, unaccounted.held), (8, 16));
    assert!(unaccounted.to_string().contains("held twice"));
}

/// The derive visits every field of every variant, through generic
/// parameters and the containers that hold them.
#[test]
fn the_derive_visits_every_field_of_every_variant() {
    #[derive(Audit)]
    enum Item<T> {
        Empty,
        Bytes(Chunk),
        Pair { first: T, second: Option<T> },
    }
    #[derive(Audit)]
    struct List<T>(Vec<Item<T>>, (u32, Charge));

    let budget = Budget::new(1 << 16);
    let list = List(
        vec![
            Item::Empty,
            Item::Bytes(Chunk::copy_of(&budget, &[1; 30]).unwrap()),
            Item::Pair {
                first: budget.charge(5).unwrap(),
                second: Some(budget.charge(7).unwrap()),
            },
            Item::Pair {
                first: budget.charge(11).unwrap(),
                second: None,
            },
        ],
        (3, budget.charge(13).unwrap()),
    );
    let mut held = Held::new();
    list.audit(&mut held);
    assert_eq!(held.accounts_for(&budget), Ok(()));
    assert!(held.of(&budget) > 0);
}

/// The derive follows a type that holds itself, as a list's nodes do, and
/// a variant's field that exists only in some builds is visited only in
/// those.
#[test]
fn the_derive_follows_recursive_types_and_fields_under_cfg() {
    #[derive(Audit)]
    struct Node<T> {
        value: T,
        next: Option<Box<Node<T>>>,
    }
    #[derive(Audit)]
    enum Built {
        Some {
            kept: Charge,
            #[cfg(any())]
            never: Charge,
            #[audit(skip)]
            label: &'static str,
        },
    }

    let budget = Budget::new(1 << 16);
    let list = Node {
        value: budget.charge(3).unwrap(),
        next: Some(Box::new(Node {
            value: budget.charge(5).unwrap(),
            next: None,
        })),
    };
    let built = Built::Some {
        kept: budget.charge(7).unwrap(),
        label: "built",
    };
    let mut held = Held::new();
    list.audit(&mut held);
    built.audit(&mut held);
    assert_eq!(held.accounts_for(&budget), Ok(()));
    let Built::Some { label, .. } = built;
    assert!(!label.is_empty());
}

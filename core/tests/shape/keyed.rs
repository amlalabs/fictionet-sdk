//! The keyed sides of an `Each`, with the test as the machine on the
//! other side of them: it says what a correct giver and a correct taker
//! say, and checks what the `Each` answers.

use fictionet_core::{
    Bytes, Cx, Each, Either, Gave, Gives, Input, NextOf, Rise, Size, Takes, Told,
};

use crate::Hand;
use crate::machines::{Echo, Sniff, Stall};

type Make<C> = fn(&u8, &Cx) -> Option<C>;
type Echoes = Each<u8, Echo, Make<Echo>>;

fn echo(_key: &u8, _cx: &Cx) -> Option<Echo> {
    Some(Echo::default())
}

#[test]
fn a_child_reserve_and_maximum_are_validated_together() -> Result<(), &'static str> {
    for reserve in [0usize, Size::Small.bytes(), 4096] {
        for limit in [0usize, Size::Small.bytes(), 4096] {
            let mut hand = Hand::new(1 << 16);
            let mut each: Echoes = Each::new(echo as Make<Echo>).child_limit(reserve, limit);
            hand.step(&mut each, Input::Below(Told::Ready(1)));
            if reserve > limit {
                assert!(each.account_of(&1).is_none());
                assert!(each.get(&1).is_none());
            } else {
                let account = each.account_of(&1).ok_or("missing child")?;
                assert_eq!(hand.mem.aside(account), reserve);
                assert_eq!(hand.mem.room(account), limit);
            }
            assert!(hand.mem.audit().is_ok());
        }
    }
    Ok(())
}

/// What a giver below does for one key: says it is ready, hands its
/// child the frames as the `Each` pulls them by name, and then says the
/// key is dry. Returns what the `Each` said last.
fn feed(hand: &mut Hand, each: &mut Echoes, key: u8, frames: &[&[u8]]) -> NextOf<Echoes> {
    let mut next = hand.step(each, Input::Below(Told::Ready(key))).next;
    for bytes in frames {
        assert_eq!(next.below.takes, Takes::Key(key), "the child takes");
        let frame = hand.buffer(bytes);
        next = hand
            .step(each, Input::Below(Told::Item(key, Rise::Item(frame))))
            .next;
    }
    assert_eq!(
        next.below.takes,
        Takes::Key(key),
        "it asks until it hears dry"
    );
    let next = hand.step(each, Input::Below(Told::Dry(key))).next;
    assert_eq!(next.below.takes, Takes::Nothing);
    next
}

/// One pull on the lower side: the key and bytes of what it gave.
#[derive(Debug, PartialEq, Eq)]
enum Got {
    Nothing,
    Ready(u8),
    Item(u8, Vec<u8>),
    Dry(u8),
}

fn pull(hand: &mut Hand, each: &mut Echoes, pick: Takes<u8>) -> (Got, NextOf<Echoes>) {
    let out = hand.step(each, Input::PullDown(pick));
    let got = match out.gave {
        Gave::Down(Told::Ready(key)) => Got::Ready(key),
        Gave::Down(Told::Item(key, frame)) => {
            let bytes = hand.mem.bytes(&frame).to_vec();
            hand.mem.free(frame);
            Got::Item(key, bytes)
        }
        Gave::Down(Told::Dry(key)) => Got::Dry(key),
        Gave::Up(_) | Gave::Nothing => Got::Nothing,
    };
    (got, out.next)
}

#[test]
fn a_taker_by_key_is_told_once_and_then_pulls_by_name_until_dry() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(echo as Make<Echo>);
    let next = feed(&mut hand, &mut each, 4, &[b"one", b"two"]);
    assert_eq!(next.below.gives, Gives::Fact, "news for a taker by key");

    let (got, next) = pull(&mut hand, &mut each, Takes::Nothing);
    assert_eq!(got, Got::Ready(4));
    assert_ne!(next.below.gives, Gives::Fact, "a key is told once");
    assert_eq!(pull(&mut hand, &mut each, Takes::Nothing).0, Got::Nothing);

    assert_eq!(
        pull(&mut hand, &mut each, Takes::Key(4)).0,
        Got::Item(4, b"one".to_vec())
    );
    assert_eq!(
        pull(&mut hand, &mut each, Takes::Key(4)).0,
        Got::Item(4, b"two".to_vec())
    );
    let (got, next) = pull(&mut hand, &mut each, Takes::Key(4));
    assert_eq!(got, Got::Dry(4));
    assert_eq!(next.below.gives, Gives::Nothing);

    let next = feed(&mut hand, &mut each, 4, &[b"three"]);
    assert_eq!(next.below.gives, Gives::Fact, "after dry it is told again");
    assert_eq!(pull(&mut hand, &mut each, Takes::Nothing).0, Got::Ready(4));
    assert_eq!(pull(&mut hand, &mut each, Takes::Key(9)).0, Got::Dry(9));
    assert_eq!(hand.mem.audit(), Ok(()));
}

#[test]
fn a_taker_of_the_next_thing_is_given_each_child_in_its_turn() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(echo as Make<Echo>);
    for key in [1, 2, 3] {
        feed(&mut hand, &mut each, key, &[b"a", b"b", b"c", b"d"]);
    }
    let mut given = [0usize; 4];
    let mut order = Vec::new();
    loop {
        let (got, next) = pull(&mut hand, &mut each, Takes::Next);
        let Got::Item(key, _) = got else {
            panic!("a pull for the next thing gives a thing, not {got:?}");
        };
        given[usize::from(key)] += 1;
        order.push(key);
        let most = given.iter().max().unwrap();
        for key in [1, 2, 3] {
            assert!(
                given[key] + 1 >= *most,
                "no child is two things behind another: {order:?}"
            );
        }
        if next.below.gives == Gives::Nothing {
            break;
        }
    }
    assert_eq!(given, [0, 4, 4, 4]);
}

type Mixed = Each<u8, Either<Echo, Stall>, Make<Either<Echo, Stall>>>;

/// An echo for an odd key, and a machine that takes nothing for an even.
fn by_parity(key: &u8, _cx: &Cx) -> Option<Either<Echo, Stall>> {
    Some(if key % 2 == 1 {
        Either::A(Echo::default())
    } else {
        Either::B(Stall::default())
    })
}

#[test]
fn a_child_that_takes_nothing_is_never_named_and_its_sibling_carries_on() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Mixed = Each::new(by_parity as Make<_>);
    let next = hand.step(&mut each, Input::Below(Told::Ready(2))).next;
    assert_eq!(next.below.takes, Takes::Nothing, "its line stays below");
    let mut next = hand.step(&mut each, Input::Below(Told::Ready(1))).next;
    for n in 0..5u8 {
        assert_eq!(next.below.takes, Takes::Key(1));
        let frame = hand.buffer(&[n]);
        next = hand
            .step(&mut each, Input::Below(Told::Item(1, Rise::Item(frame))))
            .next;
    }
    assert!(matches!(each.get(&1), Some(Either::A(echo)) if echo.seen == 5));
    assert!(matches!(each.get(&2), Some(Either::B(stall)) if stall.offered == 0));
    assert_eq!(each.dropped, 0);
}

/// An echo for every key but 0.
fn not_zero(key: &u8, _cx: &Cx) -> Option<Echo> {
    (*key != 0).then(Echo::default)
}

#[test]
fn a_thing_for_a_key_that_was_declined_goes_back_to_the_memory() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(not_zero as Make<Echo>);
    let frame = hand.buffer(b"lost");
    hand.step(&mut each, Input::Below(Told::Item(0, Rise::Item(frame))));
    assert_eq!((each.dropped, each.refused), (1, 1));
    assert!(each.is_empty());
    assert_eq!(hand.mem.held(hand.mem.root()), 0, "no buffer is left");
    assert_eq!(hand.mem.audit(), Ok(()));
}

#[test]
fn a_lossy_each_takes_the_next_thing_of_any_key_and_opens_its_child() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(echo as Make<Echo>).lossy();
    let mut next = hand.step(&mut each, Input::Time).next;
    for key in [5, 3, 5] {
        assert_eq!(next.below.takes, Takes::Next, "with no `Ready` first");
        let frame = hand.buffer(&[key]);
        next = hand
            .step(&mut each, Input::Below(Told::Item(key, Rise::Item(frame))))
            .next;
    }
    assert_eq!(each.len(), 2);
    assert_eq!(each.get(&5).map(|child| child.seen), Some(2));
    assert_eq!(each.get(&3).map(|child| child.seen), Some(1));
    assert_eq!(each.dropped, 0);
}

#[test]
fn what_a_child_does_not_take_is_never_offered_to_it() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Mixed = Each::new(by_parity as Make<_>).lossy();
    for n in 0..3u8 {
        let frame = hand.buffer(&[n]);
        hand.step(&mut each, Input::Below(Told::Item(2, Rise::Item(frame))));
    }
    assert!(matches!(each.get(&2), Some(Either::B(stall)) if stall.offered == 0));
    assert_eq!(each.dropped, 3, "it goes back to the memory and is counted");
    assert_eq!(hand.mem.held(hand.mem.root()), 0);
    assert_eq!(hand.mem.audit(), Ok(()));
}

/// The `Each` moves no charge. The child takes what it keeps onto its own
/// account, and gives back what that account has no room for.
#[test]
fn a_child_keeps_what_it_is_handed_on_its_own_account() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(echo as Make<Echo>).child_limit(0, 200);
    hand.step(&mut each, Input::Below(Told::Ready(1)));
    let child = each.account_of(&1).expect("the child");
    for bytes in [&b"fits"[..], b"one buffer too many"] {
        let frame = hand.buffer(bytes);
        hand.step(&mut each, Input::Below(Told::Item(1, Rise::Item(frame))));
    }
    let echo = each.get(&1).expect("the child");
    assert_eq!((echo.seen, echo.refused), (1, 1));
    assert_eq!(hand.mem.held(child), Size::Small.bytes(), "the one it kept");
    assert_eq!(
        hand.mem.held(hand.mem.root()),
        0,
        "and none is left outside"
    );
    assert_eq!(hand.mem.audit(), Ok(()));
}

type Sniffs = Each<u8, Sniff, Make<Sniff>>;

fn sniff(_key: &u8, _cx: &Cx) -> Option<Sniff> {
    Some(Sniff::default())
}

#[test]
fn a_childs_fact_goes_up_with_its_key_to_a_taker_that_takes_nothing() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Sniffs = Each::new(sniff as Make<Sniff>);
    hand.step(&mut each, Input::Below(Told::Ready(6)));
    let data = hand.buffer(b"hello");
    let next = hand
        .step(
            &mut each,
            Input::Below(Told::Item(6, Rise::Item(Bytes::Data(data)))),
        )
        .next;
    assert_eq!(next.above.gives, Gives::Fact);
    let out = hand.step(&mut each, Input::PullUp(Takes::Nothing));
    assert!(
        matches!(out.gave, Gave::Up(Told::Item(6, Rise::Fact(b'h')))),
        "the fact, with the key of the child that told it"
    );
    assert_eq!(
        out.next.above.gives,
        Gives::Fact,
        "then the news of its bytes"
    );
    let out = hand.step(&mut each, Input::PullUp(Takes::Nothing));
    assert!(matches!(out.gave, Gave::Up(Told::Ready(6))));
    let out = hand.step(&mut each, Input::PullUp(Takes::Key(6)));
    let Gave::Up(Told::Item(6, Rise::Item(Bytes::Data(data)))) = out.gave else {
        panic!("the bytes of key 6");
    };
    assert_eq!(hand.mem.bytes(&data), b"hello");
    hand.mem.free(data);
    let out = hand.step(&mut each, Input::PullUp(Takes::Key(6)));
    assert!(matches!(out.gave, Gave::Up(Told::Dry(6))));
    assert_eq!(hand.mem.audit(), Ok(()));
}

/// The upper side of an `Each` of echoes carries nothing, so it never
/// says it gives or takes there.
#[test]
fn a_side_no_child_uses_is_shut() {
    let mut hand = Hand::new(1 << 16);
    let mut each: Echoes = Each::new(echo as Make<Echo>);
    let next = feed(&mut hand, &mut each, 1, &[b"x"]);
    assert_eq!(next.above.takes, Takes::Nothing);
    assert_eq!(next.above.gives, Gives::Nothing);
}

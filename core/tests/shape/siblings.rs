//! Children that talk to each other, through a machine under the `Each`
//! that turns what one child sends into something for another key.

use fictionet_core::{Cx, Driver, Each, Mem, Over};

use crate::machines::{Node, Switch};
use crate::send;

type Make = fn(&u8, &Cx) -> Option<Node>;
type Net = Over<Each<u8, Node, Make>, Switch>;

/// A node for every key. The node of key 9 takes nothing.
fn node(key: &u8, _cx: &Cx) -> Option<Node> {
    Some(if *key == 9 {
        Node::shut()
    } else {
        Node::default()
    })
}

fn net() -> Driver<Net> {
    Driver::new(
        Over::new(Each::new(node as Make), Switch::default()),
        Mem::heap(1 << 16),
    )
}

#[test]
fn a_message_goes_from_child_to_child_and_opens_each_on_its_way() {
    let mut world = net();
    send(&mut world, &[vec![1, 2, 3, 4]]);
    for key in 1..=4 {
        let got = world.root.upper.get(&key).map(|node| node.got);
        assert_eq!(got, Some(1), "node {key} got the message once");
    }
    assert_eq!(world.root.upper.len(), 4);
    assert_eq!(world.root.lower.passed, 4);
    assert_eq!(world.root.lower.holds(), None);
    for key in 1..=4 {
        let child = world.root.upper.account_of(&key).expect("the child");
        assert_eq!(world.mem.used(child), 0, "no node kept the message");
    }
    assert_eq!(world.mem.held(world.mem.root()), 0);
    assert_eq!(world.mem.audit(), Ok(()));
}

#[test]
fn a_message_for_a_child_that_takes_nothing_waits_under_the_each() {
    let mut world = net();
    send(&mut world, &[vec![1, 9, 2]]);
    assert_eq!(world.root.upper.get(&1).map(|node| node.got), Some(1));
    assert_eq!(world.root.upper.get(&9).map(|node| node.got), Some(0));
    assert_eq!(
        world.root.lower.holds(),
        Some(9),
        "it waits where it was made"
    );
    assert!(world.root.upper.get(&2).is_none(), "and goes no further");
    let child = world.root.upper.account_of(&9).expect("the child");
    assert_eq!(world.mem.used(child), 0, "it is not charged to the child");
    assert_eq!(world.mem.audit(), Ok(()));
}

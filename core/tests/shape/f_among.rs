//! (f) A machine that opens a new child from inside, and a message
//! between two children that is not a packet and must not be dropped.

use fictionet_core::{Among, Cx, Driver, Each, Mem, Over};

use crate::machines::{Mux, Node};
use crate::{T0, run};

fn node(key: &u8, _cx: &mut Cx<'_, '_>) -> Option<Node> {
    (*key != 0xFF).then(Node::default)
}

#[test]
fn a_child_opens_a_sibling_and_its_message_waits_until_taken() {
    let root = Over::new(Each::new(Among(node)), Mux::new(0, 4));
    let mut driver = Driver::new(root, Mem::heap(1 << 16));

    // Node 1 is given two notes for node 7, which does not exist yet.
    run(
        &mut driver,
        T0,
        &[vec![1, b'S', 7, 42], vec![1, b'S', 7, 43]],
    );
    let each = &driver.root.upper;
    assert_eq!(each.len(), 2, "saying a key is ready opened its child");
    let seven = each.get(&7).expect("node 7 was opened from inside");
    assert!(seven.got.is_empty(), "node 7 does not take yet");
    assert_eq!(
        each.get(&1).expect("node 1").keeps(7),
        2,
        "so the notes stay in the machine that made them"
    );

    // Node 7 starts taking. The notes are carried, each once, in order.
    run(&mut driver, T0, &[vec![7, b'G']]);
    let each = &driver.root.upper;
    assert_eq!(each.get(&7).expect("node 7").got, [(1, 42), (1, 43)]);
    assert_eq!(each.get(&1).expect("node 1").keeps(7), 0);

    // It works the other way and between more than two.
    run(
        &mut driver,
        T0,
        &[
            vec![7, b'S', 1, 5],
            vec![9, b'S', 1, 6],
            vec![1, b'G'],
            vec![7, b'S', 1, 8],
        ],
    );
    let mut got = driver.root.upper.get(&1).expect("node 1").got.clone();
    got.sort();
    assert_eq!(got, [(7, 5), (7, 8), (9, 6)]);
    let from_seven: Vec<u32> = driver
        .root
        .upper
        .get(&1)
        .expect("node 1")
        .got
        .iter()
        .filter(|(from, _)| *from == 7)
        .map(|(_, value)| *value)
        .collect();
    assert_eq!(from_seven, [5, 8], "one sibling's notes keep their order");

    // A key the make function declines is counted, and its note is kept.
    run(&mut driver, T0, &[vec![9, b'S', 0xFF, 1]]);
    let each = &driver.root.upper;
    assert_eq!(each.refused, 1);
    assert_eq!(each.get(&9).expect("node 9").keeps(0xFF), 1);
    assert!(each.get(&0xFF).is_none());
}

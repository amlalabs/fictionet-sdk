//! Tests of lanes, attachments and the edge: refusal at the front of a
//! lane, waits for room that end when the bytes fit, egress gated on
//! room, and the turn bound.

use std::task::Poll;

use super::super::tests::{Log, Proc, at, logged, note, script, spawn_with};
use super::super::*;
use crate::{PACKET_COST, Packet};

/// A frame of `len` bytes, each `tag`, whose capacity is its length.
fn frame(tag: u8, len: usize) -> Frame {
    Packet::new(vec![tag; len])
}

/// A one-byte frame in a buffer of a hundred, as a stack that reads into
/// a larger buffer makes: what it holds is its capacity.
fn roomy(tag: u8) -> Frame {
    let mut bytes = Vec::with_capacity(100);
    bytes.push(tag);
    Packet::new(bytes)
}

/// What a frame counts against the node that pays for its attachment.
fn cost(frame: &Frame) -> usize {
    frame.chunk().capacity() + PACKET_COST
}

/// The first byte of each frame in `lane`, front first, emptying it.
fn drain(lane: &Lane) -> Vec<u8> {
    std::iter::from_fn(|| lane.pop())
        .map(|popped| popped.frame[0])
        .collect()
}

/// Attaches a sandbox called `name`, paid for by a node of `limit` bytes.
fn attach(world: &mut World<Log, Proc<Log>>, name: &str, limit: usize) -> AttachId {
    let payer = world.budget(limit);
    world.attach(name, 1500, payer).unwrap()
}

/// A proc that reads every frame `attachment` sends in, noting the first
/// byte of each, from `from` on, and is handed the attachment's end.
fn sink(world: &mut World<Log, Proc<Log>>, attachment: AttachId, from: u64) -> ProcId {
    let end = world.end(attachment).unwrap();
    let mut started = false;
    let id = world.spawn(
        None,
        script(move |env| {
            if !started {
                started = true;
                if env.wake_at(at(from)).is_ok() {
                    return Poll::Pending;
                }
            }
            loop {
                match env.recv(end) {
                    Ok(Some(frame)) => note(env, u32::from(frame[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => return Poll::Ready(()),
                }
            }
        }),
    );
    world.give(end, id);
    id
}

#[test]
fn a_lane_holds_whole_frames_up_to_its_capacity() {
    let lane = Lane::new(2);
    assert_eq!(lane.push(frame(1, 1)), Ok(Pushed { was_empty: true }));
    assert_eq!(lane.push(frame(2, 1)), Ok(Pushed { was_empty: false }));
    let refused = lane.push(frame(3, 1)).unwrap_err();
    assert_eq!(refused[0], 3);
    let popped = lane.pop().unwrap();
    assert_eq!((popped.frame[0], popped.was_full), (1, true));
    let popped = lane.pop().unwrap();
    assert_eq!((popped.frame[0], popped.was_full), (2, false));
    assert!(lane.pop().is_none());
    assert_eq!(Lane::default().capacity(), LANE);
}

#[test]
fn a_refused_frame_stays_at_the_front_until_the_world_wants_more() {
    let mut world = logged();
    // Room for two frames of 100 bytes; the proc reads from 10 on.
    let attachment = attach(&mut world, "sandbox", 2 * cost(&frame(0, 100)));
    sink(&mut world, attachment, 10);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));

    let ingress = Lane::default();
    let mut edge = Edge::new();
    edge.add(attachment, ingress.clone(), Lane::default());
    for tag in 1..=4 {
        ingress.push(frame(tag, 100)).unwrap();
    }
    edge.offer(&mut world);
    // Two fit. The third was refused and is still at the front.
    assert_eq!(ingress.len(), 2);
    assert!(!world.wants(attachment));
    let refused = world.input(Input::Packet {
        attachment,
        frame: frame(9, 100),
    });
    let Err(Input::Packet { frame: back, .. }) = refused else {
        panic!("the world took a frame it has no room for");
    };
    assert_eq!(back[0], 9, "a refused input is handed back");

    // Nothing frees before the proc reads: the edge offers nothing more.
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    edge.offer(&mut world);
    assert_eq!(ingress.len(), 2);
    assert!(!edge.busy(&world));

    // Reading gives their room back.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert!(world.wants(attachment));
    assert!(edge.busy(&world));
    edge.offer(&mut world);
    assert!(ingress.is_empty());
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 3, 4]);
}

#[test]
fn a_refused_frame_is_wanted_once_the_bytes_it_will_be_charged_fit() {
    let mut world = logged();
    let (small, large) = (frame(1, 10), roomy(2));
    let attachment = attach(&mut world, "sandbox", cost(&small) + cost(&large));
    // Reads one frame at 10 and one at 20, and stays until 100.
    let end = world.end(attachment).unwrap();
    let reader = world.spawn(
        None,
        script(move |env| {
            let now = env.now();
            if now == at(10) || now == at(20) {
                let frame = env.recv(end).unwrap().unwrap();
                note(env, u32::from(frame[0]));
            }
            if now == at(100) {
                return Poll::Ready(());
            }
            let next = if now < at(10) {
                at(10)
            } else if now < at(20) {
                at(20)
            } else {
                at(100)
            };
            env.wake_at(next).unwrap();
            Poll::Pending
        }),
    );
    world.give(end, reader);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    for frame in [small, large] {
        world.input(Input::Packet { attachment, frame }).unwrap();
    }
    // A third, as large as the second, finds no room.
    let third = roomy(3);
    let Err(Input::Packet { frame: third, .. }) = world.input(Input::Packet {
        attachment,
        frame: third,
    }) else {
        panic!("the world took a frame it has no room for");
    };
    assert!(!world.wants(attachment));
    // Reading the small frame frees less than the third needs.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert!(!world.wants(attachment));
    // Reading the large one frees what the third will be charged.
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert!(world.wants(attachment));
    world
        .input(Input::Packet {
            attachment,
            frame: third,
        })
        .unwrap();
    assert_eq!(world.state().tags(), [1, 2]);
}

#[test]
fn one_refused_attachment_does_not_hold_up_another() {
    let mut world = logged();
    let held = attach(&mut world, "held", cost(&frame(0, 100)));
    let free = attach(&mut world, "free", usize::MAX);
    sink(&mut world, held, 10);
    sink(&mut world, free, 0);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));

    let mut edge = Edge::new();
    let (held_in, free_in) = (Lane::default(), Lane::default());
    edge.add(held, held_in.clone(), Lane::default());
    edge.add(free, free_in.clone(), Lane::default());
    for tag in 1..=3 {
        held_in.push(frame(tag, 100)).unwrap();
        free_in.push(frame(tag, 100)).unwrap();
    }
    edge.offer(&mut world);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(held_in.len(), 2);
    assert!(free_in.is_empty());
    assert_eq!(world.state().tags(), [1, 2, 3]);
}

#[test]
fn egress_is_pulled_only_into_a_lane_with_room() {
    let mut world = logged();
    let attachment = attach(&mut world, "sandbox", usize::MAX);
    let end = world.end(attachment).unwrap();
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            for tag in 1..=3 {
                env.send(end, frame(tag, 10)).unwrap();
            }
            env.wake_at(at(100)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));

    let egress = Lane::new(2);
    let mut edge = Edge::new();
    edge.add(attachment, Lane::default(), egress.clone());
    edge.pull(&mut world);
    assert_eq!(egress.len(), 2);
    assert!(world.has_egress(attachment), "the third waits in the world");
    assert!(!edge.busy(&world));

    let first = egress.pop().unwrap();
    assert!(first.was_full);
    assert!(edge.busy(&world));
    edge.pull(&mut world);
    assert!(!world.has_egress(attachment));
    assert_eq!(
        std::iter::once(first.frame[0])
            .chain(drain(&egress))
            .collect::<Vec<_>>(),
        [1, 2, 3]
    );
}

#[test]
fn a_send_to_a_full_attachment_waits_until_its_bytes_fit() {
    let mut world = logged();
    // Room in the world for one roomy frame.
    let attachment = attach(&mut world, "sandbox", cost(&roomy(0)));
    let end = world.end(attachment).unwrap();
    let mut next = 1u8;
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            while next <= 3 {
                if env.send(end, roomy(next)).is_err() {
                    return Poll::Pending;
                }
                note(env, u32::from(next));
                next += 1;
            }
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // The world holds one frame for the device that does not read, and
    // the sender waits with nothing to wake it but the device.
    assert_eq!(world.state().tags(), [1]);
    assert_eq!(world.deadline(), None);

    // Taking the frame out frees what the next will be charged, and
    // readies the sender.
    let egress = Lane::new(1);
    let mut edge = Edge::new();
    edge.add(attachment, Lane::default(), egress.clone());
    edge.pull(&mut world);
    assert_eq!(world.deadline(), Some(at(0)));
    assert_eq!(world.step(at(1)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2]);
    assert_eq!(drain(&egress), [1]);
    edge.pull(&mut world);
    assert_eq!(world.step(at(2)), Ok(Turn::Settled));
    edge.pull(&mut world);
    assert_eq!(drain(&egress), [2]);
    assert_eq!(world.state().tags(), [1, 2, 3]);
}

/// A proc charges only its own node, so it waits for room in one node at
/// most. Room for a frame to an attachment it waits for at its end of the
/// attachment. A proc refused both in one step keeps both waits, and
/// either one readies it.
#[test]
fn a_proc_waits_for_room_in_its_node_and_at_its_end_and_loses_neither() {
    let mut world = logged();
    // Room in the world for one roomy frame to the device.
    let attachment = attach(&mut world, "sandbox", cost(&roomy(0)));
    let end = world.end(attachment).unwrap();
    // Fills a node of 100 until 20.
    let mut held = None;
    let holder = script(move |env| {
        if let Some(charge) = held.take() {
            env.release(charge);
            return Poll::Ready(());
        }
        held = Some(env.charge(100).unwrap());
        env.wake_at(at(20)).unwrap();
        Poll::Pending
    });
    // Sends two frames and takes a charge of 10, noting 1 for its second
    // frame and 2 for its charge.
    let mut first = false;
    let mut sent = false;
    let mut charged = None;
    let waiter = script(move |env| {
        if !first {
            first = true;
            env.send(end, roomy(1)).unwrap();
        }
        if !sent && env.send(end, roomy(2)).is_ok() {
            sent = true;
            note(env, 1);
        }
        if charged.is_none()
            && let Some(charge) = env.charge(10)
        {
            charged = Some(charge);
            note(env, 2);
        }
        if sent && charged.is_some() {
            return Poll::Ready(());
        }
        Poll::Pending
    });
    let mut parts = Some((holder, waiter));
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            if let Some((holder, waiter)) = parts.take() {
                let node = env.child_budget(100);
                env.spawn_in(node, holder);
                let waiter = env.spawn_in(node, waiter);
                env.give(end, waiter);
            }
            env.wake_at(at(1000)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // Refused both: the frame has no room, and neither has the charge.
    assert!(world.state().0.is_empty());
    assert_eq!(world.deadline(), Some(at(20)));

    // The device takes the first frame: room at the end readies it.
    assert!(world.egress(attachment).is_some());
    assert_eq!(world.deadline(), Some(world.now()));
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);

    // The holder gives its 100 back: room in its node readies it.
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2]);
}

#[test]
fn a_frame_larger_than_its_payers_whole_limit_is_dropped_and_counted() {
    let mut world = logged();
    let attachment = attach(&mut world, "sandbox", 2000);
    sink(&mut world, attachment, 0);
    let ingress = Lane::default();
    // Four kilobytes of room behind one byte: it could never fit.
    let mut huge = Vec::with_capacity(4096);
    huge.push(1);
    ingress.push(Packet::new(huge)).unwrap();
    ingress.push(frame(2, 60)).unwrap();
    let mut edge = Edge::new();
    edge.add(attachment, ingress.clone(), Lane::default());
    // The sink waits for more when the lane is empty.
    assert_eq!(lab(&mut world, &mut edge), Err(LabError::Stalled));
    assert!(ingress.is_empty());
    assert_eq!(world.dropped(attachment), Some(1));
    assert_eq!(world.state().tags(), [2]);
}

#[test]
fn input_to_an_attachment_whose_world_end_closed_is_refused() {
    let mut world = logged();
    let attachment = attach(&mut world, "sandbox", usize::MAX);
    // Handed the end, and done at once: the end closes with it.
    let end = world.end(attachment).unwrap();
    let done = world.spawn(None, script(|_| Poll::Ready(())));
    world.give(end, done);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(!world.wants(attachment));
    assert!(
        world
            .input(Input::Packet {
                attachment,
                frame: frame(1, 1),
            })
            .is_err()
    );
    // A lane with a frame for it keeps the loop no busier.
    let ingress = Lane::default();
    ingress.push(frame(2, 1)).unwrap();
    let mut edge = Edge::new();
    edge.add(attachment, ingress.clone(), Lane::default());
    edge.offer(&mut world);
    assert_eq!(ingress.len(), 1);
    assert!(!edge.busy(&world));
}

#[test]
fn a_turn_moves_at_most_turn_frames_each_way() {
    let mut world = logged();
    let attachment = attach(&mut world, "sandbox", usize::MAX);
    let end = world.end(attachment).unwrap();
    // Sends a hundred frames out at its first step, and reads every frame
    // that comes in, until 100.
    let mut sent = false;
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            if !sent {
                sent = true;
                for _ in 0..100 {
                    env.send(end, frame(0, 1)).unwrap();
                }
            }
            while let Ok(Some(frame)) = env.recv(end) {
                note(env, u32::from(frame[0]));
            }
            if env.wake_at(at(100)).is_err() {
                return Poll::Ready(());
            }
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));

    let (ingress, egress) = (Lane::new(200), Lane::new(200));
    for _ in 0..100 {
        ingress.push(frame(1, 1)).unwrap();
    }
    let mut edge = Edge::new();
    edge.add(attachment, ingress.clone(), egress.clone());
    assert_eq!(turn(&mut world, &mut edge, at(1)), Ok(Turn::Settled));
    assert_eq!(ingress.len(), 100 - TURN);
    assert_eq!(egress.len(), TURN);
    assert_eq!(world.state().0.len(), TURN);
    assert!(edge.busy(&world));

    assert_eq!(turn(&mut world, &mut edge, at(2)), Ok(Turn::Settled));
    assert!(ingress.is_empty());
    assert_eq!(egress.len(), 100);
    assert_eq!(world.state().0.len(), 100);
    assert!(!edge.busy(&world));
}

#[test]
fn detaching_closes_the_world_end_after_what_came_in() {
    let mut world = logged();
    let attachment = attach(&mut world, "sandbox", usize::MAX);
    let payer = world.budget(usize::MAX);
    assert_eq!(
        world.attach("sandbox", 1500, payer),
        Err(AttachError::Taken)
    );
    assert_eq!(world.attach("", 1500, payer), Err(AttachError::BadName));
    assert_eq!(world.mtu(attachment), Some(1500));
    sink(&mut world, attachment, 10);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world
        .input(Input::Packet {
            attachment,
            frame: frame(1, 1),
        })
        .unwrap();
    world.detach(attachment);
    assert!(!world.wants(attachment));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    // The proc read the frame, then saw the close, and is done.
    assert_eq!(world.state().tags(), [1]);
    assert_eq!(world.live(), 0);
    // The name is free again.
    assert!(world.attach("sandbox", 1500, payer).is_ok());
}

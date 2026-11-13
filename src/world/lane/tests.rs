//! Tests of lanes, attachments and the edge: refusal at the front of a
//! lane, egress gated on room, and the turn bound.

use std::task::Poll;

use super::super::tests::{Log, at, note, script};
use super::super::*;
use crate::{Packet, Seed};

/// A frame of `len` bytes, each `tag`, whose capacity is its length.
fn frame(tag: u8, len: usize) -> Frame {
    Packet::new(vec![tag; len])
}

/// The first byte of each frame in `lane`, front first, emptying it.
fn drain(lane: &Lane) -> Vec<u8> {
    std::iter::from_fn(|| lane.pop())
        .map(|popped| popped.frame[0])
        .collect()
}

/// A proc that reads every frame `attachment` sends in, noting the first
/// byte of each, from `from` on. At its first step it pays for the
/// attachment's frames from a node of `limit` bytes, if given.
fn sink(world: &mut World, attachment: AttachId, limit: Option<usize>, from: u64) -> Id<Log> {
    let log = world.add_state(Log::default());
    let end = world.end(attachment).unwrap();
    let mut started = false;
    world.spawn(
        None,
        script(move |env| {
            if !started {
                started = true;
                if let Some(limit) = limit {
                    let budget = env.child_budget(limit);
                    env.pay_from(attachment, budget);
                }
                if env.wake_at(at(from)).is_ok() {
                    return Poll::Pending;
                }
            }
            loop {
                match env.recv(end) {
                    // The frame is dropped here, and its charge with it.
                    Ok(Some(frame)) => note(env, log, u32::from(frame[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => return Poll::Ready(()),
                }
            }
        }),
    );
    log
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
    let mut world = World::new(Seed::from_u64(1));
    let attachment = world.attach("sandbox", 1500).unwrap();
    // Room for two frames of 100 bytes; the proc reads from 10 on.
    let log = sink(&mut world, attachment, Some(200), 10);
    world.step(at(0)).unwrap();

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
    world.step(at(5)).unwrap();
    edge.offer(&mut world);
    assert_eq!(ingress.len(), 2);
    assert!(!edge.busy(&world));

    // Reading drops the frames and gives their room back.
    world.step(at(10)).unwrap();
    assert!(world.wants(attachment));
    assert!(edge.busy(&world));
    edge.offer(&mut world);
    assert!(ingress.is_empty());
    world.step(at(10)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1, 2, 3, 4]);
}

#[test]
fn one_refused_attachment_does_not_hold_up_another() {
    let mut world = World::new(Seed::from_u64(1));
    let held = world.attach("held", 1500).unwrap();
    let free = world.attach("free", 1500).unwrap();
    sink(&mut world, held, Some(100), 10);
    let free_log = sink(&mut world, free, None, 0);
    world.step(at(0)).unwrap();

    let mut edge = Edge::new();
    let (held_in, free_in) = (Lane::default(), Lane::default());
    edge.add(held, held_in.clone(), Lane::default());
    edge.add(free, free_in.clone(), Lane::default());
    for tag in 1..=3 {
        held_in.push(frame(tag, 100)).unwrap();
        free_in.push(frame(tag, 100)).unwrap();
    }
    edge.offer(&mut world);
    world.step(at(0)).unwrap();
    assert_eq!(held_in.len(), 2);
    assert!(free_in.is_empty());
    assert_eq!(world.state(free_log).unwrap().tags(), [1, 2, 3]);
}

#[test]
fn egress_is_pulled_only_into_a_lane_with_room() {
    let mut world = World::new(Seed::from_u64(1));
    let attachment = world.attach("sandbox", 1500).unwrap();
    let end = world.end(attachment).unwrap();
    world.spawn(
        None,
        script(move |env| {
            for tag in 1..=3 {
                env.send(end, frame(tag, 10)).unwrap();
            }
            env.wake_at(at(100)).unwrap();
            Poll::Pending
        }),
    );
    world.step(at(0)).unwrap();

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
fn a_send_to_a_full_attachment_waits_for_the_device() {
    let mut world = World::new(Seed::from_u64(1));
    let attachment = world.attach("sandbox", 1500).unwrap();
    let end = world.end(attachment).unwrap();
    let log = world.add_state(Log::default());
    let mut next = 1u8;
    let mut started = false;
    world.spawn(
        None,
        script(move |env| {
            if !started {
                started = true;
                // Room for one frame of 10 bytes in the world.
                let budget = env.child_budget(10);
                env.pay_from(attachment, budget);
            }
            while next <= 3 {
                if env.send(end, frame(next, 10)).is_err() {
                    return Poll::Pending;
                }
                note(env, log, u32::from(next));
                next += 1;
            }
            Poll::Ready(())
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1]);
    assert_eq!(world.deadline(), None);

    // Taking the frame out gives its room back and readies the sender.
    let egress = Lane::new(1);
    let mut edge = Edge::new();
    edge.add(attachment, Lane::default(), egress.clone());
    edge.pull(&mut world);
    assert_eq!(world.deadline(), Some(at(0)));
    world.step(at(1)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1, 2]);
    assert_eq!(drain(&egress), [1]);
    edge.pull(&mut world);
    world.step(at(2)).unwrap();
    edge.pull(&mut world);
    assert_eq!(drain(&egress), [2]);
    assert_eq!(world.state(log).unwrap().tags(), [1, 2, 3]);
}

#[test]
fn a_turn_moves_at_most_turn_frames_each_way() {
    let mut world = World::new(Seed::from_u64(1));
    let attachment = world.attach("sandbox", 1500).unwrap();
    let end = world.end(attachment).unwrap();
    let log = sink(&mut world, attachment, None, 0);
    // Stays, since the attachment's end closes when the proc it belongs
    // to is done.
    world.spawn(
        None,
        script(move |env| {
            for _ in 0..100 {
                env.send(end, frame(0, 1)).unwrap();
            }
            env.wake_at(at(100)).unwrap();
            Poll::Pending
        }),
    );
    world.step(at(0)).unwrap();

    let (ingress, egress) = (Lane::new(200), Lane::new(200));
    for _ in 0..100 {
        ingress.push(frame(1, 1)).unwrap();
    }
    let mut edge = Edge::new();
    edge.add(attachment, ingress.clone(), egress.clone());
    turn(&mut world, &mut edge, at(1)).unwrap();
    assert_eq!(ingress.len(), 100 - TURN);
    assert_eq!(egress.len(), TURN);
    assert_eq!(world.state(log).unwrap().0.len(), TURN);
    assert!(edge.busy(&world));

    turn(&mut world, &mut edge, at(2)).unwrap();
    assert!(ingress.is_empty());
    assert_eq!(egress.len(), 100);
    assert_eq!(world.state(log).unwrap().0.len(), 100);
    assert!(!edge.busy(&world));
}

#[test]
fn detaching_closes_the_world_end_after_what_came_in() {
    let mut world = World::new(Seed::from_u64(1));
    let attachment = world.attach("sandbox", 1500).unwrap();
    assert_eq!(world.attach("sandbox", 1500), Err(AttachError::Taken));
    assert_eq!(world.attach("", 1500), Err(AttachError::BadName));
    assert_eq!(world.mtu(attachment), Some(1500));
    let log = sink(&mut world, attachment, None, 10);
    world.step(at(0)).unwrap();
    world
        .input(Input::Packet {
            attachment,
            frame: frame(1, 1),
        })
        .unwrap();
    world.detach(attachment);
    assert!(!world.wants(attachment));
    world.step(at(10)).unwrap();
    // The proc read the frame, then saw the close, and is done.
    assert_eq!(world.state(log).unwrap().tags(), [1]);
    assert_eq!(world.live(), 0);
    // The name is free again.
    assert!(world.attach("sandbox", 1500).is_ok());
}

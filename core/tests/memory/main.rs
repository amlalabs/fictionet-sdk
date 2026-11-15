//! What the allocator promises of accounts, buffers, packets and tables,
//! stated as properties. Every order of its calls is walked inside the
//! crate, in `mem/orders.rs`.

use fictionet_core::{AccountId, Buffer, Fork, Mem, Packet, Refused, Size, Table};

const SMALL: usize = Size::Small.bytes();
const LARGE: usize = Size::Large.bytes();

/// A fresh buffer with `front` bytes of headroom and the bytes `0..len`.
fn filled(mem: &mut Mem, account: AccountId, front: usize, len: u8) -> Buffer {
    let mut buffer = mem.grant(account, Size::Small).expect("a slab");
    assert!(mem.leave_front(&mut buffer, front));
    let bytes: Vec<u8> = (0..len).collect();
    assert_eq!(mem.append(&mut buffer, &bytes), bytes.len());
    buffer
}

#[test]
fn a_split_at_any_point_loses_nothing_and_charges_nothing() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    for at in 0..=20usize {
        let mut first = filled(mem, root, 8, 20);
        let whole = mem.bytes(&first).to_vec();
        let (charged, front, back) = (mem.used(root), mem.headroom(&first), mem.tailroom(&first));
        let rest = mem.split(&mut first, at).expect("a cut inside the bytes");
        let mut joined = mem.bytes(&first).to_vec();
        joined.extend_from_slice(mem.bytes(&rest));
        assert_eq!(joined, whole);
        assert_eq!(first.len(), at);
        assert_eq!(
            mem.used(root),
            charged,
            "the two spans are the span that was"
        );
        assert_eq!(mem.charged(&first) + mem.charged(&rest), SMALL);
        assert_eq!((mem.headroom(&first), mem.tailroom(&rest)), (front, back));
        assert_eq!((mem.tailroom(&first), mem.headroom(&rest)), (0, 0));
        assert_eq!(mem.audit(), Ok(()));
        mem.free(first);
        mem.free(rest);
        assert_eq!(mem.used(root), 0);
    }
    let mut short = filled(mem, root, 0, 4);
    assert!(mem.split(&mut short, 5).is_none(), "a cut past the bytes");
    assert_eq!(short.len(), 4);
}

#[test]
fn the_parts_of_a_split_do_not_write_into_each_other() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let mut first = filled(mem, root, 8, 20);
    let mut rest = mem.split(&mut first, 10).expect("a cut");
    let (head, tail) = (mem.bytes(&first).to_vec(), mem.bytes(&rest).to_vec());
    assert_eq!(mem.append(&mut first, b"xx"), 0);
    assert!(!mem.prepend(&mut rest, b"xx"));
    first.chop(3);
    assert_eq!(mem.append(&mut first, b"abcdef"), 3, "only what it trimmed");
    rest.skip(4);
    assert!(!mem.prepend(&mut rest, b"abcde"));
    assert!(mem.prepend(&mut rest, b"abcd"));
    assert_eq!(mem.bytes(&first).get(..7), head.get(..7));
    assert_eq!(mem.bytes(&rest).get(4..), tail.get(4..));
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn a_slab_is_spare_when_its_last_part_is_given_back() {
    let mem = &mut Mem::heap(SMALL);
    let root = mem.root();
    let mut one = filled(mem, root, 0, 30);
    let mut two = mem.split(&mut one, 10).expect("a cut");
    let three = mem.split(&mut two, 10).expect("a cut");
    for part in [one, three] {
        mem.free(part);
        assert!(
            mem.grant(root, Size::Small).is_none(),
            "a part is still charged, so the account has no room for a slab"
        );
    }
    mem.free(two);
    assert_eq!(mem.used(root), 0);
    let again = mem.grant(root, Size::Small).expect("room again");
    assert_eq!(mem.tailroom(&again), SMALL);
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn memory_freed_in_one_size_serves_a_request_of_another() {
    let mem = &mut Mem::heap(LARGE);
    let root = mem.root();
    let small: Vec<Buffer> = (0..LARGE / SMALL)
        .map(|_| mem.grant(root, Size::Small).expect("a small slab"))
        .collect();
    assert!(mem.grant(root, Size::Large).is_none(), "all of it is held");
    for buffer in small {
        mem.free(buffer);
    }
    let large = mem
        .grant(root, Size::Large)
        .expect("the same bytes, as one slab");
    assert_eq!(mem.tailroom(&large), LARGE);
    mem.free(large);
    assert!(
        mem.grant(root, Size::Medium).is_some(),
        "and as another size"
    );
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn shared_bytes_are_not_written_while_they_are_shared() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let reader = mem.open(root, 0, 1024).expect("an account");
    for (front, back) in [(0usize, 0usize), (3, 0), (0, 3), (2, 2), (20, 0), (0, 20)] {
        let mut first = filled(mem, root, 8, 20);
        let mut second = mem.share(&first, reader).expect("room for the share");
        let shown = mem.bytes(&second).to_vec();
        assert_eq!(shown, mem.bytes(&first));
        assert_eq!(mem.holder(&second), Some(reader));
        assert_eq!(mem.used(reader), 20, "the share is charged for its bytes");
        first.skip(front);
        first.chop(back);
        let junk = [0xee; 32];
        mem.prepend(&mut first, junk.get(..front).unwrap_or(&[]));
        mem.append(&mut first, &junk);
        mem.prepend(&mut first, &junk);
        second.skip(front);
        second.chop(back);
        assert!(!mem.prepend(&mut second, &[1]), "a share has no room");
        assert_eq!(mem.append(&mut second, &junk), 0, "a share has no room");
        let end = shown.len() - back;
        assert_eq!(mem.bytes(&second), shown.get(front..end).unwrap_or(&[]));
        assert_eq!(mem.audit(), Ok(()));
        mem.free(first);
        assert_eq!(mem.bytes(&second), shown.get(front..end).unwrap_or(&[]));
        mem.free(second);
        assert_eq!((mem.used(root), mem.used(reader)), (0, 0));
    }
}

#[test]
fn shared_bytes_are_written_again_once_the_other_shares_are_freed() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    for survivor in 0..3 {
        let mut original = mem.grant(root, Size::Small).expect("a slab");
        let payload = [1, 2, 3, 4];
        assert_eq!(mem.append(&mut original, &payload), payload.len());
        let first = mem.share(&original, root).expect("a share");
        let second = mem.share(&first, root).expect("a share of the share");
        let mut buffers = [Some(original), Some(first), Some(second)];
        for buffer in buffers.iter().flatten() {
            assert!(mem.bytes_mut(buffer).is_none(), "others reach these bytes");
        }
        for (index, entry) in buffers.iter_mut().enumerate() {
            if index != survivor {
                let buffer = entry.take().expect("still held");
                assert!(
                    mem.bytes_mut(&buffer).is_none(),
                    "the survivor reaches them"
                );
                mem.free(buffer);
            }
        }
        let mut last = buffers
            .get_mut(survivor)
            .and_then(Option::take)
            .expect("the one left");
        mem.bytes_mut(&last)
            .expect("no other reaches them")
            .reverse();
        assert!(mem.bytes(&last).iter().eq(payload.iter().rev()));
        last.chop(payload.len());
        assert_eq!(mem.append(&mut last, &payload), payload.len());
        assert_eq!(mem.audit(), Ok(()));
        mem.free(last);
        assert_eq!(mem.used(root), 0);
    }
}

/// The count is of the buffers over the same bytes, not of the buffers
/// on the slab: another part of the slab does not keep the bytes
/// read-only, and a part cut from a share does.
#[test]
fn only_buffers_over_the_same_bytes_keep_them_from_being_written() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let mut head = filled(mem, root, 0, 40);
    let body = mem.split(&mut head, 10).expect("a cut");
    let mut share = mem.share(&body, root).expect("a share");
    assert!(mem.bytes_mut(&head).is_some(), "the head was never shared");
    assert!(mem.bytes_mut(&body).is_none());
    let tail = mem.split(&mut share, 20).expect("a cut of the share");
    mem.free(share);
    assert!(
        mem.bytes_mut(&body).is_none(),
        "the tail of the share is left"
    );
    assert!(mem.bytes_mut(&tail).is_none());
    assert_eq!(mem.audit(), Ok(()));
    mem.free(tail);
    let bytes = mem
        .bytes_mut(&body)
        .expect("the head is on the slab, and it is no share");
    bytes.fill(7);
    assert!(mem.bytes(&body).iter().all(|&byte| byte == 7));
    assert!(mem.bytes(&head).iter().copied().eq(0..10));
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn the_first_buffer_keeps_its_room_around_what_it_shared() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let mut first = filled(mem, root, 8, 20);
    let second = mem.share(&first, root).expect("room for the share");
    assert_eq!(mem.headroom(&first), 8);
    assert!(mem.prepend(&mut first, b"header!!"));
    assert_eq!(mem.append(&mut first, b"trailer"), 7);
    assert_eq!(mem.bytes(&first).get(8..28), Some(mem.bytes(&second)));
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn a_share_that_its_account_has_no_room_for_changes_nothing() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let tight = mem.open(root, 0, 19).expect("an account");
    let mut first = filled(mem, root, 8, 20);
    assert!(mem.share(&first, tight).is_none());
    assert_eq!(mem.used(tight), 0);
    assert!(mem.prepend(&mut first, b"x"), "nothing was shared");
    first.skip(1);
    first.chop(1);
    assert!(mem.share(&first, tight).is_some(), "19 bytes fit");
    assert_eq!(mem.used(tight), 19);
}

#[test]
fn impossible_requests_never_wait_and_temporary_refusals_change_nothing() -> Result<(), &'static str>
{
    let mut mem = Mem::heap(LARGE);
    let root = mem.root();
    let account = mem.open(root, 0, SMALL).ok_or("missing account")?;
    assert!(matches!(
        mem.alloc(account, Size::Large),
        Err(Refused::Never)
    ));
    let held = mem
        .alloc(account, Size::Small)
        .map_err(|_| "missing buffer")?;
    let used = mem.used(account);
    for _ in 0..8 {
        assert!(matches!(
            mem.alloc(account, Size::Small),
            Err(Refused::Wait)
        ));
        assert_eq!(mem.used(account), used);
        assert!(!mem.next_ready());
        assert!(mem.audit().is_ok());
    }
    mem.free(held);
    assert!(mem.next_ready());
    assert!(!mem.next_ready());
    assert!(mem.alloc(account, Size::Small).is_ok());
    mem.close(account);
    assert!(matches!(
        mem.alloc(account, Size::Small),
        Err(Refused::Never)
    ));
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn freed_memory_goes_to_the_first_request_regardless_of_who_waited_first()
-> Result<(), &'static str> {
    for reverse in [false, true] {
        let mut mem = Mem::heap(SMALL);
        let root = mem.root();
        let first = mem.open(root, 0, SMALL).ok_or("missing account")?;
        let second = mem.open(root, 0, SMALL).ok_or("missing account")?;
        let blocker = mem.grant(root, Size::Small).ok_or("missing buffer")?;
        for account in [first, second] {
            assert!(matches!(
                mem.alloc(account, Size::Small),
                Err(Refused::Wait)
            ));
        }
        mem.free(blocker);
        assert!(mem.next_ready());
        assert!(!mem.next_ready());
        assert!(mem.used(root) < SMALL);
        let (winner, later) = if reverse {
            (second, first)
        } else {
            (first, second)
        };
        let buffer = mem
            .alloc(winner, Size::Small)
            .map_err(|_| "first request refused")?;
        assert_eq!(mem.holder(&buffer), Some(winner));
        assert!(matches!(mem.alloc(later, Size::Small), Err(Refused::Wait)));
        mem.free(buffer);
        assert!(mem.alloc(later, Size::Small).is_ok());
        assert!(mem.audit().is_ok());
    }
    Ok(())
}

#[test]
fn a_large_pending_request_reserves_nothing_against_small_requests() -> Result<(), &'static str> {
    let mut mem = Mem::heap(LARGE);
    let root = mem.root();
    let small = mem.grant(root, Size::Small).ok_or("missing buffer")?;
    assert!(matches!(mem.alloc(root, Size::Large), Err(Refused::Wait)));
    let another = mem
        .alloc(root, Size::Small)
        .map_err(|_| "small request blocked")?;
    mem.free(small);
    assert!(matches!(mem.alloc(root, Size::Large), Err(Refused::Wait)));
    mem.free(another);
    assert!(mem.alloc(root, Size::Large).is_ok());
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn one_signal_covers_frees_and_is_independent_in_a_fork() -> Result<(), &'static str> {
    let mut mem = Mem::heap(LARGE);
    let root = mem.root();
    let first = mem.grant(root, Size::Small).ok_or("missing buffer")?;
    let second = mem.grant(root, Size::Small).ok_or("missing buffer")?;
    assert!(!mem.next_ready());
    mem.free(first);
    mem.free(second);
    let (mut copy, _) = mem.fork(&0u32);
    assert!(mem.next_ready());
    assert!(!mem.next_ready());
    assert!(copy.next_ready());
    assert!(!copy.next_ready());
    assert!(mem.charge(root, SMALL));
    assert!(mem.release(root, SMALL));
    assert!(mem.next_ready());
    assert!(!copy.next_ready());
    assert!(mem.audit().is_ok());
    assert!(copy.audit().is_ok());
    Ok(())
}

#[test]
fn closing_unused_reserved_memory_and_freeing_storage_signal_room() -> Result<(), &'static str> {
    let mut mem = Mem::heap(LARGE);
    let root = mem.root();
    let account = mem
        .open(root, LARGE, LARGE)
        .ok_or("missing reserved account")?;
    assert!(matches!(mem.alloc(root, Size::Small), Err(Refused::Wait)));
    mem.close(account);
    assert!(mem.next_ready());
    let mut table = Table::new(root);
    table.push(&mut mem, 0u64).map_err(|_| "missing storage")?;
    assert!(!mem.next_ready());
    table.free(&mut mem);
    assert!(mem.next_ready());
    assert!(!mem.next_ready());
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn transferring_a_buffer_frees_room_in_its_previous_account() -> Result<(), &'static str> {
    let mut mem = Mem::heap(LARGE);
    let root = mem.root();
    let from = mem.open(root, 0, SMALL).ok_or("missing source")?;
    let to = mem.open(root, 0, SMALL).ok_or("missing recipient")?;
    let buffer = mem.alloc(from, Size::Small).map_err(|_| "missing buffer")?;
    assert!(mem.adopt(&buffer, from));
    assert!(!mem.next_ready());
    assert!(mem.release(from, 0));
    assert!(!mem.release(from, SMALL));
    assert!(!mem.next_ready());
    assert!(matches!(mem.alloc(from, Size::Small), Err(Refused::Wait)));
    assert!(mem.adopt(&buffer, to));
    assert!(mem.next_ready());
    assert!(mem.alloc(from, Size::Small).is_ok());
    assert!(mem.audit().is_ok());
    Ok(())
}

#[test]
fn memory_set_aside_is_there_whatever_the_others_take() {
    let mem = &mut Mem::heap(4 * LARGE);
    let root = mem.root();
    let aside = LARGE + 2 * SMALL;
    let connection = mem
        .open(root, aside, 2 * LARGE)
        .expect("room to set it aside");
    assert_eq!(mem.used(root), aside, "the root is charged at once");
    assert_eq!((mem.used(connection), mem.aside(connection)), (0, aside));

    let greedy = mem.open(root, 0, usize::MAX).expect("an account");
    let mut taken = Vec::new();
    while let Some(buffer) = mem.grant(greedy, Size::Small) {
        taken.push(buffer);
    }
    assert_eq!(
        mem.used(greedy),
        4 * LARGE - aside,
        "all but what was set aside"
    );
    assert_eq!(mem.room(greedy), 0);
    assert_eq!(mem.room(connection), aside);

    let large = mem
        .grant(connection, Size::Large)
        .expect("set aside for it");
    let mut table = Table::new(connection);
    assert!(table.push(mem, 1u64).is_ok(), "and spent on storage too");
    assert_eq!(
        mem.used(root),
        4 * LARGE,
        "within what was set aside, no more is charged"
    );
    assert_eq!(mem.room(connection), aside - LARGE - table.charged());
    assert_eq!(mem.audit(), Ok(()));

    let spare = taken.pop().expect("a buffer");
    mem.free(spare);
    assert_eq!(
        mem.room(connection),
        aside - LARGE - table.charged() + SMALL
    );
    mem.free(large);
    assert_eq!(
        mem.used(root),
        4 * LARGE - SMALL,
        "what is set aside stays charged"
    );
    assert_eq!(mem.close(connection), table.charged());
    assert_eq!(
        mem.used(root),
        mem.used(greedy),
        "closing gives it all back"
    );
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn an_account_that_cannot_have_its_memory_set_aside_is_not_opened() {
    let mem = &mut Mem::heap(4 * LARGE);
    let root = mem.root();
    let server = mem.open(root, 0, 3 * LARGE).expect("an account");
    let first = mem
        .open(server, 2 * LARGE, 2 * LARGE)
        .expect("room for one");
    let before = (mem.used(root), mem.used(server));
    assert!(
        mem.open(server, 2 * LARGE, 2 * LARGE).is_none(),
        "no room for two"
    );
    assert!(
        mem.open(server, LARGE + 1, LARGE).is_none(),
        "more than its limit"
    );
    assert_eq!((mem.used(root), mem.used(server)), before);
    assert!(mem.open(server, LARGE, LARGE).is_some(), "what is left");
    mem.close(first);
    assert!(
        mem.open(server, 2 * LARGE, 2 * LARGE).is_some(),
        "room again"
    );
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn what_an_account_holds_beyond_what_was_set_aside_is_charged_above() {
    let mem = &mut Mem::heap(8 * SMALL);
    let root = mem.root();
    let child = mem.open(root, 2 * SMALL, 6 * SMALL).expect("an account");
    let mut held = Vec::new();
    for count in 1..=6usize {
        held.push(mem.grant(child, Size::Small).expect("within its limit"));
        assert_eq!(mem.used(child), count * SMALL);
        assert_eq!(mem.used(root), count.max(2) * SMALL);
        assert_eq!(mem.audit(), Ok(()));
    }
    assert!(mem.grant(child, Size::Small).is_none(), "its limit");
    while let Some(buffer) = held.pop() {
        mem.free(buffer);
        assert_eq!(mem.used(root), held.len().max(2) * SMALL);
    }
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn a_packet_is_its_buffers_in_order() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let mut packet = Packet::new(7u16);
    let parts = 16;
    let mut expected = Vec::new();
    for part in 0..parts {
        let buffer = filled(mem, root, 0, 5 + part as u8);
        if part % 2 == 0 {
            expected.extend_from_slice(mem.bytes(&buffer));
            assert!(packet.push_back(mem, buffer).is_ok());
        } else {
            expected.splice(..0, mem.bytes(&buffer).iter().copied());
            assert!(packet.push_front(mem, buffer).is_ok());
        }
    }
    let joined: Vec<u8> = packet
        .parts()
        .flat_map(|part| mem.bytes(part))
        .copied()
        .collect();
    assert_eq!(joined, expected);
    assert_eq!((packet.count(), packet.len()), (parts, expected.len()));
    let first = packet.pop_front().expect("a first buffer");
    let last = packet.pop_back().expect("a last buffer");
    assert_eq!(
        mem.bytes(&first),
        expected.get(..first.len()).unwrap_or(&[])
    );
    assert_eq!(
        mem.bytes(&last),
        expected.get(expected.len() - last.len()..).unwrap_or(&[])
    );
    assert_eq!(packet.count(), parts - 2);
    mem.free(first);
    mem.free(last);
    assert_eq!(packet.free(mem), 7);
    assert_eq!(mem.used(root), 0);
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn a_packet_crosses_whole_with_its_chain_or_not_at_all() {
    let mem = &mut Mem::heap(1 << 16);
    let root = mem.root();
    let from = mem.open(root, 0, 8 * SMALL).expect("an account");
    let mut packet = Packet::new(());
    for _ in 0..3 {
        let buffer = filled(mem, from, 0, 9);
        assert!(packet.push_back(mem, buffer).is_ok());
    }
    let chain = packet.charged();
    assert!(chain > 0, "the chain's storage is paid for");
    let all = 3 * SMALL + chain;
    assert_eq!(mem.used(from), all, "by the account that holds the buffers");

    let narrow = mem.open(root, 0, all - 1).expect("an account");
    assert!(!mem.adopt(&packet, narrow), "one byte short");
    assert_eq!((mem.used(from), mem.used(narrow)), (all, 0));
    assert!(packet.parts().all(|part| mem.holder(part) == Some(from)));

    let wide = mem.open(root, 0, all).expect("an account");
    assert!(mem.adopt(&packet, wide));
    assert_eq!(
        (mem.used(from), mem.used(wide)),
        (0, all),
        "the giver pays for nothing of it any more"
    );
    assert!(packet.parts().all(|part| mem.holder(part) == Some(wide)));
    assert_eq!(mem.audit(), Ok(()));

    mem.close(from);
    assert_eq!(
        mem.used(wide),
        all,
        "and closing the giver takes nothing from it"
    );
    let grown = mem.open(root, 0, 1 << 12).expect("an account");
    assert!(mem.adopt(&packet, grown));
    for _ in 0..8 {
        let buffer = filled(mem, grown, 0, 9);
        assert!(packet.push_front(mem, buffer).is_ok());
    }
    assert_eq!(
        mem.used(grown),
        11 * SMALL + packet.charged(),
        "the chain grows on the account that holds it"
    );
    packet.free(mem);
    assert_eq!(mem.used(root), 0);
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn an_empty_packet_is_paid_for_by_whoever_fills_it() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let maker = mem.open(root, 0, 1024).expect("an account");
    let filler = mem.open(root, 0, 1024).expect("an account");
    let mut packet = Packet::new(());
    assert!(mem.adopt(&packet, filler), "nothing to move");
    mem.close(maker);
    assert!(!mem.adopt(&packet, maker), "a closed account takes nothing");
    let buffer = filled(mem, filler, 0, 9);
    assert!(packet.push_back(mem, buffer).is_ok());
    assert_eq!(mem.used(filler), SMALL + packet.charged());
    assert_eq!(mem.used(root), mem.used(filler));
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn packet_handoffs_keep_mixed_holders_on_failure_and_accept_accounts_above() {
    let mem = &mut Mem::heap(1 << 16);
    let root = mem.root();
    let parent = mem.open(root, 0, 4096).expect("an account");
    let first = mem.open(parent, 0, 2048).expect("an account");
    let second = mem.open(parent, 0, 2048).expect("an account");
    let narrow = mem.open(root, 0, 1023).expect("an account");
    let mut packet = Packet::new(());
    for index in 0..8 {
        let buffer = filled(mem, if index % 2 == 0 { first } else { second }, 0, 9);
        assert!(packet.push_back(mem, buffer).is_ok());
    }
    let before: Vec<_> = packet.parts().map(|part| mem.holder(part)).collect();
    let used = (mem.used(first), mem.used(second));
    assert!(!mem.adopt(&packet, narrow));
    let after: Vec<_> = packet.parts().map(|part| mem.holder(part)).collect();
    assert_eq!(after, before);
    assert_eq!(
        (mem.used(first), mem.used(second), mem.used(narrow)),
        (used.0, used.1, 0)
    );
    assert!(mem.adopt(&packet, parent));
    assert!(packet.parts().all(|part| mem.holder(part) == Some(parent)));
    assert_eq!((mem.used(first), mem.used(second)), (0, 0));
    assert!(mem.adopt(&packet, second));
    assert!(packet.parts().all(|part| mem.holder(part) == Some(second)));
    assert_eq!(mem.used(second), mem.used(parent));
    assert_eq!(mem.audit(), Ok(()));
    packet.free(mem);
    assert_eq!(mem.used(root), 0);
}

#[test]
fn a_packet_handed_into_memory_set_aside_charges_no_one_twice() {
    let mem = &mut Mem::heap(1 << 14);
    let root = mem.root();
    let giver = mem.open(root, 4 * SMALL, 8 * SMALL).expect("an account");
    let taker = mem.open(root, 4 * SMALL, 8 * SMALL).expect("an account");
    let mut packet = Packet::new(());
    for _ in 0..6 {
        let buffer = filled(mem, giver, 0, 9);
        assert!(packet.push_back(mem, buffer).is_ok());
    }
    let all = 6 * SMALL + packet.charged();
    assert_eq!(mem.used(root), all + 4 * SMALL);
    assert!(mem.adopt(&packet, taker));
    assert_eq!((mem.used(giver), mem.used(taker)), (0, all));
    assert_eq!(
        mem.used(root),
        all + 4 * SMALL,
        "one pays, one keeps what is set aside"
    );
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn packet_storage_grows_only_while_its_account_can_pay() {
    let mem = &mut Mem::heap(1 << 16);
    let root = mem.root();
    for limit in [SMALL, SMALL + 63, 2 * SMALL, 1024] {
        let account = mem.open(root, 0, limit).expect("an account");
        let mut packet = Packet::new(());
        let mut accepted = Vec::new();
        while let Some(mut buffer) = mem.grant(account, Size::Small) {
            assert_eq!(mem.append(&mut buffer, &[accepted.len() as u8; 9]), 9);
            let bytes = mem.bytes(&buffer).to_vec();
            let used = mem.used(account);
            match packet.push_back(mem, buffer) {
                Ok(()) => accepted.extend_from_slice(&bytes),
                Err(buffer) => {
                    assert_eq!(mem.used(account), used, "nothing changed");
                    assert_eq!(mem.bytes(&buffer), bytes, "handed back as it was");
                    let count = packet.count();
                    let buffer = packet
                        .push_front(mem, buffer)
                        .expect_err("no room in front either");
                    assert_eq!(packet.count(), count);
                    mem.free(buffer);
                    break;
                }
            }
            assert!(mem.used(account) <= limit);
        }
        let joined: Vec<_> = packet
            .parts()
            .flat_map(|buffer| mem.bytes(buffer))
            .copied()
            .collect();
        assert_eq!(joined, accepted);
        assert_eq!(mem.used(account), packet.count() * SMALL + packet.charged());
        packet.free(mem);
        assert_eq!(mem.used(account), 0);
        mem.close(account);
        assert_eq!(mem.used(root), 0);
        assert_eq!(mem.audit(), Ok(()));
    }
}

#[test]
fn a_table_grows_while_its_account_has_room_and_no_further() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    for limit in [0usize, 7, 8, 64, 100, 1000] {
        let account = mem.open(root, 0, limit).expect("an account");
        let mut table = Table::new(account);
        let mut pushed = 0u64;
        while table.push(mem, pushed).is_ok() {
            pushed += 1;
        }
        assert_eq!(table.len() as u64, pushed);
        assert!(
            table.as_slice().iter().copied().eq(0..pushed),
            "in order, none lost"
        );
        assert_eq!(mem.used(account), table.charged());
        assert!(table.charged() <= limit);
        assert!(table.len() * size_of::<u64>() <= table.charged());
        assert!(
            mem.room(account) < table.charged().max(4 * size_of::<u64>()),
            "it stopped only when doubling did not fit"
        );
        assert!(!table.reserve(mem), "and has no room for one more");
        assert_eq!(mem.audit(), Ok(()));
        if limit % 2 == 0 {
            table.free(mem);
            assert_eq!(mem.used(account), 0);
        }
        mem.close(account);
        assert_eq!(
            mem.used(root),
            0,
            "the account took the table's storage with it"
        );
    }
}

#[test]
fn a_table_keeps_what_was_pushed_through_removals() {
    let mem = &mut Mem::heap(4096);
    let mut table = Table::new(mem.root());
    for value in 0..40u32 {
        assert!(table.push(mem, value).is_ok());
    }
    assert_eq!(table.swap_remove(40), None);
    let mut taken = vec![table.swap_remove(3), table.pop(), table.swap_remove(0)];
    taken.extend(table.as_slice().iter().copied().map(Some));
    let mut taken: Vec<u32> = taken.into_iter().flatten().collect();
    taken.sort_unstable();
    assert!(taken.into_iter().eq(0..40));
}

#[test]
fn a_copy_of_a_table_is_paid_for_and_is_its_own() {
    let mem = &mut Mem::heap(1 << 14);
    let root = mem.root();
    let account = mem.open(root, 0, 1 << 12).expect("an account");
    let mut table = Table::new(account);
    for value in 0..37u32 {
        assert!(table.push(mem, value).is_ok());
    }
    let one = mem.used(account);
    let mut copy = table.copy(mem).expect("room for a second table");
    assert_eq!(copy.as_slice(), table.as_slice());
    assert_eq!(
        mem.used(account),
        2 * one,
        "the second table is charged as the first"
    );
    assert_eq!(mem.audit(), Ok(()));

    assert!(copy.push(mem, 99).is_ok());
    assert_eq!(table.len(), 37, "they share nothing");
    table.free(mem);
    assert_eq!(
        mem.used(account),
        copy.charged(),
        "freeing one keeps the other paid for"
    );
    assert_eq!(copy.as_slice().len(), 38);
    copy.free(mem);
    assert_eq!(mem.used(account), 0);

    let tight = mem.open(root, 0, 40).expect("an account");
    let mut small = Table::new(tight);
    assert!(small.push(mem, 1u64).is_ok());
    assert!(small.copy(mem).is_none(), "no room for a second one");
    assert_eq!(mem.used(tight), small.charged(), "and nothing changed");
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn a_copy_has_the_same_bytes_and_room_and_is_its_own_buffer() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let child = mem.open(root, 0, 2 * SMALL).expect("an account");
    let mut first = filled(mem, child, 8, 20);
    let before = mem.used(child);
    let mut copy = first.copy(mem).expect("room for a second slab");
    assert_ne!(copy, first, "a new id");
    assert_eq!(mem.bytes(&copy), mem.bytes(&first));
    assert_eq!(mem.headroom(&copy), mem.headroom(&first));
    assert_eq!(mem.holder(&copy), Some(child));
    assert_eq!(mem.used(child), before + mem.charged(&copy));

    let kept = mem.bytes(&first).to_vec();
    assert!(mem.prepend(&mut copy, b"head"));
    assert_eq!(mem.append(&mut copy, b"tail"), 4);
    assert_eq!(mem.bytes(&first), kept, "the copy writes its own bytes");
    assert!(mem.prepend(&mut first, b"h"));
    assert_eq!(mem.bytes(&copy).get(4..24), Some(&kept[..]));

    assert!(first.copy(mem).is_none(), "the account has no room");
    assert_eq!(mem.audit(), Ok(()));
    mem.free(first);
    assert_eq!(mem.bytes(&copy).get(4..24), Some(&kept[..]));
    mem.free(copy);
    assert_eq!(mem.used(child), 0);
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn bytes_lent_from_another_slab_are_copied_as_they_are() {
    let mem = &mut Mem::heap(4096);
    let root = mem.root();
    let lender = filled(mem, root, 3, 50);
    let mut keeper = mem.grant(root, Size::Medium).expect("a slab");
    assert_eq!(mem.append(&mut keeper, b"kept:"), 5);
    let view = lender.view().skip(10).first(25);
    assert_eq!(mem.append_view(&mut keeper, view), 25);
    assert_eq!(mem.bytes(&keeper).get(5..), Some(mem.look(view)));
    assert!(
        mem.bytes(&lender).iter().copied().eq(0..50),
        "the lender is as it was"
    );
    mem.free(lender);
    assert!(
        mem.look(view).is_empty(),
        "the view of a freed buffer is empty"
    );
    assert!(
        mem.bytes(&keeper)
            .get(5..)
            .is_some_and(|kept| kept.iter().copied().eq(10..35))
    );
    assert_eq!(mem.audit(), Ok(()));
}

/// A machine's state, for the fork below: a plain count, which is cloned,
/// and what holds buffers and storage, which is forked.
#[derive(Fork)]
struct Keeps {
    count: u32,
    #[fork]
    packet: Packet<u8>,
    #[fork]
    spare: Option<Buffer>,
    #[fork]
    table: Table<Option<Buffer>>,
}

#[test]
fn a_fork_keeps_every_id_and_shares_no_bytes() {
    let mem = &mut Mem::heap(8192);
    let root = mem.root();
    let child = mem.open(root, SMALL, 4096).expect("an account");
    let mut packet = Packet::new(7);
    let buffer = filled(mem, child, 8, 20);
    assert!(packet.push_back(mem, buffer).is_ok());
    let mut table = Table::new(child);
    let entry = filled(mem, child, 0, 3);
    assert!(table.push(mem, Some(entry)).is_ok());
    let mut keeps = Keeps {
        count: 3,
        packet,
        spare: Some(filled(mem, root, 0, 5)),
        table,
    };
    let (mut copy, mut forked) = mem.fork(&keeps);

    assert_eq!(
        (forked.count, forked.packet.meta),
        (keeps.count, keeps.packet.meta)
    );
    assert!(forked.packet == keeps.packet, "the same ids");
    assert_eq!(forked.spare, keeps.spare);
    assert_eq!(forked.table.as_slice(), keeps.table.as_slice());
    for account in [root, child] {
        assert_eq!(copy.used(account), mem.used(account));
        assert_eq!(copy.aside(account), mem.aside(account));
    }
    for (theirs, ours) in forked.packet.parts().zip(keeps.packet.parts()) {
        assert_eq!(copy.bytes(theirs), mem.bytes(ours));
    }
    assert_eq!(copy.audit(), Ok(()));

    let ours: Vec<u8> = keeps
        .packet
        .parts()
        .flat_map(|part| mem.bytes(part).to_vec())
        .collect();
    for part in forked.packet.parts_mut() {
        assert!(copy.prepend(part, b"fork"));
    }
    if let Some(spare) = forked.spare.take() {
        copy.free(spare);
    }
    forked.table.free(&mut copy);
    let after: Vec<u8> = keeps
        .packet
        .parts()
        .flat_map(|part| mem.bytes(part).to_vec())
        .collect();
    assert_eq!(after, ours, "a write in the fork is not seen here");
    assert_eq!(
        keeps.spare.as_ref().map(|spare| mem.bytes(spare).len()),
        Some(5)
    );
    assert_eq!(
        mem.used(child),
        2 * SMALL + keeps.packet.charged() + keeps.table.charged()
    );
    assert_eq!(copy.audit(), Ok(()));

    if let Some(spare) = keeps.spare.take() {
        mem.free(spare);
    }
    assert_eq!(
        copy.used(child),
        2 * SMALL + keeps.packet.charged(),
        "a free here is not seen in the fork"
    );
    assert_eq!(mem.audit(), Ok(()));
}

#[test]
fn closing_an_account_gives_back_all_it_and_the_accounts_under_it_hold() {
    let mem = &mut Mem::heap(1 << 14);
    let root = mem.root();
    let outer = mem.open(root, SMALL, 1 << 13).expect("an account");
    let inner = mem.open(outer, 2 * SMALL, 1 << 12).expect("an account");
    let kept = filled(mem, root, 0, 4);
    let buffers = [filled(mem, outer, 0, 9), filled(mem, inner, 0, 9)];
    let mut table = Table::new(inner);
    assert!(table.push(mem, 5u32).is_ok());
    assert!(mem.charge(inner, 100));
    assert!(mem.used(outer) > 0);
    let charged = mem.used(outer);
    assert_eq!(mem.close(outer), charged);
    assert_eq!(mem.used(root), SMALL, "only what the root itself holds");
    assert!(buffers.iter().all(|buffer| mem.holder(buffer).is_none()));
    assert!(buffers.iter().all(|buffer| mem.bytes(buffer).is_empty()));
    assert_eq!(
        (mem.used(outer), mem.used(inner), mem.room(inner)),
        (0, 0, 0)
    );
    assert!(mem.grant(inner, Size::Small).is_none());
    let mut more = 0u32;
    while table.push(mem, more).is_ok() {
        more += 1;
        assert!(more < 100, "a table of a closed account does not grow");
    }
    assert_eq!(mem.used(root), SMALL, "and charges no one");
    assert_eq!(mem.bytes(&kept).len(), 4);
    assert_eq!(mem.audit(), Ok(()));
}

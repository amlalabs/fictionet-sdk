//! What the allocator promises of buffers, packets and tables, stated as
//! properties and checked on the heap and on fixed memory. Every order of
//! its calls is walked inside the crate, in `mem/orders.rs`.

use fictionet_core::{AccountId, Backing, Buffer, Fork, Held, Mem, Packet, Path, Size, Table};

/// Runs a case on an allocator of so many bytes on the heap, and on one
/// over fixed memory of the same size.
macro_rules! on_both {
    ($bytes:expr, |$mem:ident| $case:block) => {{
        {
            let $mem = &mut Mem::heap($bytes);
            $case
        }
        {
            let $mem = &mut Mem::fixed(vec![0u8; $bytes].into_boxed_slice());
            $case
        }
    }};
}

/// A fresh buffer with `front` bytes of headroom and the bytes `0..len`.
fn filled<B: Backing>(mem: &mut Mem<B>, account: AccountId, front: usize, len: u8) -> Buffer {
    let mut buffer = mem.grant(account, Size::Small).expect("a slab");
    assert!(mem.leave_front(&mut buffer, front));
    let bytes: Vec<u8> = (0..len).collect();
    assert_eq!(mem.append(&mut buffer, &bytes), bytes.len());
    buffer
}

#[test]
fn a_split_at_any_point_loses_nothing_and_charges_nothing() {
    on_both!(4096, |mem| {
        let root = mem.root();
        for at in 0..=20usize {
            let mut first = filled(mem, root, 8, 20);
            let whole = mem.bytes(&first).to_vec();
            let (charged, front, back) =
                (mem.used(root), mem.headroom(&first), mem.tailroom(&first));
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
            assert_eq!(
                mem.charged(&first) + mem.charged(&rest),
                Size::Small.bytes()
            );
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
    });
}

#[test]
fn the_parts_of_a_split_do_not_write_into_each_other() {
    on_both!(4096, |mem| {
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
    });
}

#[test]
fn a_slab_is_free_when_its_last_part_is_given_back() {
    on_both!(Size::Small.bytes(), |mem| {
        let root = mem.root();
        let mut one = filled(mem, root, 0, 30);
        let mut two = mem.split(&mut one, 10).expect("a cut");
        let three = mem.split(&mut two, 10).expect("a cut");
        for part in [one, three] {
            mem.free(part);
            assert!(
                mem.grant(root, Size::Small).is_none(),
                "a part still refers to the slab"
            );
        }
        mem.free(two);
        assert_eq!(mem.used(root), 0);
        let again = mem.grant(root, Size::Small).expect("the slab, free again");
        assert_eq!(mem.tailroom(&again), Size::Small.bytes());
    });
}

#[test]
fn shared_bytes_are_never_written_again() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let reader = mem.open(root, 1024).expect("an account");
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
    });
}

#[test]
fn shared_bytes_become_writable_only_after_the_last_share_is_freed() -> Result<(), &'static str> {
    on_both!(4096, |mem| {
        for survivor in 0..3 {
            let root = mem.root();
            let mut original = mem.grant(root, Size::Small).ok_or("buffer")?;
            let payload = [1, 2, 3, 4];
            assert_eq!(mem.append(&mut original, &payload), payload.len());
            let first = mem.share(&original, root).ok_or("first share")?;
            let second = mem.share(&first, root).ok_or("second share")?;
            let mut buffers = [Some(original), Some(first), Some(second)];
            for buffer in buffers.iter().flatten() {
                assert!(mem.bytes_mut(buffer).is_none());
            }
            for (index, entry) in buffers.iter_mut().enumerate() {
                if index != survivor {
                    assert!(mem.bytes_mut(entry.as_ref().ok_or("live share")?).is_none());
                    mem.free(entry.take().ok_or("released share")?);
                }
            }
            let mut remaining = buffers
                .get_mut(survivor)
                .and_then(Option::take)
                .ok_or("survivor")?;
            let writable = mem.bytes_mut(&remaining).ok_or("unique bytes")?;
            writable.reverse();
            assert!(mem.bytes(&remaining).iter().eq(payload.iter().rev()));
            remaining.chop(payload.len());
            assert_eq!(mem.append(&mut remaining, &payload), payload.len());
            remaining.skip(payload.len());
            assert!(mem.prepend(&mut remaining, &payload));
            assert_eq!(mem.audit(), Ok(()));
            mem.free(remaining);
            assert_eq!(mem.used(root), 0);
        }
    });
    Ok(())
}

#[test]
fn the_first_buffer_keeps_its_room_around_what_it_shared() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let mut first = filled(mem, root, 8, 20);
        let second = mem.share(&first, root).expect("room for the share");
        assert_eq!(mem.headroom(&first), 8);
        assert!(mem.prepend(&mut first, b"header!!"));
        assert_eq!(mem.append(&mut first, b"trailer"), 7);
        assert_eq!(mem.bytes(&first).get(8..28), Some(mem.bytes(&second)));
        assert_eq!(mem.audit(), Ok(()));
    });
}

#[test]
fn a_share_that_its_account_has_no_room_for_changes_nothing() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let tight = mem.open(root, 19).expect("an account");
        let mut first = filled(mem, root, 8, 20);
        assert!(mem.share(&first, tight).is_none());
        assert_eq!(mem.used(tight), 0);
        assert!(mem.prepend(&mut first, b"x"), "nothing was shared");
        first.skip(1);
        first.chop(1);
        assert!(mem.share(&first, tight).is_some(), "19 bytes fit");
        assert_eq!(mem.used(tight), 19);
    });
}

#[test]
fn a_waiter_whose_request_cannot_be_met_holds_no_one_back() {
    on_both!(Size::Small.bytes() + Size::Medium.bytes(), |mem| {
        let root = mem.root();
        let (mut big, mut small) = (Path::new(), Path::new());
        assert!(big.push(1) && small.push(2));
        let held = mem.grant(root, Size::Small).expect("a slab");
        let plain = Size::Medium.bytes();
        assert!(mem.charge(root, plain));
        assert!(
            mem.alloc(root, Size::Large, &big).is_none(),
            "larger than the whole limit"
        );
        assert!(mem.alloc(root, Size::Small, &small).is_none());
        assert_eq!(mem.waiting(), 2);
        mem.free(held);
        let mut ready = Path::new();
        assert!(mem.next_ready(&mut ready));
        assert_eq!(ready, small, "the younger waiter, whose request fits");
        assert!(!mem.next_ready(&mut ready));
        assert!(mem.alloc(root, Size::Small, &small).is_some());
        assert_eq!(mem.waiting(), 1);
        assert_eq!(mem.audit(), Ok(()));
    });
}

#[test]
fn memory_is_held_for_the_oldest_waiter_until_it_asks_again() {
    on_both!(Size::Small.bytes(), |mem| {
        let root = mem.root();
        let paths: Vec<Path> = (0..3u32)
            .map(|place| {
                let mut path = Path::new();
                assert!(path.push(place));
                path
            })
            .collect();
        let mut held = mem.grant(root, Size::Small).expect("the one slab");
        for path in &paths {
            assert!(mem.alloc(root, Size::Small, path).is_none());
        }
        for path in &paths {
            mem.free(held);
            assert!(
                mem.grant(root, Size::Small).is_none(),
                "the slab is held for a waiter"
            );
            let mut ready = Path::new();
            assert!(mem.next_ready(&mut ready));
            assert_eq!(&ready, path, "oldest first");
            held = mem.alloc(root, Size::Small, path).expect("the held buffer");
        }
        assert_eq!((mem.waiting(), mem.ready()), (0, 0));
    });
}

#[test]
fn a_packet_is_its_buffers_in_order() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let mut packet = Packet::new(7u16, root);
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
    });
}

#[test]
fn a_packet_crosses_to_another_account_whole_or_not_at_all() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let slab = Size::Small.bytes();
        let from = mem.open(root, 4 * slab).expect("an account");
        let wide = mem.open(root, 3 * slab).expect("an account");
        let narrow = mem.open(root, 3 * slab - 1).expect("an account");
        let mut packet = Packet::new((), root);
        for _ in 0..3 {
            let buffer = filled(mem, from, 0, 9);
            assert!(packet.push_back(mem, buffer).is_ok());
        }
        assert!(
            !packet.hand(mem, narrow),
            "one byte short for the third buffer"
        );
        assert_eq!((mem.used(from), mem.used(narrow)), (3 * slab, 0));
        assert!(packet.parts().all(|part| mem.holder(part) == Some(from)));
        assert!(packet.hand(mem, wide));
        assert_eq!((mem.used(from), mem.used(wide)), (0, 3 * slab));
        assert!(packet.parts().all(|part| mem.holder(part) == Some(wide)));
        assert_eq!(mem.audit(), Ok(()));
        mem.close(wide);
        assert!(packet.parts().all(|part| mem.holder(part).is_none()));
        packet.free(mem);
        assert_eq!(mem.used(root), 0);
    });
}

#[test]
fn a_table_grows_while_its_account_has_room_and_no_further() {
    on_both!(4096, |mem| {
        let root = mem.root();
        for limit in [0usize, 7, 8, 64, 100, 1000] {
            let account = mem.open(root, limit).expect("an account");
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
            assert_eq!(mem.audit(), Ok(()));
            if limit % 2 == 0 {
                table.free(mem);
                assert_eq!(mem.used(account), 0);
            }
            mem.close(account);
            assert_eq!(
                mem.used(root),
                0,
                "the account took the table's charge with it"
            );
        }
    });
}

#[test]
fn a_table_keeps_what_was_pushed_through_removals() {
    on_both!(4096, |mem| {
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
    });
}

#[test]
fn a_copy_has_the_same_bytes_and_room_and_is_its_own_buffer() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let child = mem.open(root, 2 * Size::Small.bytes()).expect("an account");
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
    });
}

#[test]
fn a_copy_of_a_part_has_that_part_alone() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let mut first = filled(mem, root, 8, 20);
        let rest = mem.split(&mut first, 5).expect("a cut");
        let copy = rest.copy(mem).expect("a slab");
        assert_eq!(mem.bytes(&copy), mem.bytes(&rest));
        mem.free(rest);
        mem.free(first);
        assert_eq!(mem.bytes(&copy).len(), 15);
        let stale = copy.copy(mem).expect("a slab");
        mem.free(copy);
        mem.free(stale);
        assert_eq!(mem.used(root), 0);
        assert_eq!(mem.audit(), Ok(()));
    });
}

/// What a fork is just after it is taken: `forked` in `copy` is what
/// `keeps` is in `mem`.
fn a_fork_of<B: Backing, C: Backing>(mem: &Mem<B>, keeps: &Keeps, copy: &Mem<C>, forked: &Keeps) {
    assert_eq!(
        (forked.count, forked.packet.meta),
        (keeps.count, keeps.packet.meta)
    );
    assert_eq!(forked.packet, keeps.packet, "the same ids");
    assert_eq!(forked.spare, keeps.spare);
    assert_eq!(copy.used(copy.root()), mem.used(mem.root()));
    for (theirs, ours) in forked.packet.parts().zip(keeps.packet.parts()) {
        assert_eq!(copy.bytes(theirs), mem.bytes(ours));
    }
    assert_eq!(copy.audit(), Ok(()));
}

/// A machine's state, for the fork below: a plain count, which is cloned,
/// and what holds buffers, which is forked.
#[derive(Fork)]
struct Keeps {
    count: u32,
    #[fork]
    packet: Packet<u8>,
    #[fork]
    spare: Option<Buffer>,
}

#[test]
fn a_fork_keeps_every_id_and_shares_no_bytes() {
    on_both!(4096, |mem| {
        let root = mem.root();
        let mut packet = Packet::new(7, root);
        let buffer = filled(mem, root, 8, 20);
        assert!(packet.push_back(mem, buffer).is_ok());
        let mut keeps = Keeps {
            count: 3,
            packet,
            spare: Some(filled(mem, root, 0, 5)),
        };
        let (mut heap, mut on_heap) = mem.fork(&keeps);
        let (fixed, on_fixed) = mem
            .fork_onto(vec![0u8; 4096].into_boxed_slice(), &keeps)
            .expect("as much memory");
        let small = mem.fork_onto(vec![0u8; 64].into_boxed_slice(), &keeps);
        assert_eq!(
            small.err().map(|bytes| bytes.len()),
            Some(64),
            "handed back"
        );

        a_fork_of(mem, &keeps, &heap, &on_heap);
        a_fork_of(mem, &keeps, &fixed, &on_fixed);

        let ours: Vec<u8> = keeps
            .packet
            .parts()
            .flat_map(|part| mem.bytes(part).to_vec())
            .collect();
        for part in on_heap.packet.parts_mut() {
            assert!(heap.prepend(part, b"fork"));
        }
        if let Some(spare) = on_heap.spare.take() {
            heap.free(spare);
        }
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
        assert_eq!(heap.audit(), Ok(()));

        for part in keeps.packet.parts_mut() {
            part.chop(usize::MAX);
        }
        if let Some(spare) = keeps.spare.take() {
            mem.free(spare);
        }
        assert_eq!(
            fixed.bytes(on_fixed.spare.as_ref().expect("its own")).len(),
            5
        );
        assert_eq!(
            fixed.into_backing().bytes().len(),
            4096,
            "handed back at the end"
        );
        assert_eq!(mem.audit(), Ok(()));
    });
}

#[test]
fn packet_storage_grows_only_while_its_account_can_pay() -> Result<(), &'static str> {
    on_both!(1 << 16, |mem| {
        let root = mem.root();
        for limit in [0, 63, 128, 511, 1024] {
            let account = mem.open(root, limit).ok_or("account")?;
            let mut packet = Packet::new((), account);
            let mut accepted = Vec::new();
            loop {
                let buffer = filled(mem, root, 0, 9);
                let bytes = mem.bytes(&buffer).to_vec();
                let used = mem.used(account);
                match packet.push_back(mem, buffer) {
                    Ok(()) => {
                        accepted.extend_from_slice(&bytes);
                        assert!(mem.used(account) > 0);
                        assert!(mem.used(account) <= limit);
                    }
                    Err(buffer) => {
                        assert_eq!(mem.used(account), used);
                        assert_eq!(mem.bytes(&buffer), bytes);
                        assert_eq!(mem.holder(&buffer), Some(root));
                        let count = packet.count();
                        let buffer = match packet.push_front(mem, buffer) {
                            Err(buffer) => buffer,
                            Ok(()) => return Err("front growth accepted without room"),
                        };
                        assert_eq!(packet.count(), count);
                        mem.free(buffer);
                        break;
                    }
                }
            }
            let joined: Vec<_> = packet
                .parts()
                .flat_map(|buffer| mem.bytes(buffer))
                .copied()
                .collect();
            assert_eq!(joined, accepted);
            packet.free(mem);
            assert_eq!(mem.used(account), 0);
            mem.close(account);
            assert_eq!(mem.used(root), 0);
            assert_eq!(mem.audit(), Ok(()));
        }
    });
    Ok(())
}

#[test]
fn packet_handoffs_preserve_mixed_holders_on_failure_and_accept_ancestors()
-> Result<(), &'static str> {
    on_both!(1 << 16, |mem| {
        let root = mem.root();
        let parent = mem.open(root, 4096).ok_or("parent")?;
        let first = mem.open(parent, 2048).ok_or("first")?;
        let second = mem.open(parent, 2048).ok_or("second")?;
        let narrow = mem.open(root, 1023).ok_or("recipient")?;
        let mut packet = Packet::new((), root);
        for index in 0..8 {
            let buffer = filled(mem, if index % 2 == 0 { first } else { second }, 0, 9);
            assert!(packet.push_back(mem, buffer).is_ok());
        }
        let before: Vec<_> = packet.parts().map(|part| mem.holder(part)).collect();
        assert!(!packet.hand(mem, narrow));
        assert_eq!(
            packet
                .parts()
                .map(|part| mem.holder(part))
                .collect::<Vec<_>>(),
            before
        );
        assert_eq!(mem.used(narrow), 0);
        assert!(packet.hand(mem, parent));
        assert!(packet.parts().all(|part| mem.holder(part) == Some(parent)));
        assert_eq!((mem.used(first), mem.used(second)), (0, 0));
        assert!(packet.hand(mem, second));
        assert!(packet.parts().all(|part| mem.holder(part) == Some(second)));
        assert_eq!(mem.audit(), Ok(()));
        packet.free(mem);
        assert_eq!(mem.used(root), 0);
    });
    Ok(())
}

//! Route lookup with normal IPv4 subnets, or hostile IPv6 ties and
//! aggregate checks, in tables of 64, 256 and 1024 rows. One call is one
//! lookup.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::Source;
use fictionet_core::net::Address;
use fictionet_core::routes::{Action, Prefix, Route, Router};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

#[derive(Clone, Copy)]
struct List<'a, T>(&'a [T]);

impl<T: Copy> Source<T> for List<'_, T> {
    fn next(&mut self) -> Option<T> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }
}

const ADDRESS6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

/// IPv4 subnets 10.0.n.0/24, one per row, under one 10.0.0.0/8 aggregate;
/// each lookup goes to the next subnet.
#[divan::bench(consts = [64, 256, 1024])]
fn normal<const N: usize>(bencher: Bencher<'_, '_>) {
    lookups::<N>(bencher, false);
}

/// Every row the same IPv6 /128, under 64 aggregates of every length
/// covering it; every lookup is for that address.
#[divan::bench(consts = [64, 256, 1024])]
fn hostile<const N: usize>(bencher: Bencher<'_, '_>) {
    lookups::<N>(bencher, true);
}

fn lookups<const N: usize>(bencher: Bencher<'_, '_>, hostile: bool) {
    let rows: [Route<usize>; N] = std::array::from_fn(|index| Route {
        prefix: if hostile {
            Prefix::new(Address::V6(ADDRESS6), 128).unwrap()
        } else {
            Prefix::new(
                Address::V4(0x0a00_0000 + u32::try_from(index).unwrap() * 256),
                24,
            )
            .unwrap()
        },
        action: Action::Forward(index),
    });
    let generated: [Prefix; 64] = std::array::from_fn(|index| {
        if hostile {
            Prefix::new(Address::V6(ADDRESS6), u8::try_from(index).unwrap()).unwrap()
        } else {
            Prefix::new(Address::V4(0x0a00_0000), 8).unwrap()
        }
    });
    let aggregates = if hostile {
        &generated[..]
    } else {
        &generated[..1]
    };
    let router: Router<usize, _, N> =
        Router::configure(List(aggregates), &mut List(&rows)).unwrap();
    let destination = |iteration: u64| {
        if hostile {
            Address::V6(ADDRESS6)
        } else {
            Address::V4(0x0a00_0001 + u32::try_from(iteration % N as u64).unwrap() * 256)
        }
    };
    // The hop each lookup should find: subnet n for normal, the first of
    // the tied rows for hostile.
    let expected = |iteration: u64| {
        if hostile {
            0
        } else {
            usize::try_from(iteration % N as u64).unwrap()
        }
    };
    let mut iteration = 0u64;
    let mut checksum = 0u64;
    let calls = Bench::new(bencher)
        .steady_state()
        .case(if hostile { "hostile" } else { "normal" })
        .run(|| {
            let found = black_box(&router).lookup(black_box(destination(iteration)));
            if let Some(Route {
                action: Action::Forward(hop),
                ..
            }) = found
            {
                checksum = checksum.wrapping_add(hop as u64 + 1);
            }
            iteration += 1;
        });
    assert_eq!(calls, iteration);
    let wanted = (0..iteration).fold(0u64, |sum, i| sum.wrapping_add(expected(i) as u64 + 1));
    assert_eq!(checksum, wanted, "every lookup found its row");
}

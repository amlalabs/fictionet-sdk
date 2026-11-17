//! Route lookup with normal IPv4 subnets or hostile IPv6 ties and aggregate
//! checks. Run `cargo bench -p fictionet-core --bench routes -- normal 1000000
//! 256` or choose `hostile`. Measure process CPU time or instruction counts
//! on the executable; zero iterations measure setup alone.

use fictionet_core::Source;
use fictionet_core::routes::{Action, Address, Prefix, Route, Router};
use std::hint::black_box;

#[derive(Clone, Copy)]
struct List<'a, T>(&'a [T]);

impl<T: Copy> Source<T> for List<'_, T> {
    fn next(&mut self) -> Option<T> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }
}

fn run<const N: usize>(hostile: bool, iterations: u64) {
    let address6 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
    let rows: [Route<usize>; N] = std::array::from_fn(|index| Route {
        prefix: if hostile {
            Prefix::new(Address::V6(address6), 128).unwrap()
        } else {
            Prefix::new(Address::V4(0x0a00_0000 + (index as u32) * 256), 24).unwrap()
        },
        action: Action::Forward(index),
    });
    let generated: [Prefix; 64] = std::array::from_fn(|index| {
        if hostile {
            Prefix::new(Address::V6(address6), index as u8).unwrap()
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
    let mut checksum = 0u64;
    for iteration in 0..iterations {
        let destination = if hostile {
            Address::V6(address6)
        } else {
            Address::V4(0x0a00_0001 + ((iteration % N as u64) as u32) * 256)
        };
        if let Some(Route {
            action: Action::Forward(hop),
            ..
        }) = black_box(&router).lookup(black_box(destination))
        {
            checksum = checksum.wrapping_add(hop as u64 + 1);
        }
    }
    println!(
        "{}: {iterations} lookups, {N} rows, {} aggregates, checksum {}",
        if hostile { "hostile" } else { "normal" },
        aggregates.len(),
        black_box(checksum)
    );
}

fn measure(hostile: bool, iterations: u64, rows: usize) {
    match rows {
        64 => run::<64>(hostile, iterations),
        256 => run::<256>(hostile, iterations),
        1024 => run::<1024>(hostile, iterations),
        _ => panic!("choose 64, 256 or 1024 rows"),
    }
}

fn main() {
    let mut arguments = std::env::args().skip(1).filter(|arg| arg != "--bench");
    match arguments.next().as_deref() {
        None => {
            for rows in [64, 256, 1024] {
                measure(false, 100_000, rows);
                measure(true, 100_000, rows);
            }
        }
        Some(mode) => {
            assert!(matches!(mode, "normal" | "hostile"));
            let iterations = arguments
                .next()
                .expect("provide ITERATIONS")
                .parse()
                .expect("ITERATIONS must be an integer");
            let rows = arguments
                .next()
                .expect("provide ROWS")
                .parse()
                .expect("ROWS must be an integer");
            assert!(arguments.next().is_none());
            measure(mode == "hostile", iterations, rows);
        }
    }
}

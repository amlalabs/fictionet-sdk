use fictionet_engine_link::neighbor::{Neighbor, Neighbors};
use std::hint::black_box;

const ITERATIONS: u64 = 10_000_000;
const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

fn address(last: u8) -> [u8; 16] {
    let mut address = [0; 16];
    address[0] = 0xfe;
    address[1] = 0x80;
    address[15] = last;
    address
}

fn run(case: &str) {
    let mut neighbors = Neighbors::<(usize, usize), 64, 4>::new();
    let initial = if case == "single" { 1 } else { 64 };
    for key in 0..initial {
        assert!(neighbors.learn(address(key), MAC, None, 0).is_some());
    }
    match case {
        "single" | "full-known" => {
            for now in 0..ITERATIONS {
                black_box(black_box(&mut neighbors).learn(black_box(address(0)), MAC, None, now));
            }
        }
        "full-unknown" => {
            for now in 0..ITERATIONS {
                black_box(black_box(&mut neighbors).learn(black_box(address(64)), MAC, None, now));
            }
        }
        "changed" => {
            for now in 0..ITERATIONS {
                let mut mac = MAC;
                mac[5] = (now & 1) as u8;
                black_box(black_box(&mut neighbors).learn(black_box(address(0)), mac, None, now));
            }
        }
        "confirm" => {
            for now in 0..ITERATIONS {
                black_box(&mut neighbors).confirm(black_box(address(0)), now, 30_000);
            }
        }
        "retain-full" => {
            let at = neighbors.learn(address(0), MAC, None, 0).expect("live row");
            for offset in 0..4 {
                neighbors
                    .retain(at, (offset, 1500))
                    .expect("pending packet");
            }
            for _ in 0..ITERATIONS {
                let _ = black_box(black_box(&mut neighbors).retain(at, black_box((4, 1500))));
            }
        }
        "release-packet" => {
            let at = neighbors.learn(address(0), MAC, None, 0).expect("live row");
            for _ in 0..ITERATIONS {
                let _ = black_box(black_box(&mut neighbors).retain(at, black_box((0, 1500))));
                black_box(black_box(&mut neighbors).release(at));
            }
        }
        _ => panic!("unknown case"),
    }
    black_box(neighbors);
    println!("{case}: {ITERATIONS} operations");
}

fn main() {
    println!("neighbor row bytes: {}", std::mem::size_of::<Neighbor>());
    println!(
        "table item bytes: {}",
        std::mem::size_of::<Option<([u8; 16], Neighbor)>>()
    );
    match std::env::args().nth(1).as_deref() {
        None | Some("--bench") => {
            for case in [
                "single",
                "full-known",
                "full-unknown",
                "changed",
                "confirm",
                "retain-full",
                "release-packet",
            ] {
                run(case);
            }
        }
        Some(case) => run(case),
    }
}

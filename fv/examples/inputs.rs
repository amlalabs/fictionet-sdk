//! Writes the inputs `cargo xtask fv` runs each fuzz target on:
//! `<dir>/<target>/seed-<n>`, the target's seeds, and
//! `<dir>/<target>/random-<n>`, bytes from a fixed generator. Each file
//! starts with the six zero bytes of the driver's header (`src/driver.rs`).
//!
//! ```sh
//! cargo run --release --example inputs -- <dir> [random inputs per target] [target]...
//! ```

use std::path::PathBuf;

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().expect("an output directory"));
    let random: usize = args.next().map_or(256, |n| n.parse().expect("a count"));
    let only: Vec<String> = args.collect();
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for target in fictionet_fv::TARGETS {
        if !only.is_empty() && !only.iter().any(|t| t == target.name) {
            continue;
        }
        let out = dir.join(target.name);
        std::fs::create_dir_all(&out).expect("the target's directory");
        let write = |name: String, payload: &[u8]| {
            let mut file = vec![0u8; 6];
            file.extend_from_slice(payload);
            std::fs::write(out.join(name), file).expect("an input file");
        };
        for (n, seed) in (target.seeds)().iter().enumerate() {
            write(format!("seed-{n}"), seed);
        }
        for n in 0..random {
            let len = (next() % 4096) as usize;
            let bytes: Vec<u8> = (0..len).map(|_| next() as u8).collect();
            write(format!("random-{n}"), &bytes);
        }
    }
}

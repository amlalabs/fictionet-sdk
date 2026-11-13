//! Runs fuzz targets in this process, on the host, over input files: the
//! quick check while writing one. A broken property panics and names
//! itself. `cargo xtask fv` runs the riscv64 programs.
//!
//! ```sh
//! cargo run --release --example check -- <dir from the inputs example> [target]...
//! ```

use std::path::PathBuf;
use std::sync::Mutex;

static CURRENT: Mutex<String> = Mutex::new(String::new());

fn main() {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if let Ok(current) = CURRENT.lock() {
            eprintln!("broken on {current}");
        }
        hook(info);
    }));
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().expect("an input directory"));
    let only: Vec<String> = args.collect();
    for target in fictionet_fv::TARGETS {
        if !only.is_empty() && !only.iter().any(|t| t == target.name) {
            continue;
        }
        let mut files: Vec<_> = std::fs::read_dir(dir.join(target.name))
            .expect("the target's inputs")
            .map(|e| e.expect("an entry").path())
            .collect();
        files.sort();
        for file in &files {
            let bytes = std::fs::read(file).expect("an input");
            *CURRENT.lock().expect("not poisoned") = format!("{}: {}", target.name, file.display());
            (target.run)(&bytes[6..]);
        }
        println!("{}: {} inputs held", target.name, files.len());
    }
}

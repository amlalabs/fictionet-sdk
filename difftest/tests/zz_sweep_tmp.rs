#![allow(missing_docs, clippy::pedantic, clippy::nursery)]
// Temporary measurement sweep; not committed.
#[test]
#[ignore]
fn sweep() {
    use fictionet_difftest::dst::{Pairing, PeerKind, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let from: u64 = std::env::var("SWEEP_FROM").unwrap().parse().unwrap();
    let n: u64 = std::env::var("SWEEP_N").unwrap().parse().unwrap();
    let threads = 16u64;
    let rows = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|sc| {
        for t in 0..threads {
            let rows = &rows;
            sc.spawn(move || {
                let mut seed = from + t;
                while seed < from + n {
                    let s = plan::generate(seed, 300);
                    for (subject, peer) in [(Kind::Ours, Kind::Smol), (Kind::Smol, Kind::Ours)] {
                        let (out, _) = run_sim(
                            &s,
                            Pairing {
                                subject,
                                peer: PeerKind::Sim(peer),
                            },
                        );
                        let c = out.no_hangs;
                        rows.lock().unwrap().push(format!(
                            "SWEEP {seed} {} hung={} at={:?} moves={} silent={} max_silent={} useless={} max_useless={}",
                            if subject == Kind::Ours { "ours" } else { "smol" },
                            c.hung(),
                            c.hung_at(),
                            c.moves,
                            c.silent,
                            c.max_silent,
                            c.useless,
                            c.max_useless
                        ));
                    }
                    seed += threads;
                }
            });
        }
    });
    for r in rows.into_inner().unwrap() {
        println!("{r}");
    }
}

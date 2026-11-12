//! `cargo xtask tls-verify`: the vendored rustls checked against the TLS
//! models in `verification/tls-rfc/`.
//!
//! | Command | Does |
//! | --- | --- |
//! | `tls-verify lean` | builds the Lean proofs in `verification/tls-rfc/lean` (record checks before decryption, nonce uniqueness and the order of records on the wire), fails on a proof left as `sorry`, and checks that each headline theorem rests only on Lean's standard axioms |
//! | `tls-verify vectors [seed]` | writes the Lean model's vectors (`lake exe gen`) and replays them against the real rustls: `record_vectors` (`rustls/src/budget/tests/record_vectors.rs`) and `nonce_vectors` (`rustls/src/common_state/nonce_vectors.rs`); the seed defaults to 1 |
//! | `tls-verify handshake-trace` | logs real handshakes of the vendored server (`rustls/src/server/hs_trace.rs`) and checks each log against `verification/tls-rfc/tla/Handshake.tla` with `HandshakeTrace.tla` (`tls_verify_handshake.rs`) |
//! | `tls-verify record-trace` | logs a real budgeted server and client under seeded schedules (`rustls/src/budget/record_trace.rs`) and checks each log against `verification/tls-rfc/tla/Record.tla` with `RecordTrace.tla` (`tls_verify_record.rs`) |
//! | `tls-verify resources` | the resource properties (`verification/tls/README.md`): the counted Kani harnesses of rustls's read buffer, `Join.tla`'s configs, and the costed replays of rustls (`budget::costs`) and the layer (`tests/it/tls_costs.rs`) |
//!
//! Everything is written under a fresh run directory in `tls-verify/` in
//! Cargo's target directory (`CARGO_TARGET_DIR`, or `target/`). `LAKE`
//! names `lake` (`lake` when unset).

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::Result;
use crate::report::{Report, logged};
use crate::resources::{self, Replay, Target};

/// The counter, charge admission, protocol state, adapter ownership,
/// handshake descriptors and record joining (`verification/tls/kani/`).
const KANI_STATE: &[&str] = &[
    "counting::proofs::the_counter_sees_every_allocation",
    "budget::charge_proofs::growth_refuses_overflow_and_preserves_the_charge",
    "conn::state::proofs::state_admission_and_last_release_cover_the_allocation",
    "conn::state::proofs::a_failed_state_dispatch_frees_before_refunding",
    "conn::state::proofs::generated_dispatch_reuses_storage_and_keeps_payment",
    "budget::adapter_proofs::adapter_admission_and_final_owner_keep_the_header_paid",
];

const KANI_BUFFERS: &[&str] = &[
    "msgs::deframer::handshake::resource_proofs::span_growth_is_paid_and_refusal_keeps_input",
    "msgs::deframer::buffers::resource_proofs::reading_a_record_stays_within_its_charge",
    "msgs::deframer::buffers::resource_proofs::joining_three_records_stays_within_its_charge",
    "msgs::deframer::buffers::resource_proofs::joining_eight_records_copies_linearly",
];

const KANI_CRYPTO: &[&str] = &[
    "webpki::server_verifier::resource_proofs::configured_schemes_are_borrowed_without_allocation",
    "budget::crypto::proofs::concrete_crypto_admission_and_recycling_keep_storage_paid",
    "budget::crypto::proofs::empty_crypto_storage_does_not_allocate_or_charge",
];

// The layer's harnesses (`verification/tls/kani/join.rs`) are not run
// here: the three-record one did not finish in 25 minutes, CBMC following
// the budget's atomics and its lock (verification/tls/README.md, "Kani").

/// `Join.tla`'s configs: the code, and a control for each rule.
const TLC_RESOURCES: [&str; 5] = [
    "Join_base.cfg",
    "Join_without_doubling.cfg",
    "Join_without_chargeold.cfg",
    "Join_without_cap.cfg",
    "Join_without_parseroom.cfg",
];

const STATE_REPLAY: Replay = Replay {
    name: "costs-state",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &[
        "conn::state::tests",
        "budget::costs::adapter",
        "accepted_failure_frees_the_hello_before_refunding",
        "ccs_transition_reuses_paid_state",
        "a_state_without_room_gives_the_hello_back_unchanged",
        "a_flight_without_room_keeps_the_state_admission_and_hello",
    ],
};

const CRYPTO_REPLAY: Replay = Replay {
    name: "costs-crypto",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &["configured_signature_schemes_are_borrowed_without_allocating"],
};

const ADAPTER_REPLAY: Replay = Replay {
    name: "costs-tls-adapter",
    package: "fictionet",
    features: &[],
    targets: &[Target::Lib],
    filters: &["stdlib::services::tls::budget::tests"],
};

const BUFFER_REPLAY: Replay = Replay {
    name: "costs-fictionet-rustls",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &["budget::costs"],
};

/// The full suite includes each named component's replays.
const REPLAYS: &[Replay] = &[
    STATE_REPLAY,
    CRYPTO_REPLAY,
    ADAPTER_REPLAY,
    BUFFER_REPLAY,
    Replay {
        name: "costs-fictionet",
        package: "fictionet",
        features: &[],
        targets: &[Target::Test("it")],
        filters: &["tls::costs"],
    },
];

/// Runs `tls-verify` with the arguments after it.
pub fn run(args: &[String]) -> Result {
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["lean"] => lean(&Paths::new()?),
        ["vectors"] => vectors(&Paths::new()?, 1),
        ["vectors", seed] => vectors(&Paths::new()?, seed.parse()?),
        ["handshake-trace"] => crate::tls_verify_handshake::trace(),
        ["record-trace"] => crate::tls_verify_record::record(),
        ["resources"] => {
            let report = resources_report(&Paths::new()?)?;
            report.print();
            report.result("tls-verify")
        }
        ["resources", "state"] => {
            let paths = Paths::new()?;
            let mut report = resources::kani(
                &paths.root,
                &paths.out,
                "fictionet-rustls",
                &[KANI_STATE, KANI_CRYPTO].concat(),
                "10G",
            )?;
            report.absorb(state_models(&paths)?);
            for replay in [&STATE_REPLAY, &CRYPTO_REPLAY, &ADAPTER_REPLAY] {
                report.absorb(resources::replay(&paths.root, &paths.out, replay)?);
            }
            report.print();
            report.result("tls-verify state")
        }
        ["resources", "admission"] => {
            let paths = Paths::new()?;
            let mut report = resources::kani(
                &paths.root,
                &paths.out,
                "fictionet-rustls",
                &[
                    "counting::proofs::the_counter_sees_every_allocation",
                    "budget::charge_proofs::growth_refuses_overflow_and_preserves_the_charge",
                    "msgs::deframer::handshake::resource_proofs::span_growth_is_paid_and_refusal_keeps_input",
                ],
                "10G",
            )?;
            report.absorb(span_models(&paths)?);
            report.absorb(resources::replay(&paths.root, &paths.out, &BUFFER_REPLAY)?);
            report.print();
            report.result("tls-verify admission")
        }
        _ => Err(
            "expected tls-verify lean, vectors [seed], handshake-trace, record-trace or resources [admission|state]"
                .into(),
        ),
    }
}

/// The resource properties: Kani, TLC and the costed replays.
fn resources_report(paths: &Paths) -> Result<Report> {
    let mut report = Report::new("resources");
    report.absorb(resources::kani(
        &paths.root,
        &paths.out,
        "fictionet-rustls",
        &[KANI_STATE, KANI_CRYPTO, KANI_BUFFERS].concat(),
        "10G",
    )?);
    report.absorb(resources::tlc(
        &paths.root,
        &paths.out,
        &paths.root.join("verification/tls/tla"),
        "Join",
        &TLC_RESOURCES,
    )?);
    report.absorb(span_models(paths)?);
    report.absorb(state_models(paths)?);
    for replay in REPLAYS {
        report.absorb(resources::replay(&paths.root, &paths.out, replay)?);
    }
    Ok(report)
}

fn state_models(paths: &Paths) -> Result<Report> {
    resources::tlc(
        &paths.root,
        &paths.out,
        &paths.root.join("verification/tls/tla"),
        "SessionState",
        &[
            "SessionState_base.cfg",
            "SessionState_without_payment.cfg",
            "SessionState_without_freefirst.cfg",
            "SessionState_without_exportcharge.cfg",
            "SessionState_without_shareowner.cfg",
            "SessionState_without_refusal.cfg",
        ],
    )
}

fn span_models(paths: &Paths) -> Result<Report> {
    resources::tlc(
        &paths.root,
        &paths.out,
        &paths.root.join("verification/tls/tla"),
        "Spans",
        &[
            "Spans_base.cfg",
            "Spans_without_payfirst.cfg",
            "Spans_without_keepold.cfg",
            "Spans_without_freefirst.cfg",
            "Spans_without_admitfirst.cfg",
        ],
    )
}

/// Where the sources are and where the results go.
struct Paths {
    root: PathBuf,
    lean: PathBuf,
    out: PathBuf,
}

impl Paths {
    fn new() -> Result<Paths> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or("xtask lives in the repository")?
            .to_path_buf();
        let target = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .map(|dir| {
                if dir.is_relative() {
                    root.join(dir)
                } else {
                    dir
                }
            })
            .unwrap_or_else(|| root.join("target"));
        Ok(Paths {
            lean: root.join("verification").join("tls-rfc").join("lean"),
            out: crate::verification_run(&target.join("tls-verify"))?,
            root,
        })
    }
}

fn lake() -> Command {
    Command::new(std::env::var_os("LAKE").unwrap_or_else(|| "lake".into()))
}

/// Lean's standard axioms: what a finished proof may rest on.
const STANDARD_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

fn lean(paths: &Paths) -> Result {
    let (log, built) = logged(
        lake().arg("build").current_dir(&paths.lean),
        &paths.out.join("build.out"),
    )?;
    if !built {
        return Err(format!(
            "lake build failed; see {}",
            paths.out.join("build.out").display()
        )
        .into());
    }
    if log
        .lines()
        .any(|line| line.contains("declaration uses") && line.contains("sorry"))
    {
        return Err("a proof is left as sorry".into());
    }
    let (text, checked) = logged(
        lake()
            .args(["env", "lean", "TlsRecord/Axioms.lean"])
            .current_dir(&paths.lean),
        &paths.out.join("axioms.out"),
    )?;
    if !checked {
        return Err("TlsRecord/Axioms.lean does not check".into());
    }
    let mut theorems = 0;
    for line in text.lines() {
        if line.contains("does not depend on any axioms") {
            theorems += 1;
            continue;
        }
        let Some((theorem, rest)) = line.split_once(" depends on axioms: [") else {
            continue;
        };
        theorems += 1;
        let axioms = rest.trim_end_matches(']');
        for axiom in axioms.split(", ") {
            if !STANDARD_AXIOMS.contains(&axiom) {
                return Err(format!("{theorem} depends on {axiom}").into());
            }
        }
    }
    if theorems == 0 {
        return Err("TlsRecord/Axioms.lean printed no theorems".into());
    }
    println!("lean: every proof checks; {theorems} headline theorems rest on standard axioms only");
    Ok(())
}

fn vectors(paths: &Paths, seed: u64) -> Result {
    let dir = paths.out.join("vectors").join(seed.to_string());
    std::fs::create_dir_all(&dir)?;
    let (_, made) = logged(
        lake()
            .args(["exe", "gen"])
            .arg(&dir)
            .arg(seed.to_string())
            .current_dir(&paths.lean),
        &paths.out.join("gen.out"),
    )?;
    if !made {
        return Err(format!(
            "lake exe gen failed; see {}",
            paths.out.join("gen.out").display()
        )
        .into());
    }
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let (text, passed) = logged(
        Command::new(cargo)
            .args(["test", "-p", "fictionet-rustls", "--lib", "--"])
            .args(["--ignored", "--exact", "--nocapture"])
            .args([
                "budget::tests::record_vectors::record_vectors",
                "common_state::nonce_vectors::nonce_vectors",
            ])
            .env("TLS_RECORD_VECTORS", &dir)
            .current_dir(&paths.root),
        &paths.out.join("vectors.out"),
    )?;
    for line in text.lines().filter(|line| line.ends_with(" cases")) {
        println!("vectors: {line}");
    }
    if !passed || !text.contains("2 passed") {
        return Err(format!(
            "the replay failed; see {}",
            paths.out.join("vectors.out").display()
        )
        .into());
    }
    println!("vectors: seed {seed} passed");
    Ok(())
}

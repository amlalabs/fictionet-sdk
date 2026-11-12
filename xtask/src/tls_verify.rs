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
use crate::work_slice::Gib;

/// The counter itself and charge arithmetic, which every group rests on.
const KANI_COUNTER: &[&str] = &[
    "counting::proofs::the_counter_sees_every_allocation",
    "budget::charge_proofs::growth_refuses_overflow_and_preserves_the_charge",
];

/// Protocol state and adapter ownership (`verification/tls/kani/`).
const KANI_STATE: &[&str] = &[
    "conn::state::proofs::state_admission_and_last_release_cover_the_allocation",
    "conn::state::proofs::a_failed_state_dispatch_frees_before_refunding",
    "conn::state::proofs::generated_dispatch_reuses_storage_and_keeps_payment",
    "budget::adapter_proofs::adapter_admission_and_final_owner_keep_the_header_paid",
];

/// Kept handshake bytes: the TLS 1.2 client-authentication transcript.
const KANI_KEEP: &[&str] =
    &["hash_hs::resource_proofs::transcript_growth_is_admitted_paid_and_refunded_after_free"];

/// Tickets: storage shared after it is paid for, and a flight's encoding
/// grown for a ticket's message.
const KANI_TICKETS: &[&str] = &[
    "budget::keep::share_proofs::shared_storage_is_paid_before_it_is_made_and_until_the_last_owner_frees_it",
    "common_state::encoding_proofs::admitted_encoding_growth_is_paid_with_the_old_and_refunded_after_free",
];

/// Handshake descriptor admission.
const KANI_SPANS: &[&str] =
    &["msgs::deframer::handshake::resource_proofs::span_growth_is_paid_and_refusal_keeps_input"];

/// The read buffer and record joining.
const KANI_BUFFERS: &[&str] = &[
    "msgs::deframer::buffers::resource_proofs::reading_a_record_stays_within_its_charge",
    "msgs::deframer::buffers::resource_proofs::joining_three_records_stays_within_its_charge",
    "msgs::deframer::buffers::resource_proofs::joining_eight_records_copies_linearly",
];

/// Crypto ownership: key schedule, ciphers, exchanges, signers and the
/// retained hello copies they need.
const KANI_CRYPTO: &[&str] = &[
    "client::hs::declaration_proofs::verifier_declarations_accept_shrinkage_and_reject_each_growth",
    "msgs::handshake::order_proofs::extension_ordering_is_inline_and_preserves_required_positions",
    "client::hs::cookie_proofs::retry_cookie_copy_keeps_its_payment_after_operation_release",
    "crypto::hpke::proofs::hpke_operation_refuses_before_callbacks_and_keeps_its_outputs_paid",
    "budget::parse_proofs::retained_ech_copy_is_admitted_before_cloning",
    "webpki::server_verifier::resource_proofs::configured_schemes_are_borrowed_without_allocation",
    "client::common::name_proofs::client_name_is_retained_without_allocating",
    "budget::crypto::proofs::shared_parsed_storage_keeps_one_payment_until_last_drop",
    "budget::crypto::proofs::shared_storage_pays_alignment_and_refuses_a_short_header",
    "check::resource_proofs::content_error_construction_clone_and_display_do_not_allocate",
    "check::resource_proofs::static_general_error_construction_clone_and_display_do_not_allocate",
    "check::resource_proofs::unsupported_operation_error_conversion_clone_and_display_do_not_allocate",
    "budget::parse_proofs::client_alpn_clone_is_admitted_and_freed_before_refund",
    "tls12::message_proofs::server_key_exchange_copies_are_admitted_before_allocation",
    "tls12::message_proofs::client_key_exchange_payload_keeps_its_exact_payment",
    "server::server_conn::retention_proofs::retained_names_do_not_allocate",
    "crypto::signer::proofs::signing_storage_failure_frees_output_before_refunding",
    "crypto::signer::proofs::signing_storage_refuses_short_and_overflowing_admission",
    "crypto::tls12::proofs::generic_prf_borrows_fragments_without_heap_storage",
    "crypto::signer::proofs::signing_storage_retains_scratch_until_output_is_owned",
    "crypto::signer::proofs::signing_storage_adopts_output_before_scratch_refund",
    "crypto::signer::proofs::signing_storage_frees_an_oversized_output_before_refunding",
    "crypto::ring::tls13::resource_proofs::tls13_aes128_refusal_precedes_native_key_construction",
    "crypto::ring::tls13::resource_proofs::tls13_aes256_refusal_precedes_native_key_construction",
    "crypto::ring::tls13::resource_proofs::tls13_chacha_refusal_precedes_native_key_construction",
    "crypto::ring::tls13::resource_proofs::tls12_aes128_refusal_precedes_native_key_construction",
    "crypto::ring::tls13::resource_proofs::tls12_aes256_refusal_precedes_native_key_construction",
    "crypto::ring::tls13::resource_proofs::tls12_chacha_refusal_precedes_native_key_construction",
    "budget::crypto::proofs::concrete_crypto_admission_and_recycling_keep_storage_paid",
    "budget::crypto::proofs::exchange_output_outlives_its_consumed_owner_and_refunds_after_free",
    "budget::crypto::proofs::empty_crypto_storage_does_not_allocate_or_charge",
    "crypto::ring::hash::proofs::hash_construction_refuses_before_allocating",
    "crypto::ring::hash::proofs::hash_fork_pays_overlap_and_recycles_after_freeing",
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
    filters: &[
        "record_layer::costs",
        "server::hs_trace::cipher_admission_costs",
        "msgs::handshake_test::client_extension_order_has_no_heap_storage",
        "msgs::handshake_test::retry_confirmation_encoding_has_no_heap_storage",
        "client::hs::cookie_costs",
        "crypto::hpke::costs",
        "budget::costs::hello",
        "client::common::name_costs",
        "conn::key_update_costs",
        "check::costs",
        "configured_signature_schemes_are_borrowed_without_allocating",
        "client::ech::ownership_costs",
        "tls12::message_costs",
        "client::tls12::retained_costs",
        "server::server_conn::retention_costs",
        "tls12::costs::key_blocks_finished_and_exporters_use_no_heap_storage",
        "tls13::key_schedule::costs",
        "server::test::admission_tests",
        "crypto::ring::hash::costs",
        "crypto::ring::kx::costs",
        "crypto::ring::hmac::costs",
        "crypto::ring::sign::tests::signatures_costed_at_supported_key_limits",
    ],
};

const SDK_CRYPTO_REPLAY: Replay = Replay {
    name: "costs-sdk-crypto",
    package: "fictionet",
    features: &[],
    targets: &[Target::Lib],
    filters: &[
        "stdlib::services::tls::provider::key_exchange_costs",
        "stdlib::services::tls::provider::tests::signatures_costed_with_zero_entropy_at_key_limits",
        "stdlib::services::tls::provider::tests::seeded_rsa_signatures_stay_within_the_live_bound",
    ],
};

const ADAPTER_REPLAY: Replay = Replay {
    name: "costs-tls-adapter",
    package: "fictionet",
    features: &[],
    targets: &[Target::Lib],
    filters: &["stdlib::services::tls::budget::tests"],
};

/// Peer chains, transcripts and encodings kept by real handshakes.
const KEEP_REPLAY: Replay = Replay {
    name: "costs-keep",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &["budget::costs::keep"],
};

/// Tickets a server makes and opens, and sessions a client's store keeps.
const TICKETS_REPLAY: Replay = Replay {
    name: "costs-tickets",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &["budget::costs::tickets"],
};

const BUFFER_REPLAY: Replay = Replay {
    name: "costs-fictionet-rustls",
    package: "fictionet-rustls",
    features: &[],
    targets: &[Target::Lib],
    filters: &["budget::costs"],
};

/// Session state: protocol states, crypto ownership and the adapter.
const STATE_REPLAYS: &[&Replay] = &[
    &STATE_REPLAY,
    &CRYPTO_REPLAY,
    &SDK_CRYPTO_REPLAY,
    &ADAPTER_REPLAY,
];

/// The full suite includes each named component's replays.
const REPLAYS: &[Replay] = &[
    STATE_REPLAY,
    KEEP_REPLAY,
    TICKETS_REPLAY,
    CRYPTO_REPLAY,
    SDK_CRYPTO_REPLAY,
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
                &[KANI_COUNTER, KANI_STATE, KANI_CRYPTO].concat(),
                Gib(14),
            )?;
            report.absorb(state_models(&paths)?);
            for replay in STATE_REPLAYS {
                report.absorb(resources::replay(&paths.root, &paths.out, replay)?);
            }
            report.print();
            report.result("tls-verify state")
        }
        ["resources", "keep"] => {
            let paths = Paths::new()?;
            let mut report = resources::kani(
                &paths.root,
                &paths.out,
                "fictionet-rustls",
                &[KANI_COUNTER, KANI_KEEP].concat(),
                Gib(14),
            )?;
            report.absorb(keep_models(&paths)?);
            report.absorb(resources::replay(&paths.root, &paths.out, &KEEP_REPLAY)?);
            report.print();
            report.result("tls-verify keep")
        }
        ["resources", "tickets"] => {
            let paths = Paths::new()?;
            let mut report = resources::kani(
                &paths.root,
                &paths.out,
                "fictionet-rustls",
                &[KANI_COUNTER, KANI_TICKETS].concat(),
                Gib(14),
            )?;
            report.absorb(ticket_models(&paths)?);
            report.absorb(resources::replay(&paths.root, &paths.out, &TICKETS_REPLAY)?);
            report.print();
            report.result("tls-verify tickets")
        }
        ["resources", "admission"] => {
            let paths = Paths::new()?;
            let mut report = resources::kani(
                &paths.root,
                &paths.out,
                "fictionet-rustls",
                &[KANI_COUNTER, KANI_SPANS].concat(),
                Gib(14),
            )?;
            report.absorb(span_models(&paths)?);
            report.absorb(resources::replay(&paths.root, &paths.out, &BUFFER_REPLAY)?);
            report.print();
            report.result("tls-verify admission")
        }
        _ => Err(
            "expected tls-verify lean, vectors [seed], handshake-trace, record-trace or resources [admission|state|keep|tickets]"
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
        &[
            KANI_COUNTER,
            KANI_STATE,
            KANI_CRYPTO,
            KANI_SPANS,
            KANI_BUFFERS,
            KANI_KEEP,
            KANI_TICKETS,
        ]
        .concat(),
        Gib(14),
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
    report.absorb(keep_models(paths)?);
    report.absorb(ticket_models(paths)?);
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

fn keep_models(paths: &Paths) -> Result<Report> {
    resources::tlc(
        &paths.root,
        &paths.out,
        &paths.root.join("verification/tls/tla"),
        "Keep",
        &[
            "Keep_base.cfg",
            "Keep_without_roomfirst.cfg",
            "Keep_without_freefirst.cfg",
            "Keep_without_lastowner.cfg",
            "Keep_without_encodingroom.cfg",
        ],
    )
}

fn ticket_models(paths: &Paths) -> Result<Report> {
    resources::tlc(
        &paths.root,
        &paths.out,
        &paths.root.join("verification/tls/tla"),
        "Tickets",
        &[
            "Tickets_base.cfg",
            "Tickets_without_copy.cfg",
            "Tickets_without_payfirst.cfg",
            "Tickets_without_freefirst.cfg",
            "Tickets_without_roomfirst.cfg",
            "Tickets_without_admit.cfg",
            "Tickets_without_paiduntilsent.cfg",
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
        let target = crate::target_dir(&root);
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
    if !passed {
        return Err(format!(
            "the replay failed; see {}",
            paths.out.join("vectors.out").display()
        )
        .into());
    }
    println!("vectors: seed {seed} passed");
    Ok(())
}

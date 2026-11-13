//! `cargo xtask layer-verify resources`: the resource properties of the
//! runtime and layer machinery, SSH and WebSocket (verification/README.md,
//! "Resource properties"): the Kani harnesses in [`KANI_RESOURCES`] with
//! every allocation counted, TLC on the configs in [`TLC_RESOURCES`], and
//! the costed replays: the SSH coverage traces and the tests in
//! [`REPLAYS`]. The routing combinators and `Children` are explored on the
//! real code instead (`cargo xtask explore route children`).
//!
//! Everything is written under a fresh run directory in `layer-verify/`
//! in Cargo's target directory (`CARGO_TARGET_DIR`, or `target/`): TLC's
//! output in `tlc/`, and its state files in `states/`.
//!
//! TLC runs as `$JAVA -Xmx2g -cp $TLA2TOOLS tlc2.TLC -workers 2` (4 GiB for
//! the resource configs). `TLA2TOOLS` names `tla2tools.jar`, and `JAVA` a
//! Java 11 or later (`java` when unset).

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::Result;
use crate::report::Report;
use crate::resources::{self, Replay, Target};
use crate::work_slice::Gib;

/// The counted Kani harnesses: the counter itself, the charged containers
/// growing through a reallocation, the report store, a WebSocket message
/// assembled in fragments, and an SSH packet decoded before keys.
const KANI_RESOURCES: [&str; 11] = [
    "counting::proofs::the_counter_sees_every_allocation",
    "stdlib::layer::resource_proofs::a_full_charged_deque_grows_within_a_tight_budget",
    "stdlib::layer::resource_proofs::a_full_charged_vec_grows_within_a_tight_budget",
    "stdlib::layer::resource_proofs::charged_bytes_grow_within_their_budget_100",
    "stdlib::layer::resource_proofs::charged_bytes_grow_within_their_budget_160",
    "stdlib::layer::resource_proofs::kept_reports_are_charged_to_the_store",
    "stdlib::layer::resource_proofs::reports_past_the_store_are_omitted_with_nothing_kept",
    "stdlib::protocols::websocket::resource_proofs::a_message_of_two_fragments_stays_within_its_limit",
    "stdlib::protocols::websocket::resource_proofs::a_message_of_three_fragments_stays_within_its_limit",
    "stdlib::protocols::ssh::transport::resource_proofs::decoding_a_short_plain_packet_copies_only_the_packet",
    "stdlib::protocols::ssh::transport::resource_proofs::decoding_a_longer_plain_packet_copies_only_the_packet",
];

/// The resource models, each with its directory, module and configs: the
/// code, and a control for each property that the code before its fix, or
/// with a check removed, must violate.
const TLC_RESOURCES: [(&str, &str, &[&str]); 4] = [
    (
        "verification/layer/tla",
        "Growth",
        &[
            "Growth_base.cfg",
            "Growth_without_chargemove.cfg",
            "Growth_places_without_chargemove.cfg",
        ],
    ),
    (
        "verification/world-net/tla",
        "Memory",
        &[
            "Memory_base.cfg",
            "Memory_without_countfirst.cfg",
            "Memory_without_recordcost.cfg",
            "Memory_agentonpair.cfg",
            "Memory_without_chargereportfirst.cfg",
        ],
    ),
    (
        "verification/websocket/tla",
        "Assembly",
        &[
            "Assembly_base.cfg",
            "Assembly_without_clamp.cfg",
            "Assembly_without_checkfirst.cfg",
            "Assembly_without_heldiscapacity.cfg",
        ],
    ),
    (
        "verification/ssh-layer/tla",
        "TransportMemory",
        &[
            "TransportMemory_base.cfg",
            "TransportMemory_without_chargecopyfirst.cfg",
            "TransportMemory_without_chargescratch.cfg",
        ],
    ),
];

/// The costed replays: the SSH coverage traces on the production
/// transport, and in `tests/it` queued packets against what their queues
/// count and WebSocket messages in fragments.
const REPLAYS: [Replay; 2] = [
    Replay {
        name: "ssh-replay",
        package: "fictionet",
        features: &["tokio"],
        targets: &[Target::Lib],
        filters: &[
            "stdlib::protocols::ssh::transport::replay::transport_traces_replay_on_the_production_transport",
        ],
    },
    Replay {
        name: "costed-tests",
        package: "fictionet",
        features: &["tokio"],
        targets: &[Target::Test("it")],
        filters: &["world_memory::", "websocket_costs::"],
    },
];

/// Runs `layer-verify` with the arguments after it.
pub fn run(args: &[String]) -> Result {
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["resources"] => resources(),
        _ => Err("expected layer-verify resources".into()),
    }
}

/// The counted Kani harnesses, the resource configs, and the costed
/// replays.
fn resources() -> Result {
    let paths = Paths::new()?;
    let mut report = Report::new("resources");
    // Each harness in a `cargo kani` of its own, its log in a directory
    // of its own: run together, one after another, the deque's ran out of
    // 14 GiB, though alone it fits.
    for harness in KANI_RESOURCES {
        let name = harness.rsplit("::").next().unwrap_or(harness);
        report.absorb(resources::kani(
            &paths.root,
            &paths.out.join("kani").join(name),
            "fictionet",
            &[harness],
            Gib(14),
        )?);
    }
    for (dir, module, configs) in TLC_RESOURCES {
        report.absorb(resources::tlc(
            &paths.root,
            &paths.out,
            &paths.root.join(dir),
            module,
            configs,
        )?);
    }
    for replay in &REPLAYS {
        report.absorb(resources::replay(&paths.root, &paths.out, replay)?);
    }
    report.print();
    report.result("layer-verify")
}

/// Where the sources are and where the results go.
struct Paths {
    root: PathBuf,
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
            out: crate::verification_run(&target.join("layer-verify"))?,
            root,
        })
    }
}

pub struct Tlc {
    pub status: std::process::ExitStatus,
    pub text: String,
}

/// Run one model with bounded workers and heap, retaining its diagnostics.
pub fn tlc(root: &Path, dir: &Path, config: &Path, module: &Path, out: &Path) -> Result<Tlc> {
    let jar = std::env::var_os("TLA2TOOLS").ok_or("TLA2TOOLS must name tla2tools.jar")?;
    let java = std::env::var_os("JAVA").unwrap_or_else(|| "java".into());
    std::fs::create_dir_all(out.join("temp"))?;
    let output = Command::new(java)
        .arg("-Xmx2g")
        .arg(format!("-Djava.io.tmpdir={}", out.join("temp").display()))
        .arg(format!(
            "-DTLA-Library={}",
            root.join("verification/resources/tla").display()
        ))
        .arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-workers", "2", "-metadir"])
        .arg(out.join("states"))
        .arg("-config")
        .arg(config)
        .arg(module)
        .current_dir(dir)
        .output()?;
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    std::fs::write(out.join("tlc.out"), &text)?;
    Ok(Tlc {
        status: output.status,
        text,
    })
}

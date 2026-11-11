//! `cargo xtask quic-verify`: the QUIC verification in `verification/quic`.
//!
//! | Command | Does |
//! | --- | --- |
//! | `quic-verify versions` | the correctness of version two and version negotiation: packet types, Retry integrity, the negotiation decisions and Version Information in Kani, and `VersionNegotiation.tla`'s configs |
//! | `quic-verify transport` | receive reassembly, send descriptors and BBR in Kani, and the configs of `ReassemblyStorage.tla`, `ReceiveAdmission.tla` and `SendDescriptors.tla` |
//! | `quic-verify resources` | the resource properties of version negotiation: the counted Kani harnesses, and `VersionResources.tla`'s configs |
//! | `quic-verify all` | the three above |
//!
//! Every harness must report success, and every config must do what its
//! first line says. Output goes under a fresh run directory in
//! `quic-verify/` in Cargo's target directory. The replays that cost the
//! real key derivation and a server's Retry run with the engine's tests
//! (`initial_key_derivations_stay_within_their_room`,
//! `a_server_retry_allocates_nothing_beyond_its_buffer`).

use std::path::{Path, PathBuf};

use crate::Result;
use crate::lean_vectors::Report;
use crate::resources;

const COMMAND: &str = "quic-verify";

/// The engine's package.
const PACKAGE: &str = "fictionet-quinn-proto";

/// Each harness fits in 10 GiB, the cap on this workstation's jobs.
const KANI_MEMORY: &str = "10G";

/// One part of the verification: Kani harnesses of the engine, then TLC
/// configs, each listed with its module.
struct Suite {
    name: &'static str,
    kani: &'static [&'static str],
    tlc: &'static [(&'static str, &'static [&'static str])],
}

/// Version two and version negotiation: what each version's long header
/// types and Retry keys are, every decision `connection/negotiation.rs`
/// makes, the decoder's Version Information checks, and the negotiation as
/// a whole against an attacker on the path.
const VERSIONS: Suite = Suite {
    name: "versions",
    kani: &[
        "packet::version_packets::long_header_types_are_each_versions_rfc_bijection",
        "packet::version_packets::version_one_and_two_never_share_a_type_byte",
        "packet::version_packets::decoding_types_a_long_header_by_its_own_version",
        "packet::version_packets::encoded_initial_headers_decode_in_their_version",
        "packet::version_packets::encoded_zero_rtt_headers_decode_in_their_version",
        "packet::version_packets::encoded_handshake_headers_decode_in_their_version",
        "packet::version_packets::encoded_retry_headers_decode_in_their_version",
        "crypto::rustls::retry_integrity::retry_integrity_and_type_bits_follow_the_version",
        "crypto::rustls::retry_integrity::a_retry_in_an_unknown_version_is_never_valid",
        "connection::negotiation::version_negotiation::the_server_chooses_only_from_the_clients_offer",
        "connection::negotiation::version_negotiation::a_client_reacts_once_never_to_its_own_version_and_by_preference",
        "connection::negotiation::version_negotiation::the_downgrade_check_is_sound_and_complete",
        "connection::negotiation::version_negotiation::a_client_accepts_only_a_chosen_version_it_offered",
        "connection::negotiation::version_negotiation::initial_packets_are_admitted_only_in_their_version",
        "connection::negotiation::version_negotiation::zero_rtt_packets_are_admitted_only_in_their_version",
        "connection::negotiation::version_negotiation::handshake_packets_are_admitted_only_in_their_version",
        "connection::negotiation::version_negotiation::retry_packets_are_admitted_only_in_their_version",
        "transport_parameters::version_information_proofs::version_information_validates_all_versions_and_the_peer_role",
    ],
    tlc: &[(
        "VersionNegotiation",
        &[
            "VersionNegotiation_base.cfg",
            "VersionNegotiation_without_genuine.cfg",
            "VersionNegotiation_without_transcript.cfg",
            "VersionNegotiation_without_server_offer.cfg",
            "VersionNegotiation_without_try_offered.cfg",
            "VersionNegotiation_without_drop_other.cfg",
            "VersionNegotiation_with_negotiated_judged.cfg",
            "VersionNegotiation_without_settle_on_crypto.cfg",
            "VersionNegotiation_reaches_completion.cfg",
            "VersionNegotiation_reaches_upgrade.cfg",
            "VersionNegotiation_reaches_restart_upgrade.cfg",
        ],
    )],
};

/// Receive reassembly and send descriptors, each reserved before it is
/// allocated; BBR's bandwidth samples, rate conversion and startup window; acknowledgment only of packets whose frames were read.
const TRANSPORT: Suite = Suite {
    name: "transport",
    kani: &[
        "counting::proofs::the_counter_sees_every_allocation",
        "connection::assembler::resource_proofs::reassembly_copy_refuses_before_allocating",
        "connection::assembler::resource_proofs::reassembly_copy_and_slices_fit_the_reservation",
        "connection::assembler::resource_proofs::reassembly_descriptors_refuse_before_allocating",
        "connection::places::proofs::descriptor_growth_charges_the_old_places_while_they_move",
        "connection::places::proofs::descriptor_growth_without_room_for_the_move_allocates_nothing",
        "connection::send_buffer::descriptor_proofs::send_empty_descriptors_fit_their_reservation",
        "connection::send_buffer::descriptor_proofs::send_descriptors_refuse_before_allocating",
        "connection::send_buffer::descriptor_proofs::send_descriptors_fit_their_reservation",
        "congestion::bbr::bw_estimation::proofs::bbr_bandwidth_samples_expire_without_allocating",
        "congestion::bbr::bw_estimation::proofs::bbr_bandwidth_conversion_saturates_unrepresentable_rates",
        "congestion::bbr::proofs::bbr_startup_respects_its_target_window",
    ],
    tlc: &[
        (
            "ReassemblyStorage",
            &[
                "ReassemblyStorage_base.cfg",
                "ReassemblyStorage_without_descriptors.cfg",
                "ReassemblyStorage_without_copy.cfg",
                "ReassemblyStorage_without_moving.cfg",
                "ReassemblyStorage_early_release.cfg",
            ],
        ),
        (
            "ReceiveAdmission",
            &[
                "ReceiveAdmission_base.cfg",
                "ReceiveAdmission_before_frames.cfg",
                "ReceiveAdmission_reachable.cfg",
            ],
        ),
        (
            "SendDescriptors",
            &[
                "SendDescriptors_base.cfg",
                "SendDescriptors_without_reservation.cfg",
                "SendDescriptors_without_moving.cfg",
                "SendDescriptors_release_on_ack.cfg",
            ],
        ),
    ],
};

/// The counter's own check, then every storage of version negotiation:
/// Retry and Version Negotiation packets and tokens in the send buffer, a
/// client's Retry copy within its charge, and the version rules without
/// allocation. That a connection's Initial keys stay within the room it is
/// charged as it opens is the replay `initial_key_derivations_stay_within_their_room`.
const RESOURCES: Suite = Suite {
    name: "resources",
    kani: &[
        "counting::proofs::the_counter_sees_every_allocation",
        "connection::negotiation::negotiation_storage_proofs::negotiation_decisions_allocate_nothing",
        "packet::retry::retry_storage_proofs::a_server_tags_a_retry_in_its_send_buffer",
        "packet::retry::retry_storage_proofs::a_client_copies_a_retry_only_within_its_charge",
        "endpoint::version_negotiation_storage_proofs::version_negotiation_is_written_in_the_send_buffer",
        "token::token_storage_proofs::a_retry_token_is_sealed_in_place",
        "token::token_storage_proofs::a_returned_token_never_allocates",
        "version::version_storage_proofs::version_choices_allocate_nothing",
        "version::version_storage_proofs::version_information_is_encoded_in_place",
        "transport_parameters::version_information_proofs::version_information_body_checks_the_connection_without_allocating",
    ],
    tlc: &[(
        "VersionResources",
        &[
            "VersionResources_base.cfg",
            "VersionResources_without_chargeatopen.cfg",
            "VersionResources_without_coverderivation.cfg",
            "VersionResources_without_covertwosets.cfg",
            "VersionResources_without_droptriedfirst.cfg",
            "VersionResources_without_freefirst.cfg",
            "VersionResources_without_chargeretrycopy.cfg",
            "VersionResources_without_honorrefusal.cfg",
            "VersionResources_reaches_refusal.cfg",
            "VersionResources_reaches_upgrade.cfg",
            "VersionResources_reaches_restart_retry.cfg",
        ],
    )],
};

const SUITES: [Suite; 3] = [VERSIONS, TRANSPORT, RESOURCES];

/// Runs `quic-verify` with the arguments after it.
pub fn run(args: &[String]) -> Result {
    let suites: Vec<&Suite> = match args {
        [name] if name == "all" => SUITES.iter().collect(),
        [name] => SUITES.iter().filter(|suite| suite.name == name).collect(),
        _ => Vec::new(),
    };
    if suites.is_empty() {
        return Err("expected quic-verify versions, transport, resources or all".into());
    }
    let (root, out) = paths()?;
    let mut failed = Vec::new();
    for suite in suites {
        let report = verify(&root, &out, suite)?;
        report.print();
        if report.result(COMMAND).is_err() {
            failed.push(suite.name);
        }
    }
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!("{COMMAND}: {} failed", failed.join(", ")).into())
    }
}

/// The Kani harnesses of `suite`, then its TLC configs.
fn verify(root: &Path, out: &Path, suite: &Suite) -> Result<Report> {
    let mut report = Report::new(suite.name);
    let out = out.join(suite.name);
    report.absorb(resources::kani(
        root,
        &out,
        PACKAGE,
        suite.kani,
        KANI_MEMORY,
    )?);
    for (module, configs) in suite.tlc {
        report.absorb(resources::tlc(
            root,
            &out,
            &root.join("verification/quic/tla"),
            module,
            configs,
        )?);
    }
    Ok(report)
}

/// The repository, and a fresh run directory in `quic-verify/` in Cargo's
/// target directory.
fn paths() -> Result<(PathBuf, PathBuf)> {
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
    let out = crate::verification_run(&target.join(COMMAND))?;
    Ok((root, out))
}

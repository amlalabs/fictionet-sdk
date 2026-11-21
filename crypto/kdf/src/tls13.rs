//! The TLS 1.3 key schedule (RFC 8446 section 7 and 4.4.4), over any hash.
//!
//! Each function writes one secret, key or authenticator into `out` and is
//! `CryptoSpec`'s function of the same name. Transcript-Hash (RFC 8446
//! 4.4.1) belongs to the TLS specification: the functions take the
//! transcript hash it computes. A secret has `H::OUT` octets; a function
//! whose output is a secret refuses an `out` of another length.

#![allow(
    clippy::question_mark,
    reason = "Written for Aeneas: one check per condition, no `?`."
)]

use super::{IncrementalHash, MAX_BLOCK, Refused, expand_label, hkdf_extract, hmac};

const DERIVED: [u8; 7] = *b"derived";
const TRAFFIC_UPD: [u8; 11] = *b"traffic upd";
const KEY: [u8; 3] = *b"key";
const IV: [u8; 2] = *b"iv";
const EXPORTER: [u8; 8] = *b"exporter";
const FINISHED: [u8; 8] = *b"finished";

/// The Derive-Secret labels of the schedule, one after another; each label's
/// place is `ScheduleLabel::span`.
const SCHEDULE_LABELS: [u8; 111] = *b"ext binderres binderc e traffice exp masterc hs traffics hs trafficc ap traffics ap trafficexp masterres master";

/// RFC 8446 7.1: the Derive-Secret labels of the key schedule, by the secret
/// each one derives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScheduleLabel {
    /// `binder_key` for an external PSK, "ext binder".
    ExtBinder,
    /// `binder_key` for a resumption PSK, "res binder".
    ResBinder,
    /// `client_early_traffic_secret`, "c e traffic".
    ClientEarlyTraffic,
    /// `early_exporter_master_secret`, "e exp master".
    EarlyExporter,
    /// `client_handshake_traffic_secret`, "c hs traffic".
    ClientHandshakeTraffic,
    /// `server_handshake_traffic_secret`, "s hs traffic".
    ServerHandshakeTraffic,
    /// `client_application_traffic_secret_0`, "c ap traffic".
    ClientApplicationTraffic,
    /// `server_application_traffic_secret_0`, "s ap traffic".
    ServerApplicationTraffic,
    /// `exporter_master_secret`, "exp master".
    ExporterMaster,
    /// `resumption_master_secret`, "res master".
    ResumptionMaster,
}

impl ScheduleLabel {
    /// Where the label is in `SCHEDULE_LABELS`: its start and length.
    const fn span(self) -> (usize, usize) {
        match self {
            Self::ExtBinder => (0, 10),
            Self::ResBinder => (10, 10),
            Self::ClientEarlyTraffic => (20, 11),
            Self::EarlyExporter => (31, 12),
            Self::ClientHandshakeTraffic => (43, 12),
            Self::ServerHandshakeTraffic => (55, 12),
            Self::ClientApplicationTraffic => (67, 12),
            Self::ServerApplicationTraffic => (79, 12),
            Self::ExporterMaster => (91, 10),
            Self::ResumptionMaster => (101, 10),
        }
    }
}

/// Hash(""), the digest of no octets, into `out` (`OUT` octets).
fn empty_hash<H: IncrementalHash>(out: &mut [u8]) {
    let state = H::start();
    H::finish(state, out);
}

/// RFC 8446 7.1: Derive-Secret(Secret, Label, Messages) =
/// HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length).
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long, when `label` is empty
/// or longer than 249 octets, or when `transcript_hash` is longer than 255
/// octets.
pub fn derive_secret<H: IncrementalHash>(
    secret: &[u8],
    label: &[u8],
    transcript_hash: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    if out.len() != H::OUT {
        return Err(Refused);
    }
    expand_label::<H>(secret, label, transcript_hash, out)
}

/// RFC 8446 7.1: Early Secret = HKDF-Extract(0, PSK); without a PSK,
/// HKDF-Extract(0, 0). The 0-value is `OUT` zero octets.
pub fn early_secret<H: IncrementalHash>(psk: Option<&[u8]>, out: &mut [u8]) {
    let zeros = [0u8; MAX_BLOCK];
    match psk {
        Some(psk) => hkdf_extract::<H>(Some(&zeros[..H::OUT]), psk, out),
        None => hkdf_extract::<H>(Some(&zeros[..H::OUT]), &zeros[..H::OUT], out),
    }
}

/// RFC 8446 7.1: Derive-Secret(Secret, "derived", ""), the salt of the next
/// extraction.
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long.
pub fn derived_salt<H: IncrementalHash>(secret: &[u8], out: &mut [u8]) -> Result<(), Refused> {
    let mut empty = [0u8; MAX_BLOCK];
    empty_hash::<H>(&mut empty[..H::OUT]);
    derive_secret::<H>(secret, &DERIVED, &empty[..H::OUT], out)
}

/// RFC 8446 7.1: Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret,
/// "derived", ""), (EC)DHE); without (EC)DHE, the 0-value.
///
/// # Errors
///
/// `Refused` when `derived_salt` refuses. It derives into `H::OUT` octets,
/// so it does not refuse for a hash with `OUT <= BLOCK <= MAX_BLOCK`.
pub fn handshake_secret<H: IncrementalHash>(
    early: &[u8],
    dhe: Option<&[u8]>,
    out: &mut [u8],
) -> Result<(), Refused> {
    let mut salt = [0u8; MAX_BLOCK];
    if let Err(refused) = derived_salt::<H>(early, &mut salt[..H::OUT]) {
        return Err(refused);
    }
    let zeros = [0u8; MAX_BLOCK];
    match dhe {
        Some(dhe) => hkdf_extract::<H>(Some(&salt[..H::OUT]), dhe, out),
        None => hkdf_extract::<H>(Some(&salt[..H::OUT]), &zeros[..H::OUT], out),
    }
    Ok(())
}

/// RFC 8446 7.1: Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret,
/// "derived", ""), 0).
///
/// # Errors
///
/// `Refused` when `derived_salt` refuses. It derives into `H::OUT` octets,
/// so it does not refuse for a hash with `OUT <= BLOCK <= MAX_BLOCK`.
pub fn master_secret<H: IncrementalHash>(handshake: &[u8], out: &mut [u8]) -> Result<(), Refused> {
    let mut salt = [0u8; MAX_BLOCK];
    if let Err(refused) = derived_salt::<H>(handshake, &mut salt[..H::OUT]) {
        return Err(refused);
    }
    let zeros = [0u8; MAX_BLOCK];
    hkdf_extract::<H>(Some(&salt[..H::OUT]), &zeros[..H::OUT], out);
    Ok(())
}

/// RFC 8446 7.1: a secret on the right of the schedule, Derive-Secret of
/// `secret` with `label` and the transcript hash. The binder keys take the
/// hash of the empty transcript.
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long, or when
/// `transcript_hash` is longer than 255 octets.
pub fn schedule_secret<H: IncrementalHash>(
    secret: &[u8],
    label: ScheduleLabel,
    transcript_hash: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    let (start, length) = label.span();
    derive_secret::<H>(
        secret,
        &SCHEDULE_LABELS[start..start + length],
        transcript_hash,
        out,
    )
}

/// RFC 8446 7.2: `application_traffic_secret_N+1` =
/// HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "",
/// Hash.length).
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long.
pub fn next_traffic_secret<H: IncrementalHash>(
    secret: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    if out.len() != H::OUT {
        return Err(Refused);
    }
    expand_label::<H>(secret, &TRAFFIC_UPD, &[], out)
}

/// RFC 8446 7.3: `[sender]_write_key` = HKDF-Expand-Label(Secret, "key", "",
/// `key_length`), with `key_length` = `out.len()`.
///
/// # Errors
///
/// `Refused` when `out` is longer than HKDF-Expand allows (255 * `H::OUT`
/// octets) or than a uint16 holds.
pub fn traffic_key<H: IncrementalHash>(secret: &[u8], out: &mut [u8]) -> Result<(), Refused> {
    expand_label::<H>(secret, &KEY, &[], out)
}

/// RFC 8446 7.3: `[sender]_write_iv` = HKDF-Expand-Label(Secret, "iv", "",
/// `iv_length`), with `iv_length` = `out.len()`.
///
/// # Errors
///
/// `Refused` when `out` is longer than HKDF-Expand allows (255 * `H::OUT`
/// octets) or than a uint16 holds.
pub fn traffic_iv<H: IncrementalHash>(secret: &[u8], out: &mut [u8]) -> Result<(), Refused> {
    expand_label::<H>(secret, &IV, &[], out)
}

/// RFC 8446 7.5: the exported keying material into `out`.
///
/// TLS-Exporter(label, `context_value`, `key_length`) =
/// HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
/// `Hash(context_value)`, `key_length`), with `key_length` = `out.len()`. An
/// absent context is the empty one.
///
/// # Errors
///
/// `Refused` when `label` is empty or longer than 249 octets, or when `out`
/// is longer than HKDF-Expand allows (255 * `H::OUT` octets) or than a
/// uint16 holds.
pub fn exporter<H: IncrementalHash>(
    secret: &[u8],
    label: &[u8],
    context_value: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    let mut empty = [0u8; MAX_BLOCK];
    empty_hash::<H>(&mut empty[..H::OUT]);
    let mut derived = [0u8; MAX_BLOCK];
    if let Err(refused) =
        derive_secret::<H>(secret, label, &empty[..H::OUT], &mut derived[..H::OUT])
    {
        return Err(refused);
    }
    let mut context_hash = [0u8; MAX_BLOCK];
    let mut state = H::start();
    H::update(&mut state, context_value);
    H::finish(state, &mut context_hash[..H::OUT]);
    expand_label::<H>(&derived[..H::OUT], &EXPORTER, &context_hash[..H::OUT], out)
}

/// RFC 8446 4.4.4: `finished_key` = HKDF-Expand-Label(BaseKey, "finished", "",
/// Hash.length). The PSK binder key (4.2.11.2) is used the same way.
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long.
pub fn finished_key<H: IncrementalHash>(base_key: &[u8], out: &mut [u8]) -> Result<(), Refused> {
    if out.len() != H::OUT {
        return Err(Refused);
    }
    expand_label::<H>(base_key, &FINISHED, &[], out)
}

/// RFC 8446 4.4.4: `verify_data` = `HMAC(finished_key`, Transcript-Hash(...)).
///
/// # Errors
///
/// `Refused` when `out` is not `H::OUT` octets long.
pub fn verify_data<H: IncrementalHash>(
    base_key: &[u8],
    transcript_hash: &[u8],
    out: &mut [u8],
) -> Result<(), Refused> {
    if out.len() != H::OUT {
        return Err(Refused);
    }
    let mut key = [0u8; MAX_BLOCK];
    if let Err(refused) = finished_key::<H>(base_key, &mut key[..H::OUT]) {
        return Err(refused);
    }
    hmac::<H>(&key[..H::OUT], transcript_hash, out);
    Ok(())
}

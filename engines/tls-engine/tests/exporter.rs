//! TLS exporter derivation and refusal behavior.

use fictionet_core::{Holds, Source};
use fictionet_crypto::{Sha256, Sha384, tls13};
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::exporter::{Digest, Exporters};
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Effect, Session, Transport};

#[path = "../benches/support/mod.rs"]
mod support;

use support::Crypto;

type TestEndpoint = Transport<Session<Connection<&'static [u8], ()>, (), 4>, Output<()>, 6>;

fn endpoint(finished: bool) -> TestEndpoint {
    endpoint_with(
        finished,
        Exporters {
            normal: Some(Digest::Sha384([27; 48])),
            early: Some(Digest::Sha256([11; 32])),
        },
    )
}

fn endpoint_with(finished: bool, exporters: Exporters) -> TestEndpoint {
    let mut progress = Progress::new(Side::Client);
    progress.client_finished = finished;
    Transport::new(
        Session {
            state: Connection {
                progress,
                exporters,
                state: (),
            },
            tickets: Tickets::new(),
        },
        0,
    )
    .unwrap()
}

#[test]
fn exporters_choose_the_right_secret_and_hash() {
    let mut tls = endpoint(true);
    let label = b"my-protocol";
    let context = b"context data";
    let mut expected = [0; 96];
    tls13::export::<Sha384>(&[27; 48], label, context, &mut expected).unwrap();
    assert!(tls.export_keying_material(&Crypto, false, label, Some(context), expected.len()));
    assert!(matches!(
        tls.next(),
        Some(Effect::Protocol(Output::Exported { bytes, early: false })) if bytes == expected
    ));

    tls13::export::<Sha256>(&[11; 32], label, &[], &mut expected).unwrap();
    for context in [None, Some(&[][..])] {
        assert!(tls.export_keying_material(&Crypto, true, label, context, expected.len()));
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::Exported { bytes, early: true })) if bytes == expected
        ));
    }
}

#[test]
fn exporters_respect_label_limit_finished_and_queue_capacity() {
    let mut tls = endpoint(false);
    assert!(!tls.export_keying_material(&Crypto, false, b"normal", None, 16));
    assert!(!tls.holds());
    for label in [&[][..], &[0], &[128], &[b'a'; 250]] {
        assert!(!tls.export_keying_material(&Crypto, true, label, None, 16));
    }
    assert!(!tls.export_keying_material(&Crypto, true, b"early", None, 255 * 32 + 1));
    for _ in 0..6 {
        assert!(tls.export_keying_material(&Crypto, true, &[b'a'; 249], None, 0));
    }
    assert!(!tls.export_keying_material(&Crypto, true, b"early", None, 16));
    for _ in 0..6 {
        assert!(matches!(
            tls.next(),
            Some(Effect::Protocol(Output::Exported { bytes, early: true })) if bytes.is_empty()
        ));
    }
    assert!(!tls.holds());
}

#[test]
fn an_exporter_without_its_secret_exports_nothing() {
    // RFC 8446 section 7.5: no exporter before its secret is installed.
    let mut tls = endpoint_with(true, Exporters::new());
    assert!(!tls.export_keying_material(&Crypto, false, b"normal", None, 16));
    assert!(!tls.export_keying_material(&Crypto, true, b"early", None, 16));
    assert!(!tls.holds());
}

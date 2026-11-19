//! Differential checks of the TLS exporter against RFC 8446 section 7.5.

use fictionet_core::Source;
use fictionet_engine_tls::control::{Connection, Output, Progress, Side};
use fictionet_engine_tls::exporter::Exporters;
use fictionet_engine_tls::tickets::Tickets;
use fictionet_engine_tls::transport::{Session, Transport};

#[path = "../benches/support/mod.rs"]
mod support;

#[test]
#[ignore = "Lean spec deviates from RFC: normal exporter lacks the installed master secret precondition required by RFC 8446 section 7.5, mirrored by Rust"]
fn normal_exporter_requires_an_installed_master_secret() {
    // RFC 8446 section 7.5 requires exporter_master_secret; Appendix E.1.4 allows erasure.
    let mut progress = Progress::<&[u8]>::new(Side::Client);
    progress.client_finished = true;
    progress.server_finished = true;
    let mut endpoint = Transport::<_, Output<()>, 6>::new(
        Session {
            state: Connection {
                progress,
                exporters: Exporters::new(),
                state: (),
            },
            tickets: Tickets::<(), 0>::new(),
        },
        0,
    )
    .unwrap();
    assert!(!endpoint.export_keying_material(&support::Crypto, false, b"application", None, 32));
    assert!(endpoint.next().is_none());
}

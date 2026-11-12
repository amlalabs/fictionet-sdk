//! Built-in protocol errors retain static descriptions without heap owners.

use super::*;
use crate::counting::{counted_proof, measure};
use crate::msgs::base::Payload;
use crate::msgs::handshake::{HandshakeMessagePayload, HandshakePayload};
use core::fmt::Write;

struct Text {
    len: usize,
}

impl core::fmt::Write for Text {
    fn write_str(&mut self, value: &str) -> core::fmt::Result {
        self.len += value.len();
        Ok(())
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn content_error_construction_clone_and_display_do_not_allocate() {
        let ((), cost) = measure(|| {
            let payload = MessagePayload::ApplicationData(Payload::Borrowed(&[]));
            let error = inappropriate_handshake_message(&payload, &[ContentType::Handshake], &[HandshakeType::ClientHello, HandshakeType::ServerHello]);
            let copy = error.clone();
            match &copy {
                Error::InappropriateMessage { expect_types, got_type } => {
                    assert_eq!(*expect_types, &[ContentType::Handshake]);
                    assert_eq!(*got_type, ContentType::ApplicationData);
                }
                _ => panic!("wrong protocol error"),
            }
            let mut text = Text { len: 0 };
            write!(&mut text, "{error}").unwrap();
            assert!(text.len > 0);
            drop((error, copy));
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn handshake_error_construction_clone_and_display_do_not_allocate() {
        let ((), cost) = measure(|| {
            let payload = MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::Finished(Payload::Borrowed(&[]))),
                encoded: Payload::Borrowed(&[]),
            };
            let error = inappropriate_handshake_message(&payload, &[ContentType::Handshake], &[HandshakeType::ClientHello, HandshakeType::ServerHello]);
            let copy = error.clone();
            match &copy {
                Error::InappropriateHandshakeMessage { expect_types, got_type } => {
                    assert_eq!(*expect_types, &[HandshakeType::ClientHello, HandshakeType::ServerHello]);
                    assert_eq!(*got_type, HandshakeType::Finished);
                }
                _ => panic!("wrong protocol error"),
            }
            let mut text = Text { len: 0 };
            write!(&mut text, "{error}").unwrap();
            assert!(text.len > 0);
            drop((error, copy));
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn static_general_error_construction_clone_and_display_do_not_allocate() {
        let ((), cost) = measure(|| {
            let error = Error::General("session error".into());
            let copy = error.clone();
            let mut text = Text { len: 0 };
            write!(&mut text, "{error}").unwrap();
            assert!(text.len > 0);
            drop((error, copy));
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}

counted_proof! {
    #[kani::unwind(4)]
    fn unsupported_operation_error_conversion_clone_and_display_do_not_allocate() {
        let ((), cost) = measure(|| {
            let error: Error = crate::crypto::cipher::UnsupportedOperationError.into();
            let copy = error.clone();
            let mut text = Text { len: 0 };
            write!(&mut text, "{copy}").unwrap();
            assert!(text.len > 0);
            drop((error, copy));
        });
        assert_eq!(cost.peak, 0);
        assert_eq!(cost.requested, 0);
        assert_eq!(cost.live, 0);
    }
}

use crate::enums::{ContentType, HandshakeType};
use crate::error::Error;
use crate::log::warn;
use crate::msgs::message::MessagePayload;

/// For a Message $m, and a HandshakePayload enum member $payload_type,
/// return Ok(payload) if $m is both a handshake message and one that
/// has the given $payload_type.  If not, return Err(rustls::Error) quoting
/// $handshake_type as the expected handshake type.
macro_rules! require_handshake_msg(
  ( $m:expr, $handshake_type:path, $payload_type:path ) => (
    match &$m.payload {
        MessagePayload::Handshake { parsed: $crate::msgs::handshake::HandshakeMessagePayload(
            $payload_type(hm),
        ), .. } => Ok(hm),
        payload => Err($crate::check::inappropriate_handshake_message(
            payload,
            &[$crate::ContentType::Handshake],
            &[$handshake_type]))
    }
  )
);

/// Like require_handshake_msg, but moves the payload out of $m.
macro_rules! require_handshake_msg_move(
  ( $m:expr, $handshake_type:path, $payload_type:path ) => (
    match $m.payload {
        MessagePayload::Handshake { parsed: $crate::msgs::handshake::HandshakeMessagePayload(
            $payload_type(hm),
        ), .. } => Ok(hm),
        payload =>
            Err($crate::check::inappropriate_handshake_message(
                &payload,
                &[$crate::ContentType::Handshake],
                &[$handshake_type]))
    }
  )
);

pub(crate) fn inappropriate_message(
    payload: &MessagePayload<'_>,
    content_types: &'static [ContentType],
) -> Error {
    warn!(
        "Received a {:?} message while expecting {content_types:?}",
        payload.content_type(),
    );
    Error::InappropriateMessage {
        expect_types: content_types,
        got_type: payload.content_type(),
    }
}

pub(crate) fn inappropriate_handshake_message(
    payload: &MessagePayload<'_>,
    content_types: &'static [ContentType],
    handshake_types: &'static [HandshakeType],
) -> Error {
    match payload {
        MessagePayload::Handshake { parsed, .. } => {
            let got_type = parsed.0.handshake_type();
            warn!("Received a {got_type:?} handshake message while expecting {handshake_types:?}",);
            Error::InappropriateHandshakeMessage {
                expect_types: handshake_types,
                got_type,
            }
        }
        payload => inappropriate_message(payload, content_types),
    }
}

#[cfg(kani)]
#[path = "../../verification/tls/kani/errors.rs"]
mod resource_proofs;

#[cfg(all(test, feature = "std"))]
mod costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::msgs::base::Payload;
    use crate::msgs::handshake::{HandshakeMessagePayload, HandshakePayload};
    use core::fmt::{self, Write};

    struct Text {
        bytes: [u8; 256],
        len: usize,
    }

    impl Write for Text {
        fn write_str(&mut self, value: &str) -> fmt::Result {
            let end = self.len + value.len();
            self.bytes[self.len..end].copy_from_slice(value.as_bytes());
            self.len = end;
            Ok(())
        }
    }

    #[test]
    fn protocol_errors_and_their_display_use_no_heap_storage() {
        let mut costs = Costs::new("static protocol error descriptions");
        costs.step(0, 0, Linear { num: 0, den: 1, fixed: 0 }, || {
            let content = MessagePayload::ApplicationData(Payload::Borrowed(&[]));
            let handshake = MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::Finished(Payload::Borrowed(&[]))),
                encoded: Payload::Borrowed(&[]),
            };
            let cases = [
                (crate::crypto::cipher::UnsupportedOperationError.into(), "unexpected error: operation not supported"),
                (Error::General("operation not supported".into()), "unexpected error: operation not supported"),
                (inappropriate_message(&content, &[ContentType::Alert, ContentType::Handshake]),
                 "received unexpected message: got ApplicationData when expecting Alert or Handshake"),
                (inappropriate_handshake_message(&handshake, &[ContentType::Handshake], &[HandshakeType::ClientHello, HandshakeType::ServerHello]),
                 "received unexpected handshake message: got Finished when expecting ClientHello or ServerHello"),
            ];
            for (error, expected) in cases {
                let copy = error.clone();
                let mut text = Text { bytes: [0; 256], len: 0 };
                write!(&mut text, "{copy}").unwrap();
                assert_eq!(&text.bytes[..text.len], expected.as_bytes());
                drop((error, copy));
            }
            Charged::new((), 0)
        });
        costs.print();
    }
}

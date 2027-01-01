//! Every refusal of a socket call is an error with a sentence of its own.

use std::error::Error;

use fictionet_stack::sockets::{BindError, ConnectError, Full, ListenError, NewError, OpenError};

#[test]
fn a_refusal_prints_a_sentence_and_fits_a_boxed_error() {
    let refusals: [(Box<dyn Error>, &str); 6] = [
        (Box::new(Full), "no row is free for one more socket"),
        (Box::new(NewError::TcpInUse), "the TCP layer is in use"),
        (
            Box::new(ListenError::InvalidState),
            "the socket's state does not take the call",
        ),
        (
            Box::new(ConnectError::Unaddressable),
            "an address or port is unspecified or unreachable",
        ),
        (Box::new(BindError::InUse), "the port is in use"),
        (Box::new(OpenError::InvalidOption), "a setting out of range"),
    ];
    for (refusal, sentence) in refusals {
        assert_eq!(refusal.to_string(), sentence);
    }
}

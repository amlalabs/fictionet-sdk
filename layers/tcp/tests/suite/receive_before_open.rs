//! RECEIVE before the connection is open (RFC 9293 section 3.10.3, LISTEN,
//! SYN-SENT and SYN-RECEIVED): "Queue for processing after entering
//! ESTABLISHED state." The call and each read answer as they do on an open
//! connection with no octet ready.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_tcp::{Bound, Ends, Syns};

use crate::common::{A_TO_B, Host, Opens, drain, made, settle};

/// Every way to read the connection `name` says that nothing is ready yet.
fn waits(h: &mut Host, name: TcpName, state: TcpState) {
    assert_eq!(h.row_state(name.row), Some(state));
    assert_eq!(h.readable(name), (&[][..], &[][..]));
    for count in [0, 4] {
        assert_eq!(
            h.host_call(1, TcpHostCall::ReceiveRead { name, count }),
            TcpHostAnswer::Received(0),
            "the call in {state:?}"
        );
        assert_eq!(
            h.read_recv_at(name.row, &mut [0; 4][..count]),
            Ok((0, false)),
            "the read by place in {state:?}"
        );
    }
    assert_eq!(h.read_refusal(name), None, "the refusal in {state:?}");
}

/// B listening, and A with an active OPEN to it; nothing sent yet.
fn opening() -> (Host, TcpName, Host, TcpName) {
    let (mut a, mut b) = (made(4096, 1), made(4096, 2));
    let server = b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    let client = a.connect(0, ends, 1).unwrap();
    (a, client, b, server)
}

#[test]
fn a_read_in_listen_waits() {
    let (_, _, mut b, server) = opening();
    waits(&mut b, server, TcpState::Listen);
}

#[test]
fn a_read_in_syn_sent_waits() {
    let (mut a, client, _, _) = opening();
    waits(&mut a, client, TcpState::SynSent);
}

#[test]
fn a_read_in_syn_received_waits_for_the_text() {
    let (mut a, client, mut b, server) = opening();
    for syn in drain(&mut a, 1) {
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 1);
    }
    waits(&mut b, server, TcpState::SynReceived);
    settle(&mut a, &mut b, 1);
    waits(&mut a, client, TcpState::Established);
    waits(&mut b, server, TcpState::Established);
    assert_eq!(a.write_send_at(0, b"text"), Ok(4));
    settle(&mut a, &mut b, 2);
    let mut out = [0; 4];
    assert_eq!(b.read_recv_at(0, &mut out).map(|r| r.0), Ok(4));
    assert_eq!(&out, b"text");
}

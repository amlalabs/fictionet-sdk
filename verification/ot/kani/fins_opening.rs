//! Kani proof of the FINS/TCP opening, compiled into
//! `src/stdlib/services/ot/fins.rs` under `cfg(kani)`: no frame is
//! answered on a connection whose client has no node address, and every
//! refusal ends the connection.

use super::*;
use fictionet::stdlib::protocols::fins::{Address, AreaData, Header, Mode};

/// A controller with nothing in memory.
struct Quiet {
    identity: ControllerIdentity,
    configuration: ControllerConfiguration,
}

impl Controller for Quiet {
    fn read(&mut self, _: Area, _: MemoryAddress, _: &mut [u8]) -> Result<(), EndCode> {
        Ok(())
    }
    fn write(&mut self, _: Area, _: MemoryAddress, _: &[u8]) -> Result<(), EndCode> {
        Ok(())
    }
    fn run(&mut self, _: RunMode) -> Result<(), EndCode> {
        Ok(())
    }
    fn stop(&mut self) -> Result<(), EndCode> {
        Ok(())
    }
    fn identity(&self) -> &ControllerIdentity {
        &self.identity
    }
    fn configuration(&self) -> &ControllerConfiguration {
        &self.configuration
    }
    fn status(&self) -> ControllerStatus {
        ControllerStatus::new(Mode::Run)
    }
    fn node(&self) -> u8 {
        1
    }
}

/// One of the messages a client may send: a node request for any node, a
/// clock read frame, or another command.
fn any_message() -> Message {
    match kani::any::<u8>() % 3 {
        0 => Message {
            error: ErrorCode::NORMAL,
            body: Body::NodeRequest {
                client: kani::any(),
            },
        },
        1 => {
            let header = Header::command(Address::default(), Address::default(), 0);
            let frame = Frame {
                header,
                code: fictionet::stdlib::protocols::fins::CommandCode::CLOCK_READ,
                text: Vec::new(),
            };
            Message {
                error: ErrorCode::NORMAL,
                body: Body::Frame(frame.to_bytes().unwrap()),
            }
        }
        _ => Message {
            error: ErrorCode::NORMAL,
            body: Body::Confirmation(Vec::new()),
        },
    }
}

/// Over any two messages: a frame is answered only once a node request
/// succeeded, a node is given only to the first request, and a refusal is
/// the connection's last message.
#[kani::proof]
#[kani::unwind(3)]
#[kani::solver(cadical)]
fn frames_flow_only_after_a_node_is_given() {
    let mut server = TcpServer::new(Quiet {
        identity: ControllerIdentity::new(b"CJ2M", b"1.0", AreaData::default()).unwrap(),
        configuration: ControllerConfiguration {
            bus_units: [0; 16],
            reserved: [0; 32],
            bus_masters: 0,
            racks: 1,
        },
    });
    let mut given = false;
    for _ in 0..2 {
        let before = server.opening();
        match server.answer(any_message()) {
            Outcome::Reply(Message {
                body: Body::Frame(_),
                ..
            }) => assert!(matches!(before, Opening::Open { .. })),
            Outcome::Reply(Message {
                body: Body::NodeResponse { client, .. },
                ..
            }) => {
                assert!(!given && before == Opening::Waiting);
                assert!(server.opening() == Opening::Open { client });
                given = true;
            }
            Outcome::Reply(_) => panic!("only frames and node responses are replies"),
            Outcome::Last(Message {
                body: Body::ErrorNotification,
                error,
            }) => {
                assert!(error != ErrorCode::NORMAL);
                return;
            }
            Outcome::Last(_) | Outcome::End => panic!("a refusal is an error notification"),
            Outcome::Silent => {}
        }
    }
}

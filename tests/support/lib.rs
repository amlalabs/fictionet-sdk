#![deny(unsafe_code)]

//! Helpers shared by the tests and benchmarks of the SDK and the command,
//! and by the example worlds' tests.

pub mod certs;
mod done;
mod link;
mod logged;
mod pattern;
pub mod poll;
mod response;
pub mod sandbox;
pub mod temp;
mod timeout;
mod within;

pub use done::{Done, ended_with_done};
pub use link::link;
pub use logged::logged;
pub use pattern::pattern;
pub use response::response;
pub use timeout::timeout;
pub use within::within;

pub mod harness;

pub mod bench;

pub mod web_fixture;

pub mod dns;

pub mod lookup_authority;
pub mod websocket_echo;
pub mod world;

pub use response::{EchoSocket, async_handler, handler, reply_handler};

/// Receives from a rotating set of test wires; each poll starts after the
/// previous packet so a flooded wire cannot hide the others.
pub async fn recv_any(cx: &fictionet::Cx, ends: &mut [fictionet::End], cursor: &mut usize)
    -> Result<(usize, fictionet::Packet), fictionet::RecvError>
{
    std::future::poll_fn(|task| {
        for _ in 0..ends.len() {
            let index = *cursor;
            *cursor = (index + 1) % ends.len();
            if let std::task::Poll::Ready(packet) = cx.poll_recv(&mut ends[index], task) {
                return std::task::Poll::Ready(packet.map(|packet| (index, packet)));
            }
        }
        std::task::Poll::Pending
    }).await
}

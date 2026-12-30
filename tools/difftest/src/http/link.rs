//! The client's side of a connection to a server, and how a run is sent on
//! it.

use super::answers;
use super::judge::Heard;
use super::run::Run;

/// A connection to a server.
pub trait Link {
    /// Sends octets.
    fn send(&mut self, octets: &[u8]);
    /// Ends the client's side of the stream.
    fn finish(&mut self);
    /// Waits until the server's output satisfies `enough`, the server closes,
    /// or it is clear that nothing more comes.
    fn wait(&mut self, enough: &dyn Fn(&[u8]) -> bool);
    /// Everything the server has sent.
    fn output(&self) -> &[u8];
    /// Whether the server has closed.
    fn closed(&self) -> bool;
}

/// Sends `run` and gives what the server said.
pub fn send(link: &mut dyn Link, run: &Run) -> Heard {
    let heads = run.heads();
    for (piece, wait) in run.pieces() {
        if link.closed() {
            break;
        }
        link.send(&piece);
        if let Some(request) = wait {
            link.wait(&|output| {
                let (answered, interim) = answers::count(output, &heads);
                answered > request || (answered == request && interim)
            });
        }
    }
    let closed_first = run.stays.then(|| {
        link.wait(&|_| false);
        link.closed()
    });
    link.finish();
    link.wait(&|_| false);
    Heard {
        octets: link.output().to_vec(),
        closed_first,
        panicked: false,
    }
}

//! Move bytes between a local program and a client TCP socket in Net.
use fictionet_net::{OwnedNet, TcpStream, socket::tcp::State};
use std::io::{self, ErrorKind, Read, Write};

/// Return false when the client socket has been released.
pub fn relay(
    host: &mut std::net::TcpStream,
    net: &mut OwnedNet,
    peer: &TcpStream,
) -> io::Result<bool> {
    let mut tcp = net.tcp_mut(peer);
    let status = tcp.status().unwrap();
    if status.can_send {
        match host.read(tcp.reserve().unwrap()) {
            Ok(0) => tcp.shutdown().unwrap(),
            Ok(n) => tcp.commit(n).unwrap(),
            Err(e) if e.kind() == ErrorKind::WouldBlock => {}
            Err(e) if e.kind() == ErrorKind::ConnectionReset => {
                net.abort(peer.clone()).unwrap();
                return Ok(false);
            }
            Err(e) => return Err(e),
        }
    }
    if status.can_recv {
        match host.write(tcp.peek(usize::MAX).unwrap()) {
            Ok(n) => tcp.consume(n).unwrap(),
            Err(e) if e.kind() == ErrorKind::WouldBlock => {}
            Err(e) if matches!(e.kind(), ErrorKind::ConnectionReset | ErrorKind::BrokenPipe) => {
                net.abort(peer.clone()).unwrap();
                return Ok(false);
            }
            Err(e) => return Err(e),
        }
    } else if !status.may_recv && status.state != State::SynSent {
        net.close(peer.clone()).unwrap();
        return Ok(false);
    }
    Ok(true)
}

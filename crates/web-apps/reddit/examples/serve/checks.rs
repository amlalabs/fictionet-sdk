//! Only for the client suites in a loopback-only network namespace.
use super::{ADDRESS, BACKLOG, BUFFERS};
use fictionet_net::{
    OwnedNet, TcpStream,
    socket::{LocalPort, tcp::TcpOptions},
};
use std::{
    io,
    net::{Ipv4Addr, TcpListener},
};

#[path = "../../../../web/tests/support/relay.rs"]
mod relay;

pub struct Clients {
    listener: TcpListener,
    pairs: Vec<(std::net::TcpStream, TcpStream)>,
}

impl Clients {
    pub fn new(port: u16) -> io::Result<Self> {
        // The test aliases must never be reachable on the host network.
        let devices = std::fs::read_to_string("/proc/net/dev")?;
        let interfaces = devices.lines().filter_map(|line| line.split_once(':'));
        if !interfaces.map(|(name, _)| name.trim()).eq(["lo"]) {
            return Err(io::Error::other("run the checks under unshare -Urn"));
        }
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port))?;
        listener.set_nonblocking(true)?;
        Ok(Self {
            listener,
            pairs: Vec::new(),
        })
    }

    pub fn drive(&mut self, net: &mut OwnedNet) -> io::Result<()> {
        if self.pairs.len() < BACKLOG {
            match self.listener.accept() {
                Ok((host, _)) => {
                    host.set_nonblocking(true)?;
                    let port = self.listener.local_addr()?.port();
                    let peer = net
                        .connect((ADDRESS, port), LocalPort::Any, BUFFERS, TcpOptions::new())
                        .map_err(io::Error::other)?;
                    self.pairs.push((host, peer));
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {}
                Err(e) => return Err(e),
            }
        }
        for i in (0..self.pairs.len()).rev() {
            let (host, peer) = &mut self.pairs[i];
            if !relay::relay(host, net, peer)? {
                drop(self.pairs.swap_remove(i));
            }
        }
        Ok(())
    }
}

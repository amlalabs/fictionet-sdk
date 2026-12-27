//! A gateway for a private network: the program writes the router's one public
//! address into what goes out, and each machine's own into the answers.

use std::error::Error;
use std::io;

use fictionet_core::Address;
use fictionet_net::Route;
use fictionet_net::phy::Device;
use fictionet_net::socket::Endpoint;
use fictionet_net::time::Instant;
use fictionet_net::wire::{HardwareAddress, IpCidr, IpProtocol, Ipv4Address};
use fictionet_router::{Hop, LinkSecrets, Packet, Port, Refusal, Router, Rule, Slot};

const WAN: usize = 1;

/// A machine inside, as the internet sees it: the router's address and the
/// port `FIRST` plus this entry's place.
#[derive(Clone, Copy)]
struct Entry {
    protocol: IpProtocol,
    inside: Endpoint,
    last: Instant,
}

/// A rule that gives the machines inside the address `outside`, for what goes
/// out of the port `wan`.
pub struct Translate<const N: usize> {
    wan: usize,
    outside: Address,
    entries: [Option<Entry>; N],
}

const FIRST: u16 = 32_768;

impl<const N: usize> Translate<N> {
    /// A rule with no conversation yet.
    #[must_use]
    pub const fn new(wan: usize, outside: Address) -> Self {
        Self {
            wan,
            outside,
            entries: [None; N],
        }
    }

    /// The place of `port`, if it is one of the table's.
    fn at(port: u16) -> Option<usize> {
        let at = usize::from(port.checked_sub(FIRST)?);
        (at < N).then_some(at)
    }

    /// The place of a machine inside: its own, a free one, or the one that
    /// was not used for the longest time.
    fn place(&self, protocol: IpProtocol, inside: Endpoint) -> Option<usize> {
        let is_its_own = |e: &Entry| e.protocol == protocol && e.inside == inside;
        let own = self
            .entries
            .iter()
            .position(|e| e.as_ref().is_some_and(is_its_own));
        own.or_else(|| (0..N).min_by_key(|&at| self.entries[at].map(|e| e.last)))
    }
}

impl<const N: usize> Rule for Translate<N> {
    fn received(&mut self, packet: &mut Packet<'_>) -> Result<(), Refusal> {
        if packet.destination() != self.outside {
            return Ok(());
        }
        if let Some(mut flow) = packet.flow()?
            && let Some(at) = Self::at(flow.destination.port)
            && let Some(entry) = self.entries[at]
            && entry.protocol == flow.protocol
        {
            flow.destination = entry.inside;
            return packet.set_flow(flow);
        }
        Ok(())
    }

    fn routed(&mut self, packet: &mut Packet<'_>, hop: &mut Hop) -> Result<(), Refusal> {
        if !matches!(*hop, Hop::Port { port, .. } if port == self.wan) {
            return Ok(());
        }
        let Some(mut flow) = packet.flow()? else {
            // The router's own may go without ports. Another's could not be
            // answered.
            return if packet.source() == self.outside {
                Ok(())
            } else {
                Err(Refusal::Drop)
            };
        };
        // The router's own packets keep their port, unless a machine inside
        // could have it. An ICMP error of its own is no conversation.
        let is_error = packet.protocol()? != flow.protocol;
        if flow.source.address == self.outside && (is_error || Self::at(flow.source.port).is_none())
        {
            return Ok(());
        }
        let at = self
            .place(flow.protocol, flow.source)
            .ok_or(Refusal::Drop)?;
        self.entries[at] = Some(Entry {
            protocol: flow.protocol,
            inside: flow.source,
            last: packet.time(),
        });
        flow.source = Endpoint::new(self.outside, FIRST + at as u16);
        packet.set_flow(flow)
    }
}

/// `wait` sleeps until a device has a frame or the time given has come.
pub fn translation<D: Device>(
    (lan, lan_mac, lan_secrets): (D, HardwareAddress, LinkSecrets),
    (wan, wan_mac, wan_secrets): (D, HardwareAddress, LinkSecrets),
    mut wait: impl FnMut(Option<Instant>) -> io::Result<Instant>,
) -> Result<(), Box<dyn Error>> {
    let inside = IpCidr::new(Address::V4([10, 0, 0, 1]), 24)?;
    let outside = IpCidr::new(Address::V4([192, 0, 2, 2]), 24)?;
    let provider = Ipv4Address::new(192, 0, 2, 1);
    let translate = Translate::<256>::new(WAN, outside.address());

    let mut router = Router::new(
        [
            Port::new(lan, lan_mac, lan_secrets, &[inside])?,
            Port::new(wan, wan_mac, wan_secrets, &[outside])?,
        ],
        [(WAN, Route::new_ipv4_gateway(provider))],
        translate,
        vec![Slot::<1500>::EMPTY; 64],
    )?;

    let mut now = Instant::ZERO;
    loop {
        router.poll(now);
        now = wait(router.poll_at(now))?;
    }
}

//! What the scenario suites share: a client driven only through its public
//! calls, entropy at a chosen point of every range, and server replies
//! encoded through `fictionet_proto_dhcp::dhcp::Writer`.

use fictionet_engine_dhcp::{
    Answer, Application, Builder, Client, Command, Configuration, Entropy, Hardware, Limits,
    MAX_SEND, Notice, Output, Owned, Phase, ProbeResult, Received, Send, SendType,
};
use fictionet_proto_dhcp::dhcp;
use std::net::Ipv4Addr;
use std::rc::Rc;

pub mod captures;

pub type Buf = Rc<[u8]>;
pub type C = Client<Buf, Owned>;

pub const fn ip(a: u8, b: u8, c: u8, d: u8) -> Ipv4Addr {
    Ipv4Addr::new(a, b, c, d)
}

/// Where in each range the entropy source draws.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Draw {
    Low,
    Middle,
    High,
}

impl Entropy for Draw {
    fn word(&self, index: u64) -> u32 {
        // Distinct identifiers per draw, so a reused one is a choice.
        (index as u32).wrapping_mul(0x9e37_79b9) ^ 0x5bd1_e995
    }

    fn bounded(&self, _index: u64, upper: u64) -> u64 {
        match self {
            Draw::Low => 0,
            Draw::Middle => upper / 2,
            Draw::High => upper,
        }
    }
}

pub const ALL_DRAWS: [Draw; 3] = [Draw::Low, Draw::Middle, Draw::High];

/// A client and the entropy it draws from.
pub struct Run {
    pub c: C,
    pub draw: Draw,
}

pub const fn config(hw: [u8; 6]) -> Builder<'static> {
    let limits = Limits {
        offers: 4,
        outputs: 16,
    };
    Client::builder(Hardware::Ethernet(hw), limits)
        .request_list(&[1, 3, 6])
        .message_bytes(1432)
}

impl Run {
    pub fn new(config: Builder<'static>, draw: Draw) -> Self {
        Run {
            c: config
                .build(fictionet_core::Time::ZERO)
                .expect("good settings"),
            draw,
        }
    }

    pub fn now(&self) -> u64 {
        self.c.now().as_millis()
    }

    pub fn command(&mut self, command: Command<Buf>) {
        assert_eq!(
            self.c.take_above(&self.draw, Application::Command(command)),
            Answer::Consumed
        );
    }

    /// The octets of `send`.
    pub fn encode(&self, send: &Send) -> Vec<u8> {
        let mut bytes = vec![0; MAX_SEND];
        let len = self.c.encode(send, &mut bytes).expect("a message fits");
        bytes.truncate(len);
        bytes
    }

    pub fn drain(&mut self) -> Vec<Output<Buf>> {
        let mut outputs = Vec::new();
        while let Some(output) = self.c.give(&self.draw) {
            outputs.push(output);
        }
        outputs
    }

    /// Advance the clock to `moment` (milliseconds on the client's clock).
    pub fn to(&mut self, moment: u64) {
        assert!(moment >= self.now());
        assert!(
            self.c
                .step(fictionet_core::Time::from_millis(moment), &self.draw)
        );
    }

    /// Advance to `moment` and take what is queued.
    pub fn at(&mut self, moment: u64) -> Vec<Output<Buf>> {
        self.to(moment);
        self.drain()
    }

    pub fn receive(&mut self, bytes: Vec<u8>) {
        let message = Received::new(Rc::from(bytes)).expect("a deliverable server message");
        assert!(self.c.take_below(self.c.now(), &self.draw, message).is_ok());
    }

    pub fn probe(&mut self, address: Ipv4Addr, result: ProbeResult) {
        assert_eq!(
            self.c
                .take_above(&self.draw, Application::Probe(address, result)),
            Answer::Consumed
        );
    }

    /// Boot with nothing remembered and wait out the initial delay; the
    /// DHCPDISCOVER it sends.
    pub fn discover(&mut self) -> Send {
        self.command(Command::Boot(None));
        let begun = self.now();
        let wake = self
            .c
            .wake()
            .map(|t| t.as_millis())
            .expect("the initial delay");
        // RFC 2131 section 4.4.1: SHOULD wait between one and ten seconds.
        assert!((begun + 1000..=begun + 10_000).contains(&wake), "{wake}");
        assert!(sends(&self.at(wake - 1)).is_empty());
        let discover = only(&self.at(wake), SendType::Discover);
        assert_eq!(self.c.phase(), Phase::Selecting);
        selecting_shape(&discover);
        discover
    }

    /// The address check RFC 2131 sections 3.1 and 4.4.1 ask for, cleared;
    /// the configuration the client then uses.
    pub fn clear(&mut self, address: Ipv4Addr) -> Configuration<Buf> {
        let checks: Vec<_> = self
            .drain()
            .into_iter()
            .filter_map(|o| match o {
                Output::CheckAddress(a) => Some(a),
                _ => None,
            })
            .collect();
        assert_eq!(checks, vec![address]);
        self.probe(address, ProbeResult::Clear);
        assert_eq!(self.c.phase(), Phase::Bound);
        assert_eq!(self.c.address(), Some(address));
        initialized(&self.drain()).expect("an initialized notice")
    }
}

pub fn sends(outputs: &[Output<Buf>]) -> Vec<Send> {
    outputs
        .iter()
        .filter_map(|o| match o {
            Output::Send(s) => Some(*s),
            _ => None,
        })
        .collect()
}

/// The one send of `outputs`, of type `kind`.
pub fn only(outputs: &[Output<Buf>], kind: SendType) -> Send {
    let sends = sends(outputs);
    assert_eq!(sends.len(), 1, "{outputs:?}");
    assert_eq!(sends[0].kind, kind);
    sends[0]
}

pub fn initialized(outputs: &[Output<Buf>]) -> Option<Configuration<Buf>> {
    outputs.iter().find_map(|o| match o {
        Output::Notice(Notice::Initialized(cfg)) => Some(cfg.clone()),
        _ => None,
    })
}

/// Whether a DHCPDISCOVER is among `outputs`.
pub fn discovered(outputs: &[Output<Buf>]) -> bool {
    sends(outputs).iter().any(|s| s.kind == SendType::Discover)
}

pub fn stopped(outputs: &[Output<Buf>], address: Ipv4Addr) -> bool {
    outputs
        .iter()
        .any(|o| matches!(o, Output::Notice(Notice::StopAddress(a)) if *a == address))
}

/// RFC 2131 Table 5 and section 4.1 for a client with no address: a
/// DHCPDISCOVER or SELECTING/INIT-REBOOT DHCPREQUEST from 0.0.0.0 to the
/// limited broadcast address, with 'ciaddr' 0.
pub fn selecting_shape(send: &Send) {
    assert_eq!(send.ciaddr, Ipv4Addr::UNSPECIFIED);
    assert_eq!(send.source, Ipv4Addr::UNSPECIFIED);
    assert_eq!(send.destination, Ipv4Addr::BROADCAST);
    assert!(send.link_broadcast);
}

/// RFC 2131 section 4.3.2 and Table 5: a SELECTING DHCPREQUEST.
pub fn select_shape(send: &Send, server: Ipv4Addr, address: Ipv4Addr) {
    assert_eq!(send.kind, SendType::Request);
    selecting_shape(send);
    assert_eq!(send.server_id, Some(server));
    assert_eq!(send.requested_ip, Some(address));
}

/// RFC 2131 sections 4.3.2 and 4.4.5, Table 5: a RENEWING DHCPREQUEST is
/// unicast from the address to the server, with 'ciaddr' set and neither
/// server identifier nor requested address.
pub fn renew_shape(send: &Send, address: Ipv4Addr, server: Ipv4Addr) {
    assert_eq!(send.kind, SendType::Request);
    assert_eq!(send.ciaddr, address);
    assert_eq!(send.source, address);
    assert_eq!(send.destination, server);
    assert!(!send.link_broadcast);
    assert_eq!(send.server_id, None);
    assert_eq!(send.requested_ip, None);
}

/// The same for REBINDING, broadcast.
pub fn rebind_shape(send: &Send, address: Ipv4Addr) {
    assert_eq!(send.kind, SendType::Request);
    assert_eq!(send.ciaddr, address);
    assert_eq!(send.source, address);
    assert_eq!(send.destination, Ipv4Addr::BROADCAST);
    assert!(send.link_broadcast);
    assert_eq!(send.server_id, None);
    assert_eq!(send.requested_ip, None);
}

/// A server message (RFC 2131 Figure 1, Table 3): BOOTREPLY with the given
/// type, identifier, 'ciaddr', 'yiaddr' and 'chaddr', then the options in
/// order and an end option, padded to the 300-octet BOOTP minimum.
pub struct Reply {
    pub kind: u8,
    pub xid: u32,
    pub ciaddr: Ipv4Addr,
    pub yiaddr: Ipv4Addr,
    pub hw: [u8; 6],
    pub options: Vec<(u8, Vec<u8>)>,
}

impl Reply {
    pub fn new(kind: u8, xid: u32, yiaddr: Ipv4Addr, hw: [u8; 6]) -> Self {
        Reply {
            kind,
            xid,
            ciaddr: Ipv4Addr::UNSPECIFIED,
            yiaddr,
            hw,
            options: Vec::new(),
        }
    }

    pub fn option(mut self, code: u8, value: &[u8]) -> Self {
        self.options.push((code, value.to_vec()));
        self
    }

    pub fn server(self, server: Ipv4Addr) -> Self {
        self.option(54, &server.octets())
    }

    pub fn seconds(self, code: u8, seconds: u32) -> Self {
        self.option(code, &seconds.to_be_bytes())
    }

    pub fn ciaddr(mut self, ciaddr: Ipv4Addr) -> Self {
        self.ciaddr = ciaddr;
        self
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut chaddr = [0u8; 16];
        chaddr[..6].copy_from_slice(&self.hw);
        let fixed = dhcp::Fixed {
            header: dhcp::Header {
                op: 2,
                htype: 1,
                hlen: 6,
                hops: 0,
                xid: self.xid,
                secs: 0,
                flags: 0,
                ciaddr: self.ciaddr.to_bits(),
                yiaddr: self.yiaddr.to_bits(),
                siaddr: 0,
                giaddr: 0,
            },
            chaddr,
            overload: dhcp::Overload::None,
        };
        let mut bytes = vec![0; 1500];
        let mut w = dhcp::Writer::start(&fixed, &[], &[], &mut bytes).expect("reply start");
        w.option(53, &[self.kind], &mut bytes).expect("msg type");
        for (code, value) in &self.options {
            w.option(*code, value, &mut bytes).expect("reply option");
        }
        let len = w.finish(300, &mut bytes).expect("reply finish");
        bytes.truncate(len);
        bytes
    }
}

pub const OFFER: u8 = 2;
pub const ACK: u8 = 5;
pub const NAK: u8 = 6;

/// The value of option `code` in a configuration's source message,
/// joined over every instance (RFC 3396 section 7).
pub fn option_value(cfg: &Configuration<Buf>, code: u8) -> Option<Vec<u8>> {
    let source = cfg.source.as_ref()?;
    let mut out = vec![0; dhcp::MAX_MESSAGE];
    match dhcp::option(source.payload(), source.reading().overload, code, &mut out) {
        dhcp::Value::Held(n) => Some(out[..n].to_vec()),
        _ => None,
    }
}

impl Run {
    /// Run from timer to timer, with no input, up to and including `end`:
    /// each moment something is due and what it queued. Nothing may be
    /// queued in between.
    pub fn timeline(&mut self, end: u64) -> Vec<(u64, Vec<Output<Buf>>)> {
        self.until(end, |_| false)
    }

    /// The same, stopping after the first moment whose outputs `stop`.
    pub fn until(
        &mut self,
        end: u64,
        stop: impl Fn(&[Output<Buf>]) -> bool,
    ) -> Vec<(u64, Vec<Output<Buf>>)> {
        let mut events = Vec::new();
        while let Some(wake) = self.c.wake().map(|t| t.as_millis()) {
            if wake > end {
                break;
            }
            if wake > self.now() {
                assert!(self.at(wake - 1).is_empty(), "output before {wake}");
            }
            let outputs = self.at(wake);
            let done = stop(&outputs);
            events.push((wake, outputs));
            if done {
                break;
            }
        }
        events
    }
}

pub fn addresses(value: &[u8]) -> Vec<Ipv4Addr> {
    value
        .as_chunks::<4>()
        .0
        .iter()
        .map(|w| Ipv4Addr::from_octets(*w))
        .collect()
}

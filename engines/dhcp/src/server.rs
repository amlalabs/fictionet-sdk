//! The DHCP server (RFC 2131 sections 3, 4.2 and 4.3, RFC 2132, RFC 6842
//! section 3), written from `ServerTransition` in
//! `engines/dhcp/verification/DhcpEngineSpec.lean`. No I/O: the caller
//! restores the committed database, hands in elapsed time and storage
//! completions, and drains outputs one at a time.
//!
//! This first part holds the state, the restart, and the inputs that do
//! not read a message: elapsed time (`ServerTransition.tick`), storage
//! completion (`stored`) and the drain (`drainEmpty`, `drain`,
//! `drainStore`). Received messages and probe results come next.
//!
//! The output queue holds at most `OUT` items. A durable write is
//! reported as [`ServerOutput::Persist`]; the reply it guards waits in
//! `after_stored` until the caller reports the write complete (RFC 2131
//! section 3.1: the ACK follows the commit).

use alloc::boxed::Box;
use alloc::vec::Vec;

use fictionet_core::Queue;

use crate::{Codes, Duration, HostContext, LIMIT, Parameter, Received, reached};

mod receive;
mod reply;

/// RFC 2131 section 4.2 and RFC 2132 section 9.14: a client's identity,
/// opaque octets (`ClientKey`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientKey {
    /// Option 61.
    ClientId(Vec<u8>),
    /// 'htype' and 'chaddr' when there is no option 61.
    Hw(u8, Vec<u8>),
}

/// Whether a binding is a live lease (`Binding.active`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Activity {
    Active,
    /// Expired or released: kept for address and parameter preference
    /// (RFC 2131 sections 3.1, 4.3.1 and 4.3.4).
    Inactive,
}

/// RFC 2131 sections 3.1, 3.3 and 4.3.1: a committed binding
/// (`Binding`). Times are absolute milliseconds on the persistent clock.
#[derive(Debug)]
pub struct Binding {
    pub key: ClientKey,
    pub address: u32,
    pub pool: usize,
    pub committed_at: u64,
    pub expires: Option<u64>,
    pub renewal_time: Option<Duration>,
    pub rebinding_time: Option<Duration>,
    pub activity: Activity,
    pub parameters: Vec<Parameter>,
}

/// The message type of a server reply (RFC 2131 Table 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplyType {
    Offer,
    Ack,
    Nak,
}

/// A reply the server sends (the engine `Message` of a DHCPOFFER, DHCPACK
/// or DHCPNAK, RFC 2131 Table 3). Fields a reply never carries (a
/// requested address, a request list, a maximum size, a vendor class)
/// are left out.
#[derive(Debug)]
pub struct Reply {
    pub kind: ReplyType,
    pub htype: u8,
    pub hw_addr: Vec<u8>,
    pub xid: u32,
    pub broadcast: bool,
    pub ciaddr: u32,
    pub yiaddr: u32,
    pub siaddr: u32,
    pub giaddr: u32,
    pub server_id: u32,
    pub lease_time: Option<Duration>,
    pub renewal_time: Option<Duration>,
    pub rebinding_time: Option<Duration>,
    pub client_id: Option<Vec<u8>>,
    pub parameters: Vec<Parameter>,
    pub server_name: Vec<u8>,
    pub boot_file: Vec<u8>,
    pub diagnostic: Option<Vec<u8>>,
}

/// RFC 2131 section 4.1: where a reply goes (`Dest`).
#[derive(Debug)]
pub struct Dest {
    pub src_ip: u32,
    pub dst_ip: u32,
    pub dst_port: u16,
    pub link_broadcast: bool,
    /// The client's hardware address, for delivery to a host without an
    /// address (RFC 2131 section 4.1).
    pub link_dst: Option<Vec<u8>>,
}

/// A reply and its destination (`Send`).
#[derive(Debug)]
pub struct ServerSend {
    pub reply: Reply,
    pub dest: Dest,
}

/// Whether a held offer keeps its address from other clients
/// (`Offer.reserves`, RFC 2131 section 4.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hold {
    Reserves,
    Shares,
}

/// RFC 2131 section 4.3.1: a provisional offer (`Offer`).
#[derive(Debug)]
pub struct HeldOffer {
    pub key: ClientKey,
    pub address: u32,
    pub pool: usize,
    pub held_until: u64,
    pub message: Reply,
    pub hold: Hold,
}

/// Whether the lower layer can send to a hardware address without ARP
/// (`Received.directUnicastPossible`, RFC 2131 section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unicast {
    Possible,
    Impossible,
}

/// RFC 2131 section 3.1: a DISCOVER waiting for its address check
/// (`PendingOffer`). `key` is the request's client key, read once when
/// the DISCOVER arrives.
#[derive(Debug)]
pub struct PendingOffer<B> {
    pub request: Received<B>,
    pub key: ClientKey,
    pub interface_address: u32,
    pub unicast: Unicast,
    pub pool: usize,
    pub address: u32,
}

/// RFC 2131 sections 3.1, 4.3.1, 4.3.3 and 4.3.4 (`ServerOutput`).
#[derive(Debug)]
pub enum ServerOutput {
    /// Boxed: a reply is large, and the queue holds every kind of output.
    Send(Box<ServerSend>),
    /// Write these bindings and unavailable addresses durably, then report
    /// [`Server::stored`].
    Persist(Vec<Binding>, Vec<u32>),
    CheckAddress(u32),
    Conflict(u32),
    NoAddress(ClientKey),
    Released(ClientKey, u32),
}

/// RFC 2131 section 3.1: where the durable write is (`StoragePhase`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Storage {
    /// No write outstanding.
    Ready,
    /// The write is queued and not yet drained.
    Queued,
    /// The write was drained; the reply waits for its completion.
    Waiting,
}

/// RFC 2131 section 4.3.1: an address pool (`Pool`).
#[derive(Debug)]
pub struct Pool {
    pub network: u32,
    pub mask: u32,
    pub addresses: Vec<u32>,
    pub default_lease: Duration,
    pub maximum_lease: Duration,
    pub renewal_time: Option<Duration>,
    pub rebinding_time: Option<Duration>,
}

/// Whether the server honors a requested lease time
/// (`ServerConfig.honorRequestedLease`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseRequests {
    Honored,
    Ignored,
}

/// RFC 2131 sections 4.1 to 4.3.1: the server's configuration
/// (`ServerConfig`). The output capacity is the queue's `OUT`.
#[derive(Debug)]
pub struct ServerConfig {
    pub addresses: Vec<u32>,
    pub pools: Vec<Pool>,
    pub interface_pools: Vec<(u32, usize)>,
    pub relay_pools: Vec<(u32, usize)>,
    pub reachable_identifiers: Vec<(usize, Vec<u32>)>,
    pub registered_clients: Option<Vec<ClientKey>>,
    pub address_overrides: Vec<(ClientKey, u32)>,
    pub probes_disabled: Vec<usize>,
    pub renewal_authority: Vec<usize>,
    pub offer_milliseconds: u64,
    pub hold: Hold,
    pub lease_requests: LeaseRequests,
    pub client_lease_durations: Vec<(ClientKey, Duration)>,
    pub explicit_defaults: Vec<Parameter>,
    /// The Host Requirements parameters the server recognizes, one bit
    /// per code (`recognizesHostParameter`).
    pub recognized: Codes,
    pub host: HostContext,
    pub client_parameters: Vec<(ClientKey, Vec<Parameter>)>,
    pub class_parameters: Vec<(Vec<u8>, Vec<Parameter>)>,
    pub subnet_parameters: Vec<(usize, Vec<Parameter>)>,
    pub boot_server: u32,
    pub server_name: Vec<u8>,
    pub boot_file: Vec<u8>,
    pub offer_capacity: usize,
}

/// What a server call did (`ServerObservation`, with the refusal of the
/// Interface).
#[derive(Debug)]
pub enum ServerObservation<B> {
    Consumed,
    /// The engine cannot take the input now: a received message comes
    /// back to the caller, a probe result waits. Try again after a drain
    /// or a storage completion.
    Blocked(Option<Received<B>>),
    /// No allowed transition, or past [`LIMIT`]. Nothing changed.
    Refused,
    /// The oldest output, if any.
    Output(Option<ServerOutput>),
}

/// The server. Hot fields first.
pub struct Server<B, const OUT: usize> {
    now: u64,
    entropy_index: u64,
    storage: Storage,
    after_stored: Option<ServerOutput>,
    outputs: Queue<ServerOutput, OUT>,
    bindings: Vec<Binding>,
    unavailable: Vec<u32>,
    offers: Vec<HeldOffer>,
    checks: Vec<PendingOffer<B>>,
    config: ServerConfig,
}

/// `serverTick`'s binding rule: a binding whose expiry has come is no
/// longer live.
fn expire_bindings(bindings: &mut [Binding], now: u64) {
    let mut i = 0;
    while i < bindings.len() {
        if reached(now, bindings[i].expires) {
            bindings[i].activity = Activity::Inactive;
        }
        i += 1;
    }
}

/// 2^32 seconds in milliseconds: a binding's seconds left must stay below
/// it to fit the 32-bit lease time field (RFC 2132 section 9.2).
const REMAINING: u64 = 4_294_967_296_000;

/// Whether `expires` is `REMAINING` milliseconds or more after `now`.
fn too_late(expires: Option<u64>, now: u64) -> bool {
    match expires {
        Some(t) => (t > now) && (t - now >= REMAINING),
        None => false,
    }
}

/// Whether some binding of `bindings` expires `REMAINING` milliseconds or
/// more after `now`, so its seconds left would not fit 32 bits. A server
/// never commits such a binding: every expiry is a commit time plus a
/// 32-bit lease time, and the clock only grows.
fn expires_too_late(bindings: &[Binding], now: u64) -> bool {
    let mut i = 0;
    while i < bindings.len() {
        if too_late(bindings[i].expires, now) {
            return true;
        }
        i += 1;
    }
    false
}

/// `serverTick`'s offer rule: keep the offers still held at `now`.
fn held_offers(offers: Vec<HeldOffer>, now: u64) -> Vec<HeldOffer> {
    let mut kept = Vec::new();
    for offer in offers {
        if now < offer.held_until {
            kept.push(offer);
        }
    }
    kept
}

impl<B, const OUT: usize> Server<B, OUT> {
    /// RFC 2131 sections 3.3 and 4: restart from the persistent clock and
    /// the committed database (`serverInitial`): expired bindings are no
    /// longer live. `None` when the clock is past [`LIMIT`], the queue
    /// has no room for one durable write and its reply, or a binding
    /// expires 2^32 seconds or more after `now` (no server commits one).
    pub fn new(
        config: ServerConfig,
        now: u64,
        committed: Vec<Binding>,
        unavailable: Vec<u32>,
    ) -> Option<Self> {
        if (now > LIMIT) | (OUT < 2) {
            return None;
        }
        if expires_too_late(&committed, now) {
            return None;
        }
        let mut bindings = committed;
        expire_bindings(&mut bindings, now);
        Some(Server {
            now,
            entropy_index: 0,
            storage: Storage::Ready,
            after_stored: None,
            outputs: Queue::new(),
            bindings,
            unavailable,
            offers: Vec::new(),
            checks: Vec::new(),
            config,
        })
    }

    /// The clock reading, in milliseconds.
    pub fn now(&self) -> u64 {
        self.now
    }

    /// The count of entropy words drawn so far.
    pub fn entropy_index(&self) -> u64 {
        self.entropy_index
    }

    /// The count of queued outputs.
    pub fn queued(&self) -> usize {
        self.outputs.len()
    }

    /// The bindings, live and kept (RFC 2131 sections 3.1 and 4.3.1).
    pub fn bindings(&self) -> &[Binding] {
        &self.bindings
    }

    /// The addresses marked in use elsewhere (RFC 2131 section 4.3.3).
    pub fn unavailable(&self) -> &[u32] {
        &self.unavailable
    }

    /// The count of DISCOVERs waiting for an address check.
    pub fn pending_checks(&self) -> usize {
        self.checks.len()
    }

    /// The configuration.
    pub fn config(&self) -> &ServerConfig {
        &self.config
    }

    /// `ServerRoom`: room for the largest effect of one input, a durable
    /// write and the reply behind it, counting the reply already waiting
    /// (`len + held + 2 <= OUT`, tested without an addition that could
    /// overflow).
    pub fn room(&self) -> bool {
        let held = match self.after_stored {
            Some(_) => 1,
            None => 0,
        };
        OUT >= 2 && self.outputs.len() <= OUT - 2 && held <= OUT - 2 - self.outputs.len()
    }

    /// `ServerTransition.tick`: `milliseconds` have passed (`serverTick`).
    /// Refused, with nothing changed, when the clock would pass [`LIMIT`].
    pub fn tick(&mut self, milliseconds: u64) -> ServerObservation<B> {
        // Two checks: the second subtraction needs the first.
        if self.now > LIMIT {
            return ServerObservation::Refused;
        }
        if milliseconds > LIMIT - self.now {
            return ServerObservation::Refused;
        }
        let now = self.now + milliseconds;
        self.now = now;
        expire_bindings(&mut self.bindings, now);
        let offers = core::mem::replace(&mut self.offers, Vec::new());
        self.offers = held_offers(offers, now);
        ServerObservation::Consumed
    }

    /// `ServerTransition.stored`: the durable write is complete, so the
    /// reply behind it joins the queue. Refused when no drained write is
    /// waiting.
    pub fn stored(&mut self) -> ServerObservation<B> {
        match self.storage {
            Storage::Waiting => {}
            _ => return ServerObservation::Refused,
        }
        self.storage = Storage::Ready;
        match self.after_stored.take() {
            // The room test before the write reserved this slot.
            Some(output) => {
                let _ = self.outputs.push(output);
            }
            None => {}
        }
        ServerObservation::Consumed
    }

    /// `ServerTransition.drainEmpty`, `drain` and `drainStore`: the oldest
    /// output; a durable write drained leaves the reply behind it waiting.
    pub fn drain(&mut self) -> ServerObservation<B> {
        let output = self.outputs.pop();
        match output {
            Some(ServerOutput::Persist(_, _)) => self.storage = Storage::Waiting,
            _ => {}
        }
        ServerObservation::Output(output)
    }
}

#[cfg(test)]
mod tests {
    use super::receive::{binding_for, policy_duration, receive_pool, registered, server_timers};
    use super::*;
    use crate::Value;
    use alloc::vec;
    use fictionet_proto_dhcp::dhcp;

    const ADDRESS: u32 = 0xc000_020a;

    fn config() -> ServerConfig {
        ServerConfig {
            addresses: vec![0xc000_0201],
            pools: vec![Pool {
                network: 0xc000_0200,
                mask: 0xffff_ff00,
                addresses: vec![ADDRESS],
                default_lease: Duration::Seconds(3600),
                maximum_lease: Duration::Seconds(7200),
                renewal_time: None,
                rebinding_time: None,
            }],
            interface_pools: vec![(0xc000_0201, 0)],
            relay_pools: Vec::new(),
            reachable_identifiers: vec![(0, vec![0xc000_0201])],
            registered_clients: None,
            address_overrides: Vec::new(),
            probes_disabled: Vec::new(),
            renewal_authority: Vec::new(),
            offer_milliseconds: 60_000,
            hold: Hold::Reserves,
            lease_requests: LeaseRequests::Honored,
            client_lease_durations: Vec::new(),
            explicit_defaults: Vec::new(),
            recognized: Codes([0; 4]),
            host: HostContext::STANDARD,
            client_parameters: Vec::new(),
            class_parameters: Vec::new(),
            subnet_parameters: Vec::new(),
            boot_server: 0,
            server_name: Vec::new(),
            boot_file: Vec::new(),
            offer_capacity: 64,
        }
    }

    fn binding(expires: Option<u64>) -> Binding {
        Binding {
            key: ClientKey::Hw(1, vec![2, 0, 0, 0, 0, 1]),
            address: ADDRESS,
            pool: 0,
            committed_at: 0,
            expires,
            renewal_time: None,
            rebinding_time: None,
            activity: Activity::Active,
            parameters: Vec::new(),
        }
    }

    type S = Server<[u8; 4], 8>;

    #[test]
    fn restart_keeps_lease_age() {
        let s = S::new(
            config(),
            5_000,
            vec![binding(Some(4_000)), binding(Some(6_000))],
            vec![],
        )
        .unwrap();
        assert!(s.bindings[0].activity == Activity::Inactive);
        assert!(s.bindings[1].activity == Activity::Active);
        assert!(S::new(config(), LIMIT + 1, vec![], vec![]).is_none());
    }

    #[test]
    fn restart_refuses_an_expiry_past_32_bit_seconds() {
        let now = 5_000;
        let last = now + REMAINING - 1;
        assert!(S::new(config(), now, vec![binding(Some(last))], vec![]).is_some());
        let far = vec![binding(Some(last)), binding(Some(now + REMAINING))];
        assert!(S::new(config(), now, far, vec![]).is_none());
        assert!(S::new(config(), now, vec![binding(None)], vec![]).is_some());
    }

    #[test]
    fn tick_expires_and_refuses_past_limit() {
        let mut s = S::new(config(), 0, vec![binding(Some(6_000))], vec![]).unwrap();
        assert!(matches!(s.tick(5_999), ServerObservation::Consumed));
        assert!(s.bindings[0].activity == Activity::Active);
        assert!(matches!(s.tick(1), ServerObservation::Consumed));
        assert!(s.bindings[0].activity == Activity::Inactive);
        let before = s.now();
        assert!(matches!(s.tick(LIMIT), ServerObservation::Refused));
        assert!(s.now() == before);
    }

    #[test]
    fn reply_waits_for_the_write() {
        let mut s = S::new(config(), 0, vec![], vec![]).unwrap();
        assert!(matches!(s.stored(), ServerObservation::Refused));
        assert!(matches!(s.drain(), ServerObservation::Output(None)));
        // A write queued with the reply behind it, as a commit leaves them.
        let _ = s
            .outputs
            .push(ServerOutput::Persist(vec![binding(None)], vec![]));
        s.storage = Storage::Queued;
        s.after_stored = Some(ServerOutput::Conflict(ADDRESS));
        assert!(s.room());
        assert!(matches!(s.stored(), ServerObservation::Refused));
        assert!(matches!(
            s.drain(),
            ServerObservation::Output(Some(ServerOutput::Persist(_, _)))
        ));
        assert!(s.queued() == 0);
        assert!(matches!(s.stored(), ServerObservation::Consumed));
        assert!(s.storage == Storage::Ready);
        assert!(matches!(
            s.drain(),
            ServerObservation::Output(Some(ServerOutput::Conflict(_)))
        ));
        assert!(matches!(s.stored(), ServerObservation::Refused));
    }

    #[test]
    fn pools_by_interface_relay_and_inform_address() {
        let mut c = config();
        c.relay_pools = vec![(0x0a00_0001, 0)];
        let discover = dhcp::MessageType::Discover;
        let inform = dhcp::MessageType::Inform;
        assert!(receive_pool(&c, discover, 0, 0, 0xc000_0201) == Some(0));
        assert!(receive_pool(&c, discover, 0, 0, 0xc000_0202).is_none());
        assert!(receive_pool(&c, discover, 0, 0x0a00_0001, 0) == Some(0));
        assert!(receive_pool(&c, discover, 0, 0x0a00_0002, 0xc000_0201).is_none());
        // An INFORM with 'ciaddr' is located by its address alone.
        assert!(receive_pool(&c, inform, ADDRESS, 0, 0).is_some());
        assert!(receive_pool(&c, inform, 0x0a00_0005, 0, 0xc000_0201).is_none());
        assert!(receive_pool(&c, inform, 0, 0, 0xc000_0201) == Some(0));
    }

    #[test]
    fn availability_and_registration() {
        let mut s = S::new(config(), 0, vec![binding(None)], vec![]).unwrap();
        let owner = ClientKey::Hw(1, vec![2, 0, 0, 0, 0, 1]);
        let other = ClientKey::ClientId(vec![7]);
        assert!(s.available(&owner, ADDRESS));
        assert!(!s.available(&other, ADDRESS));
        assert!(s.available(&other, ADDRESS + 1));
        s.unavailable.push(ADDRESS + 1);
        assert!(!s.available(&owner, ADDRESS + 1));
        assert!(registered(&s.config, &other));
        s.config.registered_clients = Some(vec![ClientKey::ClientId(vec![7])]);
        assert!(registered(&s.config, &other));
        assert!(!registered(&s.config, &owner));
    }

    #[test]
    fn lease_policy() {
        let mut c = config();
        let key = ClientKey::ClientId(vec![7]);
        let pool = &config().pools[0];
        let asked = |d| policy_duration(&c, &key, d, pool);
        assert!(asked(None) == Duration::Seconds(3600));
        assert!(asked(Some(Duration::Seconds(0))) == Duration::Seconds(3600));
        assert!(asked(Some(Duration::Seconds(60))) == Duration::Seconds(60));
        assert!(asked(Some(Duration::Infinity)) == Duration::Seconds(7200));
        c.lease_requests = LeaseRequests::Ignored;
        assert!(
            policy_duration(&c, &key, Some(Duration::Seconds(60)), pool) == Duration::Seconds(3600)
        );
        c.client_lease_durations = vec![(ClientKey::ClientId(vec![7]), Duration::Seconds(5))];
        assert!(policy_duration(&c, &key, None, pool) == Duration::Seconds(5));
        let bs = vec![binding(None)];
        assert!(binding_for(&bs, &key).is_none());
        assert!(binding_for(&bs, &ClientKey::Hw(1, vec![2, 0, 0, 0, 0, 1])) == Some(0));
    }

    #[test]
    fn timers_come_before_the_lease_ends() {
        // RFC 2131 section 4.4.5: T1 before T2 before expiry, whatever the
        // configured times and the entropy word.
        let configured = [
            None,
            Some(Duration::Seconds(1)),
            Some(Duration::Seconds(u32::MAX - 1)),
            Some(Duration::Infinity),
        ];
        for n in [3, 15, 16, 17, 3600, u32::MAX - 1] {
            for word in [0, 1, 12345, u32::MAX] {
                for t1 in configured {
                    for t2 in configured {
                        let (a, b) = server_timers(Duration::Seconds(n), t1, t2, word);
                        let (Some(Duration::Seconds(a)), Some(Duration::Seconds(b))) = (a, b)
                        else {
                            panic!("finite timers expected");
                        };
                        assert!(a < b && b < n);
                    }
                }
            }
        }
        assert!(server_timers(Duration::Seconds(2), None, None, 0) == (None, None));
    }

    #[test]
    fn a_renewal_without_authority_keeps_the_expiry() {
        // RFC 2131 sections 3.3 and 4.3.2: a pool of 3600 seconds and a
        // binding with 120 seconds left. A renewal the server has no
        // authority for keeps the 120; with authority, or for another
        // kind of request, the pool's policy applies.
        use super::receive::{RequestKind, request_kind};
        let key = binding(None).key;
        let now = 1_000_000;
        let s = S::new(config(), now, vec![binding(Some(now + 120_500))], vec![]).unwrap();
        let renewing = request_kind(dhcp::MessageType::Request, None, None, ADDRESS);
        assert!(renewing == Some(RequestKind::Extending(ADDRESS)));
        assert!(s.ack_duration(0, &key, None, renewing) == Some(Duration::Seconds(120)));
        let selecting = request_kind(dhcp::MessageType::Request, Some(1), Some(ADDRESS), 0);
        assert!(selecting == Some(RequestKind::Selecting(1, ADDRESS)));
        assert!(s.ack_duration(0, &key, None, selecting) == Some(Duration::Seconds(3600)));
        // The committed expiry is the binding's own, 120.5 s ahead, not
        // the advertised 120 s from now (Astra 2307 DHCP-H1).
        let kept = Duration::Seconds(120);
        assert!(s.ack_expiry(0, &key, renewing, kept) == Some(now + 120_500));
        assert!(s.ack_expiry(0, &key, selecting, kept) == Some(now + 120_000));
        let stranger = ClientKey::ClientId(vec![9]);
        assert!(s.ack_expiry(0, &stranger, renewing, kept) == Some(now + 120_000));
        assert!(
            s.ack_expiry(0, &key, selecting, Duration::Infinity)
                .is_none()
        );
        let mut c = config();
        c.renewal_authority = vec![0];
        let s = S::new(c, now, vec![binding(Some(now + 120_500))], vec![]).unwrap();
        assert!(s.ack_duration(0, &key, None, renewing) == Some(Duration::Seconds(3600)));
        let policy = Duration::Seconds(3600);
        assert!(s.ack_expiry(0, &key, renewing, policy) == Some(now + 3_600_000));
        assert!(request_kind(dhcp::MessageType::Request, Some(1), None, 0).is_none());
        assert!(request_kind(dhcp::MessageType::Request, None, None, 0).is_none());
        assert!(request_kind(dhcp::MessageType::Discover, None, None, ADDRESS).is_none());
        assert!(
            request_kind(dhcp::MessageType::Request, None, Some(ADDRESS), 0)
                == Some(RequestKind::Rebooting(ADDRESS))
        );
    }

    #[test]
    fn infinite_leases_carry_timers_a_client_accepts() {
        // RFC 2131 section 4.4.5 as the client tests it (`leaseFrom`): an
        // infinite lease has no timers, infinite ones, or T1 before a
        // finite T2. The configured ones are kept exactly then.
        let s = |n| Some(Duration::Seconds(n));
        let inf = Some(Duration::Infinity);
        let kept = [(None, None), (inf, inf), (None, inf), (s(5), s(10))];
        for (t1, t2) in kept {
            assert!(server_timers(Duration::Infinity, t1, t2, 7) == (t1, t2));
        }
        let dropped = [
            (s(10), s(5)),
            (s(5), s(5)),
            (s(5), None),
            (None, s(5)),
            (inf, s(5)),
        ];
        for (t1, t2) in dropped {
            assert!(server_timers(Duration::Infinity, t1, t2, 7) == (None, None));
        }
    }

    #[test]
    fn host_defaults_follow_recognition_and_the_subnet() {
        // RFC 1122 section 3.3.6: option 28 defaults to the subnet's own
        // broadcast address; a code the server does not recognize has none.
        let mut c = config();
        assert!(reply::host_default(&c, 0, 28).is_none());
        c.recognized.add(28);
        c.recognized.add(19);
        let Some(Value::Addr(b)) = reply::host_default(&c, 0, 28) else {
            panic!("a broadcast default expected");
        };
        assert!(b & 0xffff_ff00 == 0xc000_0200 && b | 0xffff_ff00 == u32::MAX);
        assert!(reply::host_default(&c, 1, 28).is_none());
        let ip_forwarding = Parameter {
            code: 19,
            value: Value::Flag(false),
        };
        assert!(reply::is_host_default(&c, 0, &ip_forwarding));
        let forwarding_on = Parameter {
            code: 19,
            value: Value::Flag(true),
        };
        assert!(!reply::is_host_default(&c, 0, &forwarding_on));
    }

    fn codes(ps: &[Parameter]) -> Vec<u8> {
        ps.iter().map(|p| p.code).collect()
    }

    #[test]
    fn selection_keeps_rule_order_and_requested_absences() {
        // The spec's example after `selectParameters`: a recognized requested
        // default wins over the old binding, a requested code without a
        // default stays absent although the binding has it, and option 28
        // is the client's own subnet broadcast (RFC 2131 section 4.3.1).
        let mut c = config();
        c.recognized = Codes([u64::MAX; 4]);
        let existing = [
            Parameter {
                code: 19,
                value: Value::Flag(true),
            },
            Parameter {
                code: 22,
                value: Value::U16(1500),
            },
        ];
        let key = ClientKey::ClientId(vec![7]);
        let ps = reply::select_parameters(&c, &existing, &[19, 22, 28], None, &key, 0);
        // 19 and 22 come from existing binding (overriding host default false for 19); 28 is subnet broadcast.
        assert!(codes(&ps) == [19, 22, 28]);
        assert!(matches!(ps[0].value, Value::Flag(true)));
        assert!(matches!(ps[1].value, Value::U16(1500)));
        assert!(matches!(ps[2].value, Value::Addr(0xc000_02ff)));

        // Requested codes take client > class > subnet > binding > explicit >
        // host default, then unrequested codes take binding, client, class,
        // subnet; duplicates in the request list are taken once; control
        // options never.
        let mut c = config();
        let p = |code, n| Parameter {
            code,
            value: Value::U32(n),
        };
        c.explicit_defaults = vec![p(42, 1), p(42, 2)];
        c.client_parameters = vec![(key.clone(), vec![p(3, 10), p(4, 11)])];
        c.class_parameters = vec![(vec![9, 9], vec![p(4, 20), p(5, 21)])];
        c.subnet_parameters = vec![
            (1, vec![p(7, 30)]),
            (0, vec![p(5, 31), p(6, 32), p(51, 33)]),
        ];
        let existing = [p(3, 0), p(42, 0)];
        let ps = reply::select_parameters(&c, &existing, &[42, 1, 42], Some(&[9, 9]), &key, 0);
        assert!(codes(&ps) == [42, 3, 4, 5, 6]);
        let values: Vec<_> = ps
            .iter()
            .map(|q| match q.value {
                Value::U32(n) => n,
                _ => u32::MAX,
            })
            .collect();
        // 42 is requested: existing binding (0) beats explicit default (1).
        assert!(values == [0, 0, 11, 21, 32]);
        let other = ClientKey::ClientId(vec![8]);
        let ps = reply::select_parameters(&c, &[], &[], Some(&[9]), &other, 1);
        assert!(codes(&ps) == [7]);

        // A requested code takes its client-specific value (3 -> 10) over
        // existing binding (0), and repeated requests are taken once; an
        // unconfigured requested code (99) stays absent.
        let ps = reply::select_parameters(&c, &existing, &[3, 42, 99, 3, 42, 3], None, &key, 0);
        assert!(codes(&ps) == [3, 42, 4, 5, 6]);
        assert!(matches!(ps[0].value, Value::U32(10)));
        assert!(matches!(ps[1].value, Value::U32(0)));
    }

    #[test]
    fn subnet_mask_goes_before_the_router() {
        // RFC 2132 section 3.3: with a router option, the subnet mask
        // comes first; the others keep their order.
        let p = |code| Parameter {
            code,
            value: Value::U32(0),
        };
        let mut ps = vec![p(6), p(3), p(15), p(1), p(42)];
        reply::option_order(&mut ps);
        assert!(codes(&ps) == [1, 6, 3, 15, 42]);
        let mut ps = vec![p(6), p(15), p(1)];
        reply::option_order(&mut ps);
        assert!(codes(&ps) == [6, 15, 1]);
        let mut ps = vec![p(6), p(3)];
        reply::option_order(&mut ps);
        assert!(codes(&ps) == [6, 3]);
    }

    #[test]
    fn room_counts_the_waiting_reply() {
        let mut s: Server<[u8; 4], 2> = Server::new(config(), 0, vec![], vec![]).unwrap();
        assert!(s.room());
        s.after_stored = Some(ServerOutput::Conflict(ADDRESS));
        assert!(!s.room());
    }

    fn request(kind: dhcp::MessageType, ciaddr: u32, giaddr: u32) -> reply::Request {
        reply::Request {
            kind,
            htype: 1,
            hw_addr: vec![2, 0, 0, 0, 0, 1],
            xid: 0x1234_5678,
            broadcast: false,
            ciaddr,
            giaddr,
            client_id: Some(vec![7]),
        }
    }

    #[test]
    fn replies_copy_the_request_and_drop_boot_fields_in_a_nak() {
        // RFC 2131 Table 3 and RFC 6842 section 3.
        let mut c = config();
        c.boot_server = 0xc000_0203;
        c.server_name = vec![b's'];
        c.boot_file = vec![b'f'];
        let q = request(dhcp::MessageType::Request, ADDRESS, 0);
        let ack = reply::reply_base(&c, &q, ReplyType::Ack, 0xc000_0201);
        assert!(ack.xid == q.xid && ack.htype == 1 && ack.hw_addr == q.hw_addr);
        assert!(ack.ciaddr == ADDRESS && ack.siaddr == c.boot_server);
        assert!(ack.server_id == 0xc000_0201 && ack.client_id == Some(vec![7]));
        assert!(ack.server_name == b"s" && ack.boot_file == b"f");
        assert!(ack.diagnostic.as_deref() == Some(b"OK".as_slice()));
        assert!(ack.yiaddr == 0 && ack.lease_time.is_none() && ack.parameters.is_empty());
        let nak = reply::reply_base(&c, &q, ReplyType::Nak, 0xc000_0201);
        assert!(nak.ciaddr == 0 && nak.siaddr == 0 && !nak.broadcast);
        assert!(nak.server_name.is_empty() && nak.boot_file.is_empty());
        assert!(nak.diagnostic.as_deref() == Some(b"NAK".as_slice()));
        // RFC 2131 section 4.3.2: relayed DHCPNAK MUST set the broadcast bit.
        let relayed = request(dhcp::MessageType::Request, 0, 0x0a00_0001);
        let relayed_nak = reply::reply_base(&c, &relayed, ReplyType::Nak, 0xc000_0201);
        assert!(relayed_nak.broadcast);
        let inform = request(dhcp::MessageType::Inform, ADDRESS, 0);
        let informed = reply::reply_base(&c, &inform, ReplyType::Ack, 0xc000_0201);
        assert!(informed.ciaddr == 0);
        let offer = reply::reply_base(
            &c,
            &request(dhcp::MessageType::Discover, 0, 0),
            ReplyType::Offer,
            1,
        );
        assert!(offer.ciaddr == 0 && offer.siaddr == c.boot_server);
    }

    #[test]
    fn replies_take_the_route_of_section_4_1() {
        use dhcp::MessageType::{Discover, Inform, Request};
        let c = config();
        let route = |q: &reply::Request, kind, unicast| {
            let mut r = reply::reply_base(&c, q, kind, 0xc000_0201);
            r.yiaddr = ADDRESS;
            let d = reply::reply_destination(q, &r, unicast);
            assert!(d.src_ip == 0xc000_0201);
            (d.dst_ip, d.dst_port, d.link_broadcast, d.link_dst)
        };
        let possible = Unicast::Possible;
        let relay = 0x0a00_0001;
        // INFORM: to 'ciaddr', even through a relay (section 4.3.5).
        let q = request(Inform, ADDRESS, relay);
        assert!(route(&q, ReplyType::Ack, possible) == (ADDRESS, 68, false, None));
        // Relayed: to the relay's server port.
        let q = request(Request, 0, relay);
        assert!(route(&q, ReplyType::Nak, possible) == (relay, 67, false, None));
        // A local NAK is broadcast, even to a client with an address.
        let q = request(Request, ADDRESS, 0);
        assert!(route(&q, ReplyType::Nak, possible) == (u32::MAX, 68, true, None));
        assert!(route(&q, ReplyType::Ack, possible) == (ADDRESS, 68, false, None));
        let mut q = request(Discover, 0, 0);
        let hw = Some(q.hw_addr.clone());
        assert!(route(&q, ReplyType::Offer, possible) == (ADDRESS, 68, false, hw));
        assert!(route(&q, ReplyType::Offer, Unicast::Impossible) == (u32::MAX, 68, true, None));
        q.broadcast = true;
        assert!(route(&q, ReplyType::Offer, possible) == (u32::MAX, 68, true, None));
    }

    #[test]
    fn acknowledgement_and_nak_by_request_kind() {
        // RFC 2131 sections 3.2 and 4.3.2.
        use super::receive::RequestKind::{Extending, Rebooting, Selecting};
        let key = binding(None).key;
        let other = ClientKey::ClientId(vec![9]);
        let me = 0xc000_0201;
        let off = 0x0a00_0005;
        let mut s = S::new(config(), 0, vec![binding(None)], vec![]).unwrap();
        // SELECTING this server: an ACK for an available pool address,
        // else a NAK; another server's: silence.
        assert!(s.may_acknowledge(&key, Some(Selecting(me, ADDRESS)), 0));
        assert!(!s.may_acknowledge(&other, Some(Selecting(me, ADDRESS)), 0));
        assert!(s.should_nak(&other, Some(Selecting(me, ADDRESS)), 0));
        assert!(!s.should_nak(&other, Some(Selecting(1, ADDRESS)), 0));
        // INIT-REBOOT: the client's own binding, NAK off the subnet, and
        // silence for a client unknown here.
        assert!(s.may_acknowledge(&key, Some(Rebooting(ADDRESS)), 0));
        assert!(!s.may_acknowledge(&key, Some(Rebooting(ADDRESS + 1)), 0));
        assert!(s.should_nak(&key, Some(Rebooting(ADDRESS + 1)), 0));
        assert!(s.should_nak(&other, Some(Rebooting(off)), 0));
        assert!(!s.should_nak(&other, Some(Rebooting(ADDRESS)), 0));
        // RENEWING: the client's live binding without authority; no NAK
        // without authority.
        assert!(s.may_acknowledge(&key, Some(Extending(ADDRESS)), 0));
        assert!(!s.may_acknowledge(&other, Some(Extending(ADDRESS)), 0));
        assert!(!s.should_nak(&key, Some(Extending(off)), 0));
        s.config.renewal_authority = vec![0];
        assert!(s.should_nak(&key, Some(Extending(off)), 0));
        assert!(s.should_nak(&key, Some(Extending(ADDRESS + 1)), 0));
        assert!(!s.should_nak(&key, Some(Extending(ADDRESS)), 0));
        // An inactive binding: INIT-REBOOT still acknowledged by its
        // address, renewal only under authority.
        s.bindings[0].activity = Activity::Inactive;
        assert!(s.may_acknowledge(&key, Some(Rebooting(ADDRESS)), 0));
        assert!(s.may_acknowledge(&key, Some(Extending(ADDRESS)), 0));
        s.config.renewal_authority = Vec::new();
        assert!(!s.may_acknowledge(&key, Some(Extending(ADDRESS)), 0));
        assert!(!s.should_nak(&key, Some(Rebooting(ADDRESS + 1)), 0));
        // No pool, no kind: neither.
        assert!(!s.may_acknowledge(&key, None, 0));
        assert!(!s.should_nak(&key, Some(Selecting(me, ADDRESS)), 1));
    }

    #[test]
    fn an_ack_keeps_to_the_offer_it_accepts() {
        // RFC 2131 section 3.1: a DHCPREQUEST with another vendor class
        // than its DISCOVER selects another option 43; the ACK drops it.
        let p = |code, value| Parameter { code, value };
        let key = binding(None).key;
        let me = 0xc000_0201;
        let q = request(dhcp::MessageType::Request, 0, 0);
        let mut message = reply::reply_base(&config(), &q, ReplyType::Offer, me);
        message.parameters = vec![
            p(43, Value::Opaque(vec![1])),
            p(6, Value::Addrs(vec![1, 2])),
            p(46, Value::NodeType(3)),
            p(21, Value::AddrPairs(vec![(1, 2)])),
        ];
        let offer = HeldOffer {
            key: key.clone(),
            address: ADDRESS,
            pool: 0,
            held_until: 1,
            message,
            hold: Hold::Reserves,
        };
        let selection = || {
            vec![
                p(43, Value::Opaque(vec![2])),
                p(6, Value::Addrs(vec![1, 2])),
                p(15, Value::Text(b"example".to_vec())),
                p(46, Value::NodeType(1)),
                p(21, Value::AddrPairs(vec![(1, 3)])),
            ]
        };
        let codes = |ps: Vec<Parameter>| ps.iter().map(|x| x.code).collect::<Vec<u8>>();
        let offers = [offer];
        let kept = reply::agreeing(&offers, &key, Some(me), Some(ADDRESS), selection());
        // 43 and 21 conflict; 6 agrees; 15 is not offered; node types 3 and
        // 1 are both B node (RFC 2132 section 8.7).
        assert!(codes(kept) == vec![6, 15, 46]);
        // Another server, address or client: the offer is not accepted.
        let other = ClientKey::ClientId(vec![9]);
        for (k, server, address) in [
            (&key, Some(me + 1), Some(ADDRESS)),
            (&key, None, Some(ADDRESS)),
            (&key, Some(me), Some(ADDRESS + 1)),
            (&other, Some(me), Some(ADDRESS)),
        ] {
            let all = reply::agreeing(&offers, k, server, address, selection());
            assert!(codes(all) == vec![43, 6, 15, 46, 21]);
        }
    }
}

//! Shared test fixtures for `fictionet-net` integration tests: a zero-allocation
//! Ethernet pipe (`FixedPipe`) and DHCPv4 / DNS server builders.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

#[cfg(not(feature = "trace"))]
pub mod fixed_pipe {
    use std::cell::RefCell;
    use std::rc::Rc;

    use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
    use fictionet_net::time::Instant;

    const FRAME_CAP: usize = 1536;
    const RING_CAP: usize = 32;

    struct FixedRing {
        frames: [[u8; FRAME_CAP]; RING_CAP],
        lens: [usize; RING_CAP],
        head: usize,
        len: usize,
    }

    impl FixedRing {
        fn new_shared() -> Rc<RefCell<Self>> {
            Rc::new(RefCell::new(Self {
                frames: [[0u8; FRAME_CAP]; RING_CAP],
                lens: [0usize; RING_CAP],
                head: 0,
                len: 0,
            }))
        }

        fn push(&mut self, data: &[u8]) {
            assert!(self.len < RING_CAP, "test frame ring overflow");
            assert!(data.len() <= FRAME_CAP, "frame exceeds test buffer");
            let slot = (self.head + self.len) % RING_CAP;
            self.frames[slot][..data.len()].copy_from_slice(data);
            self.lens[slot] = data.len();
            self.len += 1;
        }

        fn pop_into(&mut self, out: &mut [u8; FRAME_CAP]) -> Option<usize> {
            if self.len == 0 {
                return None;
            }
            let slot = self.head;
            let n = self.lens[slot];
            out[..n].copy_from_slice(&self.frames[slot][..n]);
            self.head = (self.head + 1) % RING_CAP;
            self.len -= 1;
            Some(n)
        }
    }

    pub struct FixedPipe {
        rx: Rc<RefCell<FixedRing>>,
        tx: Rc<RefCell<FixedRing>>,
        scratch: [u8; FRAME_CAP],
        rx_len: usize,
    }

    impl FixedPipe {
        pub fn pair() -> (Self, Self) {
            let a_to_b = FixedRing::new_shared();
            let b_to_a = FixedRing::new_shared();
            let a = Self {
                rx: Rc::clone(&b_to_a),
                tx: Rc::clone(&a_to_b),
                scratch: [0u8; FRAME_CAP],
                rx_len: 0,
            };
            let b = Self {
                rx: a_to_b,
                tx: b_to_a,
                scratch: [0u8; FRAME_CAP],
                rx_len: 0,
            };
            (a, b)
        }
    }

    pub struct FixedRx<'a>(&'a [u8]);
    pub struct FixedTx<'a>(&'a RefCell<FixedRing>);

    impl RxToken for FixedRx<'_> {
        fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
            f(self.0)
        }
    }

    impl TxToken for FixedTx<'_> {
        fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
            let mut buf = [0u8; FRAME_CAP];
            let out = f(&mut buf[..len]);
            self.0.borrow_mut().push(&buf[..len]);
            out
        }
    }

    impl Device for FixedPipe {
        type RxToken<'a> = FixedRx<'a>;
        type TxToken<'a> = FixedTx<'a>;

        fn receive(&mut self, _: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
            let n = self.rx.borrow_mut().pop_into(&mut self.scratch)?;
            self.rx_len = n;
            Some((FixedRx(&self.scratch[..self.rx_len]), FixedTx(&self.tx)))
        }

        fn transmit(&mut self, _: Instant) -> Option<Self::TxToken<'_>> {
            Some(FixedTx(&self.tx))
        }

        fn capabilities(&self) -> DeviceCapabilities {
            let mut caps = DeviceCapabilities::default();
            caps.medium = Medium::Ethernet;
            caps.max_transmission_unit = 1514;
            caps
        }
    }
}

#[cfg(feature = "socket-dhcpv4")]
pub mod dhcp_fixture {
    use fictionet_engine_dhcp::server::{
        Arenas, Binding, Config, Declined, LeaseRequests, Limits, Memory, Offer, Param, Place,
        Pool, Restored, Server, Unicast, VendorItems, layout,
    };
    use fictionet_engine_dhcp::{Codes, Duration, HostContext};

    pub struct DhcpHeap;

    impl Memory for DhcpHeap {
        type Bindings = Vec<Binding>;
        type Offers = Vec<Offer>;
        type Declined = Vec<Declined>;
        type Places = Vec<Place>;
        type Joined = Vec<u8>;
    }

    pub fn server_config<'a>(
        pools: &'a [Pool],
        values: &'a [u8],
        explicit: &'a [Param],
    ) -> Config<'a> {
        Config {
            pools,
            values,
            explicit,
            clients: &[],
            classes: &[],
            subnets: &[],
            recognized: Codes::NONE,
            host: HostContext::STANDARD,
            default_lease: Duration::Seconds(3600),
            maximum_lease: Duration::Seconds(7200),
            lease_requests: LeaseRequests::Honored,
            offer_hold_ms: 60_000,
            decline_probation_s: None,
            unicast: Unicast::Possible,
            boot_server: 0,
            server_name: b"",
            boot_file: b"",
            client_id_bytes_max: 64,
            hardware_clients_max: 4,
            vendor_items: VendorItems::One,
        }
    }

    pub fn server_engine<'c>(cfg: Config<'c>) -> Server<'c, DhcpHeap> {
        let limits = Limits {
            leases: 8,
            offers: 8,
            declined: 2,
        };
        let l = layout(&limits, cfg.pools).expect("DHCP server limits fit");
        let arenas = Arenas::<DhcpHeap> {
            bindings: vec![Binding::EMPTY; l.bindings],
            offers: vec![Offer::EMPTY; l.offers],
            declined: vec![
                Declined {
                    address: 0,
                    at_s: 0,
                };
                l.declined
            ],
            places: vec![Place::EMPTY; l.places],
            joined: vec![0u8; l.joined],
        };
        let nothing = Restored {
            bindings: 0,
            declined: 0,
        };
        Server::new(cfg, arenas, 0, nothing).expect("DHCP server config is sound")
    }
}

#[cfg(feature = "socket-dns")]
pub mod dns_fixture {
    use fictionet_engine_dns::responder::{
        Arenas, BlockedRow, Config, Limits, Memory, RecordRow, Server, ZoneRow, layout,
    };
    use fictionet_proto_dns::dns_message::{Name, Record};

    pub struct DnsHeap;

    impl Memory for DnsHeap {
        type Zones = Vec<ZoneRow>;
        type Records = Vec<RecordRow>;
        type Blocked = Vec<BlockedRow>;
        type Octets = Vec<u8>;
        type Stage = Vec<u8>;
        type Sections = Vec<Record>;
    }

    const EMPTY_RECORD: Record = Record {
        name: Name {
            wire: fictionet_codec::parse::Span::EMPTY,
        },
        kind: 0,
        class: 0,
        ttl: 0,
        data: fictionet_codec::parse::Span::EMPTY,
    };

    pub fn wire_name(dotted: &str) -> Vec<u8> {
        let mut out = Vec::new();
        for label in dotted.split('.').filter(|l| !l.is_empty()) {
            out.push(label.len() as u8);
            out.extend_from_slice(label.as_bytes());
        }
        out.push(0);
        out
    }

    pub fn soa_rdata(primary: &str) -> Vec<u8> {
        let mut data = wire_name(primary);
        data.extend(wire_name(&format!("hostmaster.{primary}")));
        for v in [1u32, 3600, 600, 86400, 300] {
            data.extend_from_slice(&v.to_be_bytes());
        }
        data
    }

    pub fn server(limits: &Limits, udp_payload: u16) -> Server<DnsHeap> {
        let l = layout(limits);
        let arenas = Arenas::<DnsHeap> {
            zones: vec![ZoneRow::EMPTY; l.zones],
            records: vec![RecordRow::EMPTY; l.records],
            blocked: vec![BlockedRow::EMPTY; l.blocked],
            octets: vec![0u8; l.octets],
            stage: vec![0u8; l.stage],
            sections: vec![EMPTY_RECORD; l.sections],
        };
        Server::new(Config::new(udp_payload), arenas).expect("DNS server config is sound")
    }
}

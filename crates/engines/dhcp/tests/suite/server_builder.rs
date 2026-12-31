//! What a server's builder refuses, with the reason it gives, and what a
//! server has by default.

use std::net::Ipv4Addr;
use std::time::Duration;

use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_dhcp::server::{
    Arenas, Authority, Binding, BindingError, BuildError, Builder, ClassParam, ClassParamRow,
    ClientKey, ClientParam, ClientParamRow, Declined, DeclinedError, KeyKind, LeaseState, Limits,
    Memory, Offer, Outcome, Param, ParamRow, ParameterError, ParameterList, Place, Pool, PoolError,
    PoolRow, REPLY_BYTES_MAX, Server, SubnetParam, SubnetParamRow, Table, TextError,
};
use fictionet_engine_dhcp::{Hardware, HostContext, LIMIT, LeaseTime};
use fictionet_proto_dhcp::dhcp;

const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const FIRST: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 10);
const POOLS: [Pool; 1] = [Pool {
    network: match Cidr::new(Address::V4([192, 0, 2, 77]), 24) {
        Ok(network) => network,
        Err(_) => panic!("a prefix"),
    },
    server_address: SERVER,
    first: FIRST,
    last: Ipv4Addr::new(192, 0, 2, 20),
    authority: Authority::Extends,
    renewal_time: None,
    rebinding_time: None,
}];
const LIMITS: Limits = Limits {
    leases: 2,
    offers: 2,
    declined: 1,
};
const LEASE_MOST_S: u32 = u32::MAX - 1;

fn settings() -> Builder<'static> {
    Server::builder(LIMITS, &POOLS)
}

fn refused(settings: Builder<'_>) -> Option<BuildError> {
    settings.build(Time(1000)).err()
}

fn seconds(n: u64) -> LeaseTime {
    LeaseTime::Ends(Duration::from_secs(n))
}

fn binding(client: u8, address: Ipv4Addr) -> Binding {
    let mut binding = Binding::EMPTY;
    binding.key.kind = KeyKind::ClientId;
    binding.key.length = 2;
    binding.key.octets[1] = client;
    binding.address = address;
    binding
}

/// The reply to a DHCPDISCOVER with this client identifier that asks for
/// `lease_s` and for `codes`.
fn offer(
    settings: Builder<'_>,
    client_id: &[u8],
    lease_s: Option<u32>,
    codes: &[u8],
) -> Option<Vec<u8>> {
    let mut discover = vec![0; 236];
    discover[..3].copy_from_slice(&[1, 1, 6]);
    discover[28..34].copy_from_slice(&[2, 0, 0, 0, 0, 7]);
    discover.extend_from_slice(&[99, 130, 83, 99, 53, 1, 1]);
    let asked = lease_s.map(u32::to_be_bytes);
    let lease = asked.as_ref().map_or(&[][..], |lease| lease);
    for (code, value) in [(61, client_id), (51, lease), (55, codes)] {
        if !value.is_empty() {
            discover.extend_from_slice(&[code, value.len() as u8]);
            discover.extend_from_slice(value);
        }
    }
    discover.push(255);
    let mut server = settings.build(Time(0)).expect("sound settings");
    let mut out = vec![0; REPLY_BYTES_MAX];
    match server.receive(&discover, SERVER, &mut out) {
        Outcome::Reply { length, .. } => Some(out[..length].to_vec()),
        Outcome::Silent => None,
        other => panic!("{other:?}"),
    }
}

fn option(reply: &[u8], code: u8) -> Option<Vec<u8>> {
    let overload = dhcp::decode(reply).expect("the reply decodes").overload;
    let mut value = vec![0; 255];
    match dhcp::option(reply, overload, code, &mut value) {
        dhcp::Value::Held(length) => Some(value[..length].to_vec()),
        _ => None,
    }
}

fn lease(settings: Builder<'_>, asked: Option<u32>) -> Option<Vec<u8>> {
    option(&offer(settings, &[], asked, &[]).expect("an offer"), 51)
}

#[test]
fn a_server_has_its_defaults() {
    let half_day = 43_200u32.to_be_bytes().to_vec();
    assert_eq!(lease(settings(), None), Some(half_day.clone()));
    let day = 86_400u32.to_be_bytes().to_vec();
    assert_eq!(lease(settings(), Some(100_000)), Some(day));
    let own = settings().honors_requested_lease(false);
    assert_eq!(lease(own, Some(100_000)), Some(half_day));
    // The mask is the pool's, and the bits after its prefix are not read.
    let reply = offer(settings(), &[], None, &[1]).expect("an offer");
    assert_eq!(option(&reply, 1), Some(vec![255, 255, 255, 0]));
}

#[test]
fn a_client_with_a_longer_identifier_gets_no_offer() {
    assert!(offer(settings(), &[7; 64], None, &[]).is_some());
    assert!(offer(settings(), &[7; 65], None, &[]).is_none());
    assert!(offer(settings().client_id_bytes(65), &[7; 65], None, &[]).is_some());
}

#[test]
fn a_part_of_a_second_in_a_lease_counts_as_a_whole_one() {
    let lease_time = LeaseTime::Ends(Duration::from_millis(1500));
    assert_eq!(
        lease(settings().default_lease(lease_time), None),
        Some(vec![0, 0, 0, 2])
    );
    let least = LeaseTime::Ends(Duration::from_nanos(1));
    assert_eq!(
        lease(settings().default_lease(least), None),
        Some(vec![0, 0, 0, 1])
    );
}

#[test]
fn a_lease_the_server_cannot_give_is_refused() {
    let most = u64::from(LEASE_MOST_S);
    for (long, refused_s) in [
        (seconds(0), Some(0)),
        (seconds(most), None),
        (LeaseTime::Ends(Duration::new(most, 1)), Some(most + 1)),
        (seconds(most + 1), Some(most + 1)),
        (LeaseTime::NoEnd, None),
    ] {
        let default = settings().maximum_lease(LeaseTime::NoEnd);
        assert_eq!(
            refused(default.default_lease(long)),
            refused_s.map(|seconds| BuildError::DefaultLease {
                seconds,
                least: 1,
                most: LEASE_MOST_S,
            })
        );
        let maximum = settings().default_lease(seconds(1));
        assert_eq!(
            refused(maximum.maximum_lease(long)),
            refused_s.map(|seconds| BuildError::MaximumLease {
                seconds,
                least: 1,
                most: LEASE_MOST_S,
            })
        );
    }
    assert_eq!(
        refused(settings().maximum_lease(seconds(43_199))),
        Some(BuildError::DefaultPastMaximum)
    );
}

#[test]
fn a_span_that_does_not_fit_is_refused() {
    let most = LIMIT / 1000;
    let long = Duration::from_secs(most + 1);
    assert_eq!(
        refused(settings().offer_hold(long)),
        Some(BuildError::OfferHold {
            seconds: most + 1,
            most
        })
    );
    let most = u32::MAX;
    let long = u64::from(most) + 1;
    let probation = |n| settings().decline_probation(Some(Duration::from_secs(n)));
    assert_eq!(refused(probation(long - 1)), None);
    assert_eq!(
        refused(probation(long)),
        Some(BuildError::DeclineProbation {
            seconds: long,
            most
        })
    );
    assert_eq!(
        settings().build(Time(LIMIT + 1)).err(),
        Some(BuildError::Now {
            milliseconds: LIMIT + 1,
            most: LIMIT
        })
    );
}

#[test]
fn the_other_settings_are_refused_with_their_bound() {
    assert_eq!(
        refused(settings().client_id_bytes(256)),
        Some(BuildError::ClientIdBytes {
            bytes: 256,
            most: 255
        })
    );
    let host = HostContext {
        keepalive_interval_seconds: 7199,
        ..HostContext::STANDARD
    };
    assert_eq!(
        refused(settings().host(host)),
        Some(BuildError::KeepaliveInterval {
            seconds: 7199,
            least: 7200
        })
    );
    let long = |octets, most| TextError::Long { octets, most };
    assert_eq!(refused(settings().server_name(&[b'a'; 63])), None);
    assert_eq!(
        refused(settings().server_name(&[b'a'; 64])),
        Some(BuildError::ServerName(long(64, 63)))
    );
    assert_eq!(
        refused(settings().server_name(b"a\0b")),
        Some(BuildError::ServerName(TextError::Nul))
    );
    assert_eq!(refused(settings().boot_file(&[b'a'; 127])), None);
    assert_eq!(
        refused(settings().boot_file(&[b'a'; 128])),
        Some(BuildError::BootFile(long(128, 127)))
    );
    assert_eq!(
        refused(settings().boot_file(b"\0")),
        Some(BuildError::BootFile(TextError::Nul))
    );
}

#[test]
fn a_wrong_pool_is_named() {
    let with = |change: fn(&mut Pool)| {
        let mut pools = POOLS;
        change(&mut pools[0]);
        refused(Server::builder(LIMITS, &pools))
    };
    let wrong = |error| Some(BuildError::Pool { pool: 0, error });
    let six = |pool: &mut Pool| pool.network = Cidr::new(Address::v6(1 << 64), 64).unwrap();
    assert_eq!(with(six), wrong(PoolError::Ipv6));
    assert_eq!(
        with(|pool| pool.first = Ipv4Addr::new(192, 0, 2, 21)),
        wrong(PoolError::Range)
    );
    assert_eq!(
        with(|pool| pool.last = Ipv4Addr::new(192, 0, 3, 20)),
        wrong(PoolError::Range)
    );
    assert_eq!(
        with(|pool| pool.first = Ipv4Addr::new(192, 0, 2, 0)),
        wrong(PoolError::Range)
    );
    assert_eq!(
        with(|pool| pool.server_address = Ipv4Addr::UNSPECIFIED),
        wrong(PoolError::ServerAddress)
    );
    assert_eq!(
        with(|pool| pool.first = SERVER),
        wrong(PoolError::LeasesServerAddress { pool: 0 })
    );
    assert_eq!(
        refused(Server::builder(LIMITS, &[POOLS[0], POOLS[0]])),
        wrong(PoolError::Overlaps { pool: 1 })
    );
    let seconds = u64::from(LEASE_MOST_S) + 1;
    let most = LEASE_MOST_S;
    assert_eq!(
        with(|pool| pool.renewal_time = Some(self::seconds(u64::from(u32::MAX)))),
        wrong(PoolError::RenewalTime { seconds, most })
    );
    assert_eq!(
        with(|pool| pool.rebinding_time = Some(self::seconds(u64::from(u32::MAX)))),
        wrong(PoolError::RebindingTime { seconds, most })
    );
    assert_eq!(
        with(|pool| pool.renewal_time = Some(LeaseTime::NoEnd)),
        None
    );
}

#[test]
fn a_wrong_parameter_is_named() {
    let good = Param {
        code: 15,
        value: b"example.net",
    };
    let of = |code, value| Param { code, value };
    let list = ParameterList::All;
    for (param, error) in [
        (of(58, &[0; 4]), ParameterError::Code),
        (of(0, &[0]), ParameterError::Code),
        (of(3, &[192, 0, 2]), ParameterError::Value),
        (
            of(15, &[b'a'; 256]),
            ParameterError::Long {
                octets: 256,
                most: 255,
            },
        ),
    ] {
        assert_eq!(
            refused(settings().parameters(&[good, param])),
            Some(BuildError::Parameter {
                list,
                row: 1,
                error
            })
        );
    }
    let row = 0;
    let vendor = settings().several_vendor_items(true);
    let error = ParameterError::VendorItems;
    assert_eq!(
        refused(vendor.parameters(&[of(43, &[1])])),
        Some(BuildError::Parameter { list, row, error })
    );
    let value = &[192, 0, 2, 1];
    let subnet = SubnetParam {
        pool: 1,
        code: 3,
        value,
    };
    let (list, error) = (ParameterList::Subnet, ParameterError::Pool);
    assert_eq!(
        refused(settings().subnet_parameters(&[subnet])),
        Some(BuildError::Parameter { list, row, error })
    );
    let class = ClassParam {
        class: b"v1",
        code: 100,
        value,
    };
    let (list, error) = (ParameterList::Class, ParameterError::Code);
    assert_eq!(
        refused(settings().class_parameters(&[class])),
        Some(BuildError::Parameter { list, row, error })
    );
    let list = ParameterList::Client;
    let hardware = Hardware::Other {
        kind: 1,
        address: &[2; 17],
    };
    for (pool, client, error) in [
        (1, ClientKey::Id(&[0, 1]), ParameterError::Pool),
        (0, ClientKey::Id(&[1; 65]), ParameterError::Client),
        (0, ClientKey::Hardware(hardware), ParameterError::Client),
    ] {
        let client = ClientParam {
            pool,
            client,
            code: 3,
            value,
        };
        assert_eq!(
            refused(settings().client_parameters(&[client])),
            Some(BuildError::Parameter { list, row, error })
        );
    }
}

#[test]
fn the_more_specific_parameter_goes_first() {
    let id = &[0, 9][..];
    let every = [Param {
        code: 3,
        value: &[192, 0, 2, 1],
    }];
    let subnet = [SubnetParam {
        pool: 0,
        code: 3,
        value: &[192, 0, 2, 2],
    }];
    let client = [ClientParam {
        pool: 0,
        client: ClientKey::Id(id),
        code: 3,
        value: &[192, 0, 2, 3],
    }];
    let router = |settings| option(&offer(settings, id, None, &[3]).expect("an offer"), 3);
    let settings = settings().parameters(&every);
    assert_eq!(router(settings.clone()), Some(vec![192, 0, 2, 1]));
    let settings = settings.subnet_parameters(&subnet);
    assert_eq!(router(settings.clone()), Some(vec![192, 0, 2, 2]));
    let settings = settings.client_parameters(&client);
    assert_eq!(router(settings), Some(vec![192, 0, 2, 3]));
}

#[test]
fn a_reply_past_the_shortest_a_client_takes_is_refused() {
    let long = [
        Param {
            code: 15,
            value: &[b'a'; 100],
        },
        Param {
            code: 17,
            value: &[b'b'; 200],
        },
    ];
    // Without the values: 275 octets, an identifier of 64 and the mask's 6.
    assert_eq!(
        refused(settings().parameters(&long)),
        Some(BuildError::ReplyTooLong {
            bytes: 275 + 64 + 6 + 102 + 202,
            most: REPLY_BYTES_MAX,
        })
    );
}

#[test]
fn a_broadcast_address_against_the_mask_names_the_pool() {
    let broadcast = [Param {
        code: 28,
        value: &[192, 0, 2, 127],
    }];
    assert_eq!(
        refused(settings().parameters(&broadcast)),
        Some(BuildError::Broadcast { pool: 0 })
    );
}

#[test]
fn a_stored_row_no_server_writes_is_named() {
    let good = binding(1, FIRST);
    let wrong = |change: fn(&mut Binding), error| {
        let mut bad = binding(2, FIRST);
        change(&mut bad);
        assert_eq!(
            refused(settings().bindings(&[good, bad])),
            Some(BuildError::Binding { row: 1, error })
        );
    };
    wrong(|row| row.pool = 1, BindingError::Pool);
    wrong(|row| row.key.length = 256, BindingError::Key);
    wrong(
        |row| {
            row.key.kind = KeyKind::Hardware;
            row.key.length = 17;
        },
        BindingError::Key,
    );
    wrong(|row| row.hardware.length = 17, BindingError::Hardware);
    wrong(
        |row| row.address = Ipv4Addr::new(192, 0, 3, 10),
        BindingError::Address,
    );
    wrong(
        |row| row.expires_s = Some(1 + u64::from(u32::MAX)),
        BindingError::Expiry,
    );
    wrong(|row| row.params.count = 1, BindingError::Parameters);
    wrong(
        |row| row.key = binding(1, FIRST).key,
        BindingError::SameClient { row: 0 },
    );
    let live = |client| Binding {
        state: LeaseState::Live,
        ..binding(client, FIRST)
    };
    let error = BindingError::SameAddress { row: 0 };
    assert_eq!(
        refused(settings().bindings(&[live(1), live(2)])),
        Some(BuildError::Binding { row: 1, error })
    );

    let declined = |address, at_s| Declined { address, at_s };
    let now = declined(FIRST, 1);
    for (second, error) in [
        (declined(SERVER, 2), DeclinedError::Future),
        (declined(FIRST, 0), DeclinedError::SameAddress { row: 0 }),
    ] {
        assert_eq!(
            refused(settings().declined(&[now, second])),
            Some(BuildError::Declined { row: 1, error })
        );
    }
}

#[test]
fn stored_rows_past_the_limits_are_refused() {
    let bindings = [1, 2, 3].map(|n| binding(n, FIRST));
    assert_eq!(refused(settings().bindings(&bindings[..2])), None);
    assert_eq!(
        refused(settings().bindings(&bindings)),
        Some(BuildError::Restored {
            table: Table::Bindings,
            rows: 3,
            room: 2
        })
    );
    let declined = [100, 101].map(|n| Declined {
        address: Ipv4Addr::new(192, 0, 2, n),
        at_s: 0,
    });
    assert_eq!(refused(settings().declined(&declined[..1])), None);
    assert_eq!(
        refused(settings().declined(&declined)),
        Some(BuildError::Restored {
            table: Table::Declined,
            rows: 2,
            room: 1
        })
    );
}

struct Vectors;

impl Memory for Vectors {
    type Bindings = Vec<Binding>;
    type Offers = Vec<Offer>;
    type Declined = Vec<Declined>;
    type Places = Vec<Place>;
    type Joined = Vec<u8>;
    type Pools = Vec<PoolRow>;
    type Values = Vec<u8>;
    type Parameters = Vec<ParamRow>;
    type ClientParameters = Vec<ClientParamRow>;
    type ClassParameters = Vec<ClassParamRow>;
    type SubnetParameters = Vec<SubnetParamRow>;
}

#[test]
fn memory_of_another_length_is_refused() {
    let value = b"example.net";
    let name = [Param { code: 15, value }];
    let settings = settings().parameters(&name);
    let l = settings.layout().expect("a small server");
    assert_eq!((l.declined, l.places, l.values), (12, 13, value.len()));
    let build = |change: fn(&mut Arenas<Vectors>)| {
        let mut arenas = Arenas::<Vectors> {
            bindings: vec![Binding::EMPTY; l.bindings],
            offers: vec![Offer::EMPTY; l.offers],
            declined: vec![Declined::EMPTY; l.declined],
            places: vec![Place::EMPTY; l.places],
            joined: vec![0; l.joined],
            pools: vec![PoolRow::EMPTY; l.pools],
            values: vec![0; l.values],
            parameters: vec![ParamRow::EMPTY; l.parameters],
            client_parameters: vec![ClientParamRow::EMPTY; l.client_parameters],
            class_parameters: vec![ClassParamRow::EMPTY; l.class_parameters],
            subnet_parameters: vec![SubnetParamRow::EMPTY; l.subnet_parameters],
        };
        change(&mut arenas);
        settings.clone().build_in(Time(0), arenas).err()
    };
    let wrong = |table, length, needed| {
        Some(BuildError::TableLength {
            table,
            length,
            needed,
        })
    };
    assert_eq!(build(|_| ()), None);
    let bindings = build(|arenas| arenas.bindings.clear());
    assert_eq!(bindings, wrong(Table::Bindings, 0, 2));
    let offers = build(|arenas| arenas.offers.push(Offer::EMPTY));
    assert_eq!(offers, wrong(Table::Offers, 3, 2));
    let declined = build(|arenas| arenas.declined.clear());
    assert_eq!(declined, wrong(Table::Declined, 0, 12));
    let places = build(|arenas| arenas.places.clear());
    assert_eq!(places, wrong(Table::Places, 0, 13));
    let joined = build(|arenas| arenas.joined.clear());
    assert_eq!(joined, wrong(Table::Joined, 0, l.joined));
    let pools = build(|arenas| arenas.pools.clear());
    assert_eq!(pools, wrong(Table::Pools, 0, 1));
    let values = build(|arenas| arenas.values.clear());
    assert_eq!(values, wrong(Table::Values, 0, value.len()));
    let parameters = build(|arenas| arenas.parameters.clear());
    assert_eq!(parameters, wrong(Table::Parameters, 0, 1));
    let clients = build(|arenas| arenas.client_parameters.push(ClientParamRow::EMPTY));
    assert_eq!(clients, wrong(Table::ClientParameters, 1, 0));
    let classes = build(|arenas| arenas.class_parameters.push(ClassParamRow::EMPTY));
    assert_eq!(classes, wrong(Table::ClassParameters, 1, 0));
    let subnets = build(|arenas| arenas.subnet_parameters.push(SubnetParamRow::EMPTY));
    assert_eq!(subnets, wrong(Table::SubnetParameters, 1, 0));
}

#[test]
fn more_than_the_machine_has_is_refused() {
    let large = |leases, declined| {
        let limits = Limits {
            leases,
            declined,
            ..LIMITS
        };
        refused(Server::builder(limits, &POOLS))
    };
    assert_eq!(large(usize::MAX, 0), Some(BuildError::Allocation));
    assert_eq!(large(1, usize::MAX), Some(BuildError::TooLarge));
}

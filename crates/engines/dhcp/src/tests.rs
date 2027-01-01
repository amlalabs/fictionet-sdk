//! Properties of the client: what each spec transition requires of its
//! outputs and state, checked on whole exchanges and on random schedules.

use super::values::valid;
use super::*;
use core::time;
use std::rc::Rc;
use std::vec::Vec;

mod builder;
mod ports;

#[derive(Clone, Debug)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// Entropy from a seed: a mixing function of the seed and the index.
struct Mix(u64);

fn mix(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

impl Entropy for Mix {
    fn word(&self, index: u64) -> u32 {
        mix(self.0 ^ index) as u32
    }
    fn bounded(&self, index: u64, upper: u64) -> u64 {
        mix(self.0.wrapping_add(index).wrapping_mul(3)) % (upper + 1)
    }
}

const HW: [u8; 6] = [2, 0, 0, 0, 0, 1];
const SERVER: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 1);
const ADDRESS: Ipv4Addr = Ipv4Addr::new(192, 0, 2, 10);

const LIMITS: Limits = Limits {
    offers: 4,
    outputs: 16,
};

fn config() -> Builder<'static> {
    Client::builder(Hardware::Ethernet(HW), LIMITS)
        .request_list(&[1, 3, 6, 51, 58])
        .message_bytes(1500)
        .defaults(&[
            Parameter {
                code: 23,
                value: Value::U8(64),
            },
            Parameter {
                code: 26,
                value: Value::U16(1500),
            },
        ])
}

type C = Client<Buf, Owned>;

fn client() -> C {
    config()
        .build(Time::ZERO)
        .expect("the test settings are good")
}

/// What `builder` refuses.
fn refused(builder: Builder<'_>) -> BuildError {
    match builder.build::<Buf>(Time::ZERO) {
        Ok(_) => panic!("a client was made"),
        Err(error) => error,
    }
}

/// The fallback parameters of `c`, whose explicit ones are `given`.
fn rows<'a>(c: &C, given: &[Parameter<'a>]) -> Vec<Parameter<'a>> {
    (0..)
        .map_while(|row| match c.fallback(row)? {
            Fallback::Given(at) => Some(given[at]),
            Fallback::Host(parameter) => Some(parameter),
        })
        .collect()
}

#[test]
fn the_fallback_is_the_defaults_then_the_host_defaults_they_lack() {
    // An explicit setting overrides the Host Requirements default (RFC 2131
    // section 3.5): "be a router" (19) on.
    let explicit = [
        Parameter {
            code: 23,
            value: Value::U8(64),
        },
        Parameter {
            code: 19,
            value: Value::Flag(true),
        },
    ];
    let c = config().defaults(&explicit).build(Time::ZERO).unwrap();
    let fallback = rows(&c, &explicit);
    let codes: Vec<u8> = fallback.iter().map(|p| p.code).collect();
    assert!(codes.starts_with(&[23, 19]));
    for code in CATALOG {
        let rows: Vec<&Parameter> = fallback.iter().filter(|p| p.code == code).collect();
        assert_eq!(rows.len(), 1, "code {code}");
    }
    let router = fallback.iter().find(|p| p.code == 19);
    assert!(matches!(
        router,
        Some(Parameter {
            value: Value::Flag(true),
            ..
        })
    ));
    // Without router discovery, options 31 and 32 have no default.
    let quiet = HostContext {
        router_discovery: false,
        ..HostContext::STANDARD
    };
    let quiet = config()
        .defaults(&explicit)
        .host(quiet)
        .build(Time::ZERO)
        .unwrap();
    assert!(
        rows(&quiet, &explicit)
            .iter()
            .all(|p| (p.code != 31) & (p.code != 32))
    );
}

/// A server message: header fields, then options as (code, value).
fn server_message(kind: u8, xid: u32, yiaddr: u32, options: &[(u8, &[u8])]) -> Received<Buf> {
    let bytes = message_bytes(2, kind, xid, yiaddr, options);
    match Received::new(Buf(Rc::from(bytes))) {
        Some(m) => m,
        None => panic!("the test message is not deliverable"),
    }
}

/// The octets of a message with 'op' `op`, then options as (code, value).
fn message_bytes(op: u8, kind: u8, xid: u32, yiaddr: u32, options: &[(u8, &[u8])]) -> Vec<u8> {
    let mut chaddr = [0u8; 16];
    chaddr[..6].copy_from_slice(&HW);
    let fixed = dhcp::Fixed {
        header: dhcp::Header {
            op,
            htype: 1,
            hlen: 6,
            hops: 0,
            xid,
            secs: 0,
            flags: 0,
            ciaddr: 0,
            yiaddr,
            siaddr: 0,
            giaddr: 0,
        },
        chaddr,
        overload: dhcp::Overload::None,
    };
    let mut bytes = std::vec![0u8; 1500];
    let mut w = dhcp::Writer::start(&fixed, &[], &[], &mut bytes).expect("message start");
    w.option(53, &[kind], &mut bytes).expect("msg type");
    for (code, value) in options {
        w.option(*code, value, &mut bytes).expect("option");
    }
    let len = w.finish(0, &mut bytes).expect("message finish");
    bytes.truncate(len);
    bytes
}

fn lease_options(lease: u32) -> Vec<(u8, Vec<u8>)> {
    std::vec![
        (54, SERVER.octets().to_vec()),
        (51, lease.to_be_bytes().to_vec()),
        (1, std::vec![255, 255, 255, 0]),
        (3, std::vec![192, 0, 2, 1]),
    ]
}

fn message(kind: u8, xid: u32, options: &[(u8, Vec<u8>)]) -> Received<Buf> {
    let borrowed: Vec<(u8, &[u8])> = options.iter().map(|(c, v)| (*c, v.as_slice())).collect();
    server_message(kind, xid, ADDRESS.to_bits(), &borrowed)
}

fn drain_all(c: &mut C, e: &Mix) -> Vec<Output<Buf>> {
    let mut out = Vec::new();
    while let Some(o) = c.give(e) {
        out.push(o);
    }
    out
}

fn sends(outputs: &[Output<Buf>]) -> Vec<Send> {
    outputs
        .iter()
        .filter_map(|o| match o {
            Output::Send(s) => Some(*s),
            _ => None,
        })
        .collect()
}

/// After every public call no timer is due, unless the due timer waits
/// for output room (`ClientPump` ends only in `done` or `full`).
fn pump_final(c: &C) -> bool {
    match c.timer() {
        None => true,
        Some(Timer::Expire | Timer::CandidateExpire | Timer::Rebind | Timer::Renew) => false,
        Some(_) => !c.output_room(),
    }
}

/// Boot, discover, take the offer, request, acknowledge and check: the
/// client ends bound to `ADDRESS` with a lease of `lease` seconds.
fn bind(c: &mut C, e: &Mix, lease: u32) -> Vec<Output<Buf>> {
    assert_eq!(
        c.take_above(e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), e));
    let discover = sends(&drain_all(c, e));
    assert_eq!(discover.len(), 1);
    assert_eq!(discover[0].kind, SendType::Discover);
    let xid = discover[0].xid;
    assert!(
        c.take_below(c.now(), e, message(2, xid, &lease_options(lease)))
            .is_ok()
    );
    let request = sends(&drain_all(c, e));
    assert_eq!(request.len(), 1);
    assert_eq!(request[0].kind, SendType::Request);
    assert_eq!(request[0].server_id, Some(SERVER));
    assert_eq!(request[0].requested_ip, Some(ADDRESS));
    assert!(
        c.take_below(c.now(), e, message(5, xid, &lease_options(lease)))
            .is_ok()
    );
    let check = drain_all(c, e);
    assert!(matches!(check[..], [Output::CheckAddress(a)] if a == ADDRESS));
    assert_eq!(
        c.take_above(e, Application::Probe(ADDRESS, ProbeResult::Clear)),
        Answer::Consumed
    );
    drain_all(c, e)
}

#[test]
fn a_full_exchange_binds_and_announces_the_offered_address() {
    let e = Mix(7);
    let mut c = client();
    let outputs = bind(&mut c, &e, 3600);
    assert_eq!(c.phase(), Phase::Bound);
    assert_eq!(c.address(), Some(ADDRESS));
    assert!(
        matches!(outputs[0], Output::Notice(Notice::Initialized(ref cfg)) if cfg.address == ADDRESS)
    );
    assert!(matches!(outputs[1], Output::AnnounceAddress(a) if a == ADDRESS));
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    // RFC 2131 section 4.4.5: T1 before T2 before expiry.
    assert!(lt_t(l.t1, l.t2) && lt_t(l.t2, l.expires));
    // The subnet broadcast address is derived from the mask (RFC 1122 3.3.6).
    assert_eq!(
        l.configuration.broadcast,
        Some(Ipv4Addr::new(192, 0, 2, 255))
    );
    // The message's router covers no fallback; both fallbacks stay.
    assert!(!l.configuration.covered.has(23) && !l.configuration.covered.has(26));
    assert!(!l.configuration.vendor);
    assert!(pump_final(&c));
}

#[test]
fn renewal_rebinding_and_expiry_follow_the_lease() {
    let e = Mix(11);
    let mut c = client();
    bind(&mut c, &e, 1000);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    let (t1, t2, ends) = (l.t1.unwrap(), l.t2.unwrap(), l.expires.unwrap());
    assert!(c.step(Time::from_millis(t1), &e));
    let renew = sends(&drain_all(&mut c, &e));
    assert_eq!(c.phase(), Phase::Renewing);
    assert_eq!(renew.len(), 1);
    // RFC 2131 section 4.4.5: RENEWING is unicast to the server from the address.
    assert_eq!((renew[0].destination, renew[0].ciaddr), (SERVER, ADDRESS));
    assert!(c.step(Time::from_millis(t2), &e));
    let rebind = sends(&drain_all(&mut c, &e));
    assert_eq!(c.phase(), Phase::Rebinding);
    assert!(
        rebind
            .iter()
            .all(|s| s.destination == Ipv4Addr::BROADCAST && s.link_broadcast)
    );
    assert!(c.step(Time::from_millis(ends), &e));
    let last = drain_all(&mut c, &e);
    assert!(
        last.iter()
            .any(|o| matches!(o, Output::Notice(Notice::StopAddress(a)) if *a == ADDRESS))
    );
    assert_eq!(c.address(), None);
    assert_eq!(c.phase(), Phase::Init);
    assert!(pump_final(&c));
}

/// A scheduler that only advances to the advertised wake moment, draining
/// every output, takes a bound client through RENEWING, REBINDING and
/// expiry: each advertised moment is after the clock (RFC 2131 section
/// 4.4.5), and a timer acts at each one.
#[test]
fn wake_alone_drives_renewal_rebinding_and_expiry() {
    let e = Mix(13);
    let mut c = client();
    bind(&mut c, &e, 1000);
    let mut phases = std::vec![c.phase()];
    let mut stopped = false;
    let mut steps = 0;
    while !stopped {
        steps += 1;
        assert!(steps < 100, "the lease never ended: {phases:?}");
        let Some(w) = c.wake() else {
            panic!("a client with a lease has a deadline")
        };
        assert!(
            w > c.now(),
            "the wake moment {w:?} is not after {:?}",
            c.now()
        );
        let queued = c.queued();
        assert!(c.step(w, &e));
        assert!(
            c.queued() > queued,
            "no timer acted at the wake moment {w:?}"
        );
        for o in drain_all(&mut c, &e) {
            if matches!(o, Output::Notice(Notice::StopAddress(a)) if a == ADDRESS) {
                stopped = true;
            }
        }
        phases.push(c.phase());
    }
    assert!(phases.contains(&Phase::Renewing));
    assert!(phases.contains(&Phase::Rebinding));
    assert_eq!(c.phase(), Phase::Init);
    assert_eq!(pair(c.addresses()), (None, None));
}

/// RFC 2131 section 4.4.6: the released address stays usable while its
/// DHCPRELEASE is queued, and not after it is drained or the lease ends.
/// The bound and the releasing address.
fn pair(a: Addresses) -> (Option<Ipv4Addr>, Option<Ipv4Addr>) {
    (a.bound, a.releasing)
}

#[test]
fn a_released_address_stays_until_its_release_is_drained() {
    let e = Mix(17);
    let mut c = client();
    bind(&mut c, &e, 3600);
    assert_eq!(pair(c.addresses()), (Some(ADDRESS), None));
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Release)),
        Answer::Consumed
    );
    let releasing = (None, Some(ADDRESS));
    assert_eq!(pair(c.addresses()), releasing);
    let Some(Output::Send(s)) = c.give(&e) else {
        panic!("the release is the oldest output")
    };
    assert_eq!((s.kind, s.ciaddr), (SendType::Release, ADDRESS));
    assert_eq!(pair(c.addresses()), (None, None));

    let mut c = client();
    bind(&mut c, &e, 1000);
    let Some(ends) = c.lease.as_ref().and_then(|l| l.expires) else {
        panic!("bound without an expiry")
    };
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Release)),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(ends - 1), &e));
    assert_eq!(pair(c.addresses()), releasing);
    assert!(c.step(Time::from_millis(c.now().as_millis() + 1), &e));
    assert_eq!(pair(c.addresses()), (None, None));
}

/// RFC 2131 section 3.1: a payload whose 'op' disagrees with its message
/// type decodes, but is not a message the engine takes.
#[test]
fn a_reply_type_with_a_request_op_is_not_received() {
    let offer = lease_options(60);
    let borrowed: Vec<(u8, &[u8])> = offer.iter().map(|(c, v)| (*c, v.as_slice())).collect();
    let request_op = message_bytes(1, 2, 7, ADDRESS.to_bits(), &borrowed);
    assert!(dhcp::decode(&request_op).is_ok());
    assert!(Received::new(Buf(Rc::from(request_op))).is_none());
    let reply_op = message_bytes(2, 2, 7, ADDRESS.to_bits(), &borrowed);
    assert!(Received::new(Buf(Rc::from(reply_op))).is_some());
    let discover_reply = message_bytes(2, 1, 7, ADDRESS.to_bits(), &borrowed);
    assert!(Received::new(Buf(Rc::from(discover_reply))).is_none());
}

#[test]
fn replies_for_another_transaction_or_client_change_nothing() {
    let e = Mix(3);
    let mut c = client();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let xid = sends(&drain_all(&mut c, &e))[0].xid;
    let wrong_xid = message(2, xid ^ 1, &lease_options(60));
    assert!(c.take_below(c.now(), &e, wrong_xid).is_ok());
    let mut other = lease_options(60);
    // RFC 6842 section 3: an identifier that is not ours is discarded.
    other.push((61, std::vec![1, 9, 9, 9, 9, 9, 9]));
    assert!(c.take_below(c.now(), &e, message(2, xid, &other)).is_ok());
    assert_eq!(c.offer_count, 0);
    assert_eq!(c.queued(), 0);
    assert_eq!(c.phase(), Phase::Selecting);
}

#[test]
fn a_conflict_declines_and_waits_ten_seconds() {
    let e = Mix(5);
    let mut c = client();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let xid = sends(&drain_all(&mut c, &e))[0].xid;
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(5, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    let now = c.now;
    assert_eq!(
        c.take_above(&e, Application::Probe(ADDRESS, ProbeResult::InUse)),
        Answer::Consumed
    );
    let decline = sends(&drain_all(&mut c, &e));
    assert_eq!(decline.len(), 1);
    assert_eq!(decline[0].kind, SendType::Decline);
    assert_eq!(decline[0].requested_ip, Some(ADDRESS));
    assert_eq!(decline[0].server_id, Some(SERVER));
    assert_eq!(c.phase(), Phase::Init);
    // RFC 2131 section 3.1 step 5: at least ten seconds before restarting.
    assert!(c.next_at.unwrap() >= now + 10_000);
}

#[test]
fn a_nak_while_requesting_restarts_discovery() {
    let e = Mix(9);
    let mut c = client();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let xid = sends(&drain_all(&mut c, &e))[0].xid;
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert!(
        c.take_below(
            c.now(),
            &e,
            message(6, xid, &[(54, SERVER.octets().to_vec())])
        )
        .is_ok()
    );
    assert_eq!(c.phase(), Phase::Init);
    assert!(c.chosen.is_none() && c.candidate.is_none() && c.offer_count == 0);
}

#[test]
fn inform_before_discover_omits_lease_time_codes() {
    let e = Mix(13);
    let mut c = client();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Inform(ADDRESS))),
        Answer::Consumed
    );
    let inform = sends(&drain_all(&mut c, &e));
    assert_eq!(inform.len(), 1);
    assert_eq!(inform[0].kind, SendType::Inform);
    assert_eq!(inform[0].prl, Prl::Filtered);
    // The encoded request list leaves the lease time codes out.
    let mut out = [0u8; 576];
    let n = c.encode(&inform[0], &mut out).unwrap();
    let m = dhcp::decode(&out[..n]).unwrap();
    let mut joined = [0u8; 576];
    let dhcp::Value::Held(k) = dhcp::option(&out[..n], m.overload, 55, &mut joined) else {
        panic!("the INFORM carries a request list")
    };
    assert_eq!(&joined[..k], &[1, 3, 6]);
    // An unanswered INFORM ends with defaults after a minute (RFC 2131 4.4.3).
    assert!(c.step(Time::from_millis(c.now().as_millis() + 60_000), &e));
    let last = drain_all(&mut c, &e);
    assert!(last.iter().any(|o| matches!(
        o,
        Output::Notice(Notice::DefaultsForInform(cfg)) if cfg.address == ADDRESS
    )));
    assert_eq!(c.phase(), Phase::Informed);
}

#[test]
fn values_follow_the_option_rules() {
    assert!(valid(1, &[255, 255, 255, 0]) && !valid(1, &[255, 255, 255]));
    assert!(valid(19, &[1]) && !valid(19, &[2]));
    assert!(valid(26, &[5, 220]) && !valid(26, &[0, 67]));
    assert!(valid(12, b"host-1.example\0\0") && !valid(12, b"a_b"));
    assert!(!valid(33, &[0, 0, 0, 0, 10, 0, 0, 1]) && valid(33, &[10, 0, 0, 0, 10, 0, 0, 1]));
    assert!(valid(25, &[0, 68, 1, 0]) && !valid(25, &[1, 0, 0, 68]));
    assert!(valid(47, b"scope.example") && !valid(47, b"a..b"));
    assert!(!valid(54, &[1, 2, 3, 4]) && !valid(0, &[]) && !valid(255, &[]));
    assert!(valid(200, &[]) && !valid(100, &[1]));
}

/// Random schedules: the queue never passes its bound, the offer table
/// never passes its bound, every call ends with the pump done or full,
/// and an expired lease is never in use.
#[test]
fn random_schedules_keep_the_bounds() {
    for seed in 0..200u64 {
        let e = Mix(seed);
        let mut c = client();
        let mut xid = 0u32;
        let mut state = mix(seed);
        for _ in 0..300 {
            state = mix(state);
            match state % 9 {
                0 => {
                    let _ = c.take_above(&e, Application::Command(Command::Boot(None)));
                }
                1 | 2 => {
                    assert!(c.step(
                        Time::from_millis(c.now().as_millis() + mix(state) % 40_000),
                        &e
                    ));
                }
                3 => {
                    let kind = [2u8, 5, 6][(state / 9 % 3) as usize];
                    let lease = (mix(state) % 200) as u32 + 1;
                    let _ = c.take_below(c.now(), &e, message(kind, xid, &lease_options(lease)));
                }
                4 => {
                    let result = if state % 2 == 0 {
                        ProbeResult::Clear
                    } else {
                        ProbeResult::InUse
                    };
                    let _ = c.take_above(&e, Application::Probe(ADDRESS, result));
                }
                5 => {
                    let _ = c.take_above(&e, Application::Command(Command::RenewEarly));
                }
                6 => {
                    if let Some(Output::Send(s)) = c.give(&e) {
                        xid = s.xid;
                    }
                }
                7 => {
                    let _ = c.take_above(&e, Application::Command(Command::Release));
                }
                _ => {
                    let _ = c.take_above(&e, Application::Command(Command::NetworkChanged));
                }
            }
            assert!(c.queued() <= 16);
            assert!(c.offer_count <= 4);
            assert!(pump_final(&c), "seed {seed}");
            if let Some(l) = &c.lease {
                assert!(!reached(c.now, l.expires), "seed {seed}");
            }
        }
    }
}

#[test]
fn a_hardware_client_identifier_is_the_type_then_the_address() {
    // RFC 2132 section 9.14: "it MAY consist of a hardware type and
    // hardware address".
    let e = Mix(21);
    let mut c: C = config()
        .client_id(ClientId::Hardware)
        .build(Time::ZERO)
        .unwrap();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let discover = sends(&drain_all(&mut c, &e))[0];
    let mut out = [0u8; 576];
    let n = c.encode(&discover, &mut out).unwrap();
    let m = dhcp::decode(&out[..n]).unwrap();
    let mut id = [0u8; 576];
    let dhcp::Value::Held(k) = dhcp::option(&out[..n], m.overload, 61, &mut id) else {
        panic!("the DISCOVER carries a client identifier")
    };
    assert_eq!(&id[..k], &[1, 2, 0, 0, 0, 0, 1]);
    // An offer echoing another identifier is not for this client (RFC 6842
    // section 3); one echoing this client's is.
    let mut other = lease_options(600);
    other.push((61, std::vec![1, 2, 0, 0, 0, 0, 2]));
    assert!(
        c.take_below(c.now(), &e, message(2, discover.xid, &other))
            .is_ok()
    );
    assert!(sends(&drain_all(&mut c, &e)).is_empty());
    let mut ours = lease_options(600);
    ours.push((61, std::vec![1, 2, 0, 0, 0, 0, 1]));
    assert!(
        c.take_below(c.now(), &e, message(2, discover.xid, &ours))
            .is_ok()
    );
    let request = sends(&drain_all(&mut c, &e));
    assert_eq!(request.len(), 1);
    assert_eq!(request[0].kind, SendType::Request);
}

/// Boot, discover, offer and request, then the ACK with `options`: what
/// the client did with it.
fn ack_with(c: &mut C, e: &Mix, options: &[(u8, Vec<u8>)]) -> Vec<Output<Buf>> {
    assert_eq!(
        c.take_above(e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), e));
    let discover = sends(&drain_all(c, e));
    let xid = discover[0].xid;
    assert!(
        c.take_below(c.now(), e, message(2, xid, &lease_options(1000)))
            .is_ok()
    );
    let request = sends(&drain_all(c, e));
    assert_eq!(request[0].kind, SendType::Request);
    assert!(c.take_below(c.now(), e, message(5, xid, options)).is_ok());
    let mut out = drain_all(c, e);
    if c.phase() == Phase::Requesting
        && matches!(out[..], [Output::CheckAddress(a)] if a == ADDRESS)
    {
        assert_eq!(
            c.take_above(e, Application::Probe(ADDRESS, ProbeResult::Clear)),
            Answer::Consumed
        );
        out = drain_all(c, e);
    }
    out
}

/// `lease_options(lease)` with T1 (option 58) and T2 (option 59), when given.
fn timed_options(lease: u32, t1: Option<u32>, t2: Option<u32>) -> Vec<(u8, Vec<u8>)> {
    let mut options = lease_options(lease);
    if let Some(t) = t1 {
        options.push((58, t.to_be_bytes().to_vec()));
    }
    if let Some(t) = t2 {
        options.push((59, t.to_be_bytes().to_vec()));
    }
    options
}

/// RFC 2131 section 4.4.5: "T1 MUST be earlier than T2, which, in turn,
/// MUST be earlier than the time at which the client's lease will expire",
/// and "T1 defaults to (0.5 * duration_of_lease). T2 defaults to (0.875 *
/// duration_of_lease)". An ACK whose T1 and T2 are out of order is taken:
/// the client keeps the lease and uses the default for each timer that is
/// out of order, so its own T1 and T2 are in order and never past the
/// lease.
#[test]
fn an_ack_with_t1_and_t2_out_of_order_is_taken_with_the_defaults() {
    // T1 after T2: T2 stands, T1 is the default.
    let e = Mix(21);
    let mut c = client();
    ack_with(&mut c, &e, &timed_options(1000, Some(900), Some(800)));
    assert_eq!(c.phase(), Phase::Bound);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    assert_eq!(l.t1, Some(l.origin + 500_000));
    assert_eq!(l.t2, Some(l.origin + 800_000));
    assert_eq!(l.expires, Some(l.origin + 1_000_000));
    // T2 past the lease: T2 is the default, T1 stands.
    let mut c = client();
    ack_with(&mut c, &e, &timed_options(1000, Some(300), Some(1200)));
    assert_eq!(c.phase(), Phase::Bound);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    assert_eq!(l.t1, Some(l.origin + 300_000));
    assert_eq!(l.t2, Some(l.origin + 875_000));
    // Both past the lease: both are the defaults (the default T1 fuzzed
    // only when option 58 is absent, so here exactly).
    let mut c = client();
    ack_with(&mut c, &e, &timed_options(1000, Some(2000), Some(3000)));
    assert_eq!(c.phase(), Phase::Bound);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    assert_eq!(l.t1, Some(l.origin + 500_000));
    assert_eq!(l.t2, Some(l.origin + 875_000));
    // T2 before the default T1, with no T1: both are the defaults.
    let mut c = client();
    ack_with(&mut c, &e, &timed_options(1000, None, Some(100)));
    assert_eq!(c.phase(), Phase::Bound);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    assert!(lt_t(l.t1, l.t2) && lt_t(l.t2, l.expires));
    assert_eq!(l.t2, Some(l.origin + 875_000));
}

/// Whatever T1 and T2 the server sends, the client's T1 and T2 are in
/// order and never past the lease's expiry.
#[test]
fn timers_after_the_fallback_never_pass_the_lease() {
    let values = [
        None,
        Some(0),
        Some(1),
        Some(499),
        Some(500),
        Some(999),
        Some(1000),
        Some(5000),
    ];
    for (k, t1) in values.iter().enumerate() {
        for (j, t2) in values.iter().enumerate() {
            let e = Mix(100 + (k * values.len() + j) as u64);
            let mut c = client();
            ack_with(&mut c, &e, &timed_options(1000, *t1, *t2));
            // A T1 of zero is due at once: the client is renewing.
            assert!(
                matches!(c.phase(), Phase::Bound | Phase::Renewing),
                "T1 {t1:?} T2 {t2:?}"
            );
            let Some(l) = &c.lease else {
                panic!("bound without a lease")
            };
            assert!(lt_t(l.t1, l.t2), "T1 {t1:?} T2 {t2:?}");
            assert!(lt_t(l.t2, l.expires), "T1 {t1:?} T2 {t2:?}");
        }
    }
}

/// With no minimum lease, a lease of zero seconds is taken and has
/// expired at once: the client goes back to INIT and discovers again (RFC
/// 2131 section 4.4.5).
#[test]
fn a_zero_lease_expires_at_once_with_no_minimum() {
    let e = Mix(23);
    let mut c = config()
        .bound_lease_least(time::Duration::ZERO)
        .build(Time::ZERO)
        .unwrap();
    let out = ack_with(&mut c, &e, &timed_options(0, None, None));
    assert!(
        !out.iter()
            .any(|o| matches!(o, Output::Notice(Notice::Initialized(_))))
    );
    assert!(matches!(c.phase(), Phase::Init | Phase::Selecting));
    assert!(c.lease.is_none());
}

/// With the default minimum, a lease of zero seconds is raised to 20 and
/// bound (dhcpcd `dhcp_bind`, `DHCP_MIN_LEASE`).
#[test]
fn a_zero_lease_is_raised_to_the_minimum() {
    let e = Mix(23);
    let mut c = client();
    let out = ack_with(&mut c, &e, &timed_options(0, None, None));
    assert!(
        out.iter()
            .any(|o| matches!(o, Output::Notice(Notice::Initialized(_))))
    );
    assert_eq!(c.phase(), Phase::Bound);
    let Some(l) = &c.lease else {
        panic!("bound without a lease")
    };
    assert_eq!(l.expires, Some(l.origin + 20_000));
}

/// Boot and run to the first DHCPDISCOVER: its 'xid' and the moment it
/// was sent.
fn discover(c: &mut C, e: &Mix) -> (u32, u64) {
    assert_eq!(
        c.take_above(e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), e));
    let sent = sends(&drain_all(c, e));
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].kind, SendType::Discover);
    (sent[0].xid, c.now)
}

/// A server message for `yiaddr` with the lease options of `lease`
/// seconds.
fn lease_message(kind: u8, xid: u32, yiaddr: u32, lease: u32) -> Received<Buf> {
    let options = lease_options(lease);
    let borrowed: Vec<(u8, &[u8])> = options.iter().map(|(c, v)| (*c, v.as_slice())).collect();
    server_message(kind, xid, yiaddr, &borrowed)
}

/// RFC 2131 section 4.4.1: "If the 'xid' of an arriving DHCPOFFER message
/// does not match the 'xid' of the most recent DHCPDISCOVER message, the
/// DHCPOFFER message must be silently discarded." A DHCPDISCOVER with a new
/// 'xid' leaves no offer of the old one to select.
#[test]
fn a_discover_with_a_new_xid_drops_the_earlier_offers() {
    let e = Mix(29);
    let mut c = config()
        .collect_offers(time::Duration::from_mins(10))
        .new_identifier_on_retry(true)
        .build(Time::ZERO)
        .unwrap();
    let (xid, _) = discover(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    assert_eq!(c.offer_count, 1);
    let Some(at) = c.next_at else {
        panic!("a retransmission is scheduled")
    };
    assert!(c.step(Time::from_millis(at), &e));
    let again = sends(&drain_all(&mut c, &e));
    assert_eq!(again.len(), 1);
    assert_ne!(again[0].xid, xid);
    assert_eq!(c.offer_count, 0);
}

/// RFC 2131 section 4.1: "The client MUST adopt a retransmission strategy
/// that incorporates a randomized exponential backoff algorithm to
/// determine the delay between retransmissions." Offers the client does
/// not accept do not bring the next DHCPDISCOVER forward.
#[test]
fn unacceptable_offers_do_not_bring_the_retransmission_forward() {
    let e = Mix(31);
    let mut c = config()
        .collect_offers(time::Duration::from_secs(1))
        .lease_least(LeaseTime::Ends(time::Duration::from_secs(100_000)))
        .build(Time::ZERO)
        .unwrap();
    let (xid, _) = discover(&mut c, &e);
    let at = c.next_at;
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    assert!(c.step(Time::from_millis(c.now().as_millis() + 1000), &e));
    assert!(sends(&drain_all(&mut c, &e)).is_empty());
    assert_eq!(c.phase(), Phase::Selecting);
    assert_eq!(c.next_at, at);
}

/// RFC 2131 section 4.4.5 and Figure 5: BOUND moves to RENEWING at T1, and
/// only RENEWING moves to REBINDING, so a client that finds T2 already
/// past renews before it rebinds.
#[test]
fn a_bound_client_past_t2_renews_before_it_rebinds() {
    let e = Mix(37);
    let mut c = client();
    bind(&mut c, &e, 1000);
    let Some(t2) = c.lease.as_ref().and_then(|l| l.t2) else {
        panic!("bound without T2")
    };
    assert!(c.step(Time::from_millis(t2), &e));
    let sent = sends(&drain_all(&mut c, &e));
    assert_eq!(sent.len(), 2);
    assert_eq!((sent[0].destination, sent[0].ciaddr), (SERVER, ADDRESS));
    assert_eq!(sent[1].destination, Ipv4Addr::BROADCAST);
    assert_eq!(c.phase(), Phase::Rebinding);
}

/// RFC 2131 section 3.2 step 3: "If the client receives a DHCPNAK message,
/// it cannot reuse its remembered network address." Binding another
/// address later does not make the refused one reusable.
#[test]
fn a_refused_address_is_not_rebooted_later() {
    let e = Mix(41);
    let mut c = client();
    bind(&mut c, &e, 3600);
    let Some(refused) = c.lease.clone() else {
        panic!("bound without a lease")
    };
    assert_eq!(
        c.take_above(&e, Application::Command(Command::NetworkChanged)),
        Answer::Consumed
    );
    let reboot = sends(&drain_all(&mut c, &e));
    assert_eq!(c.phase(), Phase::Rebooting);
    let nak = message(6, reboot[0].xid, &[(54, SERVER.octets().to_vec())]);
    assert!(c.take_below(c.now(), &e, nak).is_ok());
    assert_eq!(c.phase(), Phase::Init);
    let other = Ipv4Addr::new(192, 0, 2, 11);
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let xid = sends(&drain_all(&mut c, &e))[0].xid;
    assert!(
        c.take_below(c.now(), &e, lease_message(2, xid, other.to_bits(), 3600))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, lease_message(5, xid, other.to_bits(), 3600))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert_eq!(
        c.take_above(&e, Application::Probe(other, ProbeResult::Clear)),
        Answer::Consumed
    );
    assert_eq!(c.address(), Some(other));
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Release)),
        Answer::Consumed
    );
    drain_all(&mut c, &e);
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(Some(refused)))),
        Answer::Consumed
    );
    drain_all(&mut c, &e);
    assert_ne!(c.phase(), Phase::Rebooting);
}

/// RFC 2131 section 4.1: "a client may choose a different, random initial
/// 'xid' each time the client is rebooted, and subsequently use sequential
/// 'xid's until the next reboot." A restart draws a new initial 'xid'.
#[test]
fn a_restart_draws_a_new_initial_xid() {
    let e = Mix(43);
    let mut c = config()
        .sequential_identifiers(true)
        .build(Time::ZERO)
        .unwrap();
    let (xid, _) = discover(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    let nak = message(6, xid, &[(54, SERVER.octets().to_vec())]);
    assert!(c.take_below(c.now(), &e, nak).is_ok());
    assert_eq!(c.phase(), Phase::Init);
    assert!(c.step(Time::from_millis(c.now().as_millis() + 10_000), &e));
    let again = sends(&drain_all(&mut c, &e));
    assert_eq!(again[0].kind, SendType::Discover);
    assert_ne!(again[0].xid, xid.wrapping_add(1));
}

/// RFC 2131 section 4.4.1, Table 5: the 'xid' of a DHCPDECLINE and of a
/// DHCPRELEASE is "selected by client", not the 'xid' of the exchange it
/// ends.
#[test]
fn decline_and_release_select_their_own_xid() {
    let e = Mix(47);
    let mut c = client();
    let (xid, _) = discover(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(5, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    assert_eq!(
        c.take_above(&e, Application::Probe(ADDRESS, ProbeResult::InUse)),
        Answer::Consumed
    );
    let decline = sends(&drain_all(&mut c, &e));
    assert_eq!(decline[0].kind, SendType::Decline);
    assert_ne!(decline[0].xid, xid);
    let mut c = client();
    bind(&mut c, &e, 3600);
    let exchange = c.xid;
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Release)),
        Answer::Consumed
    );
    let release = sends(&drain_all(&mut c, &e));
    assert_eq!(release[0].kind, SendType::Release);
    assert_ne!(release[0].xid, exchange);
}

/// RFC 2131 section 4.4.5: "T1 MUST be earlier than T2, which, in turn,
/// MUST be earlier than the time at which the client's lease will
/// expire." A saved lease whose times are out of order is not rebooted.
#[test]
fn a_saved_lease_with_unordered_times_is_not_rebooted() {
    let e = Mix(53);
    let mut c = client();
    bind(&mut c, &e, 3600);
    let Some(mut saved) = c.lease.clone() else {
        panic!("bound without a lease")
    };
    saved.t1 = saved.t2;
    let mut c = client();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(Some(saved)))),
        Answer::Consumed
    );
    drain_all(&mut c, &e);
    assert_ne!(c.phase(), Phase::Rebooting);
    assert!(c.remembered.is_none());
}

/// RFC 2131 section 4.1: the client "MUST use the IP address provided in
/// the 'server identifier' option for any unicast requests". A saved lease
/// whose server is not a host address could only be renewed by unicast to
/// an address no host has, so it is not rebooted.
#[test]
fn a_saved_lease_from_no_host_is_not_rebooted() {
    let e = Mix(54);
    for server in [Ipv4Addr::BROADCAST, Ipv4Addr::UNSPECIFIED] {
        let mut c = client();
        bind(&mut c, &e, 3600);
        let Some(mut saved) = c.lease.clone() else {
            panic!("bound without a lease")
        };
        saved.server = server;
        let mut c = client();
        assert_eq!(
            c.take_above(&e, Application::Command(Command::Boot(Some(saved)))),
            Answer::Consumed
        );
        drain_all(&mut c, &e);
        assert_ne!(c.phase(), Phase::Rebooting);
        assert!(c.remembered.is_none());
    }
}

/// RFC 2131 section 4.4.4: "If the client receives no response to DHCP
/// messages sent to the IP address of a known DHCP server, the DHCP client
/// reverts to using the IP broadcast address." A request gives up only
/// after a broadcast.
#[test]
fn a_request_gives_up_only_after_a_broadcast() {
    let e = Mix(59);
    let mut c = config()
        .known_server(SERVER)
        .request_attempts(1)
        .build(Time::ZERO)
        .unwrap();
    let (xid, _) = discover(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    let request = sends(&drain_all(&mut c, &e));
    assert_eq!(request[0].destination, SERVER);
    let Some(at) = c.next_at else {
        panic!("a retransmission is scheduled")
    };
    assert!(c.step(Time::from_millis(at), &e));
    let again = sends(&drain_all(&mut c, &e));
    assert_eq!(again.len(), 1);
    assert_eq!(again[0].destination, Ipv4Addr::BROADCAST);
    assert_eq!(c.phase(), Phase::Requesting);
}

/// RFC 2131 section 4.1: "DHCP clients MUST use the IP address provided in
/// the 'server identifier' option for any unicast requests to the DHCP
/// server." A DHCPACK whose server identifier is not a host address names
/// no server the client could renew with.
#[test]
fn an_ack_whose_server_is_not_a_host_is_not_taken() {
    let e = Mix(61);
    let mut c = client();
    let (xid, _) = discover(&mut c, &e);
    assert!(
        c.take_below(c.now(), &e, message(2, xid, &lease_options(600)))
            .is_ok()
    );
    drain_all(&mut c, &e);
    let mut options = lease_options(600);
    options[0] = (54, Ipv4Addr::BROADCAST.octets().to_vec());
    assert!(c.take_below(c.now(), &e, message(5, xid, &options)).is_ok());
    assert!(drain_all(&mut c, &e).is_empty());
    assert!(c.candidate.is_none());
    assert_eq!(c.phase(), Phase::Requesting);
}

/// RFC 2131 section 4.1: the client gives up on a DHCPINFORM at a
/// retransmission moment of its backoff, never before one.
#[test]
fn an_inform_gives_up_at_a_retransmission_moment() {
    for seed in 0..64u64 {
        let e = Mix(seed);
        let mut c = client();
        assert_eq!(
            c.take_above(&e, Application::Command(Command::Inform(ADDRESS))),
            Answer::Consumed
        );
        drain_all(&mut c, &e);
        let mut steps = 0;
        while c.phase() == Phase::Informing {
            steps += 1;
            assert!(steps < 20, "seed {seed}");
            let Some(w) = c.wake() else {
                panic!("an INFORM exchange has a deadline")
            };
            let due = c.next_at;
            assert!(c.step(w, &e));
            drain_all(&mut c, &e);
            if c.phase() == Phase::Informed {
                assert!(due.is_some_and(|d| d <= c.now().as_millis()), "seed {seed}");
            }
        }
    }
}

#[test]
fn a_fork_keeps_the_pending_address_check() {
    let entropy = Mix(7);
    let mut original = client();
    let options = lease_options(3600);
    assert_eq!(
        original.take_above(&entropy, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(original.step(
        Time::from_millis(original.now().as_millis() + 10_000),
        &entropy
    ));
    let discover = sends(&drain_all(&mut original, &entropy));
    let xid = discover[0].xid;
    assert!(
        original
            .take_below(original.now(), &entropy, message(2, xid, &options))
            .is_ok()
    );
    let request = sends(&drain_all(&mut original, &entropy));
    assert_eq!(request[0].kind, SendType::Request);
    assert!(
        original
            .take_below(original.now(), &entropy, message(5, xid, &options))
            .is_ok()
    );
    let mut fork = original.clone();

    for client in [&mut original, &mut fork] {
        assert!(matches!(
            client.give(&entropy),
            Some(Output::CheckAddress(ADDRESS))
        ));
        assert_eq!(
            client.take_above(&entropy, Application::Probe(ADDRESS, ProbeResult::Clear)),
            Answer::Consumed
        );
        assert!(matches!(client.give(&entropy),
            Some(Output::Notice(Notice::Initialized(config))) if config.address == ADDRESS
        ));
        assert!(matches!(
            client.give(&entropy),
            Some(Output::AnnounceAddress(ADDRESS))
        ));
        assert!(client.give(&entropy).is_none());
        assert_eq!(client.address(), Some(ADDRESS));
    }
    assert_eq!(original.wake(), fork.wake());
}

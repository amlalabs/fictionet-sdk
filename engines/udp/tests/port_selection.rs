//! RFC 6056 port selection, with the Linux `ip_local_port_range.c` cases
//! that check it, and the demultiplexing RFC 768 and RFC 1122 4.1.3.5 ask
//! of a wildcard endpoint over both families.

mod support;

use fictionet_core::Source;
use fictionet_engine_udp::{Address, Binding, Command, IpOutput};
use support::*;

const HERE4: Address = v4(10, 0, 0, 1);
const THERE4: Address = v4(10, 0, 0, 2);
const HERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 1]);
const THERE6: Address = v6([0xfd00, 0, 0, 0, 0, 0, 0, 2]);

/// RFC 6056 3.3: "Ephemeral port selection algorithms SHOULD obfuscate the
/// selection of their ephemeral ports". Every algorithm the RFC gives
/// (3.3.1 to 3.3.5), and the traditional BSD one it starts from (2.2),
/// moves on after a selection: Algorithms 1 and 2 draw a fresh random
/// port, 3 and 4 count `next_ephemeral` up, 5 adds a random increment. So
/// a port freed and asked for again at once is not handed out every time;
/// under any of them, 32 cycles over a 16384-port range all landing on one
/// port has a chance below 2^-400.
///
/// The engine passes `offset` 0 and `next_ephemeral` 0 to
/// `Endpoints::bind_result` on every bind and drops the `next_ephemeral`
/// it gets back (`engines/udp/src/lib.rs`, `bind_result`), so every port-0
/// bind scans up from `ephemeral_low` and gets the lowest free port: the
/// same port every cycle, and `ephemeral_low` first on every host.
#[test]
#[ignore = "difftest finding 1, see udp-findings.md"]
fn a_freed_ephemeral_port_is_not_handed_out_again_every_time() {
    let mut udp = engine(Host::new(&[HERE4]));
    let mut ports = Vec::new();
    for _ in 0..32 {
        let b = bind(&mut udp, None, 0).expect("an ephemeral port");
        ports.push(b.port);
        assert!(command(&mut udp, Command::Unbind(b)).is_none());
    }
    assert!(
        ports.iter().any(|p| *p != ports[0]),
        "every cycle got port {}",
        ports[0]
    );
}

/// The ports a run of binds gets are all in the range and all different,
/// whichever algorithm picks them, and no two overlap (RFC 6056 3.2, and
/// 2.1: a port in use is not suitable). Named endpoints on two addresses
/// may share a port; a wildcard shares none.
#[test]
fn ephemeral_ports_are_in_range_and_distinct() {
    let mut c = config();
    c.ephemeral_low = 30000;
    c.ephemeral_high = 30063;
    let mut udp = engine_with(Host::new(&[HERE4, HERE6]), c);
    let mut taken: Vec<Binding> = Vec::new();
    // Fifteen of the engine's sixteen rows, in a range with room for each
    // whatever ports the others took.
    for i in 0..15 {
        let address = match i % 3 {
            0 => None,
            1 => Some(HERE4),
            _ => Some(HERE6),
        };
        let b = bind(&mut udp, address, 0).expect("a free port");
        assert!((30000..=30063).contains(&b.port));
        taken.push(b);
    }
    for (i, a) in taken.iter().enumerate() {
        for b in &taken[i + 1..] {
            assert!(!a.overlaps(b), "{a:?} and {b:?} overlap");
        }
    }
}

/// An endpoint bound with no address takes datagrams to any local address
/// of either family (RFC 768: a port is the receiving end; RFC 1122
/// 4.1.3.5 passes up which address it came to). Linux needs a dual-stack
/// socket for this (`IPV6_V6ONLY` off); the engine's wildcard is that.
#[test]
fn a_wildcard_endpoint_takes_both_families() {
    let mut udp = engine(Host::new(&[HERE4, HERE6]));
    let b = bind(&mut udp, None, 7).expect("a free port");
    for (from, to) in [(THERE4, HERE4), (THERE6, HERE6)] {
        arrive(
            &mut udp,
            datagram(from, to, build(&from, &to, (9, 7), b"echo")),
        );
        let r = received(&mut udp, &b).expect("delivered");
        assert!(r.source.same(&from) && r.specific_destination.same(&to));
        assert_eq!(data(&r), b"echo");
    }
    assert!(Source::<IpOutput<Vec<u8>>>::next(&mut udp).is_none());
}

/// An exact endpoint takes its address's datagrams ahead of a wildcard on
/// the same port when both may exist (RFC 768 demultiplexing by port, the
/// most specific match first, as every socket layer does). The engine
/// refuses the overlap at bind time, so the wildcard keeps the port and
/// the exact endpoint is refused: both choices meet RFC 768, and the
/// datagram reaches exactly one endpoint either way.
#[test]
fn a_datagram_reaches_exactly_one_endpoint() {
    let mut udp = engine(Host::new(&[HERE4, v4(10, 0, 0, 3)]));
    let wild = bind(&mut udp, None, 53).expect("a free port");
    let exact = bind(&mut udp, Some(HERE4), 53);
    arrive(
        &mut udp,
        datagram(THERE4, HERE4, build(&THERE4, &HERE4, (1000, 53), b"q")),
    );
    let mut takers = 0;
    let mut endpoints: Vec<Binding> = vec![wild];
    if let Ok(e) = exact {
        endpoints.push(e);
    }
    for e in &endpoints {
        while received(&mut udp, e).is_some() {
            takers += 1;
        }
    }
    assert_eq!(takers, 1);
}

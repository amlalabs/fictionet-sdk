//! smoltcp 0.14's UDP socket tests (`socket/udp.rs`), as scenarios through
//! the engine, each over IPv4 and IPv6 as smoltcp runs them under its two
//! feature sets. smoltcp's peek and truncated-slice tests have no
//! counterpart: the engine hands out the part of the datagram's own packet
//! that is its data, so nothing is copied or cut.

mod support;

use fictionet_core::{Down, FromIter, SM, Source, Time, Up};
use fictionet_engine_udp::{
    Address, BindRefusal, Command, DropReason, FromUdp, HostUp, IpRequest, SendOutcome, SendRefusal,
};
use support::*;

const LOCAL_PORT: u16 = 53;
const REMOTE_PORT: u16 = 49500;
const PAYLOAD: &[u8] = b"abcdef";

struct Family {
    local: Address,
    remote: Address,
    other: Address,
}

const fn families() -> [Family; 2] {
    [
        Family {
            local: v4(192, 168, 1, 1),
            remote: v4(192, 168, 1, 2),
            other: v4(192, 168, 1, 3),
        },
        Family {
            local: v6([0xfe80, 0, 0, 0, 0, 0, 0, 1]),
            remote: v6([0xfe80, 0, 0, 0, 0, 0, 0, 2]),
            other: v6([0xfe80, 0, 0, 0, 0, 0, 0, 3]),
        },
    ]
}

fn from_remote(f: &Family, to: Address, port: u16, payload: &[u8]) -> Datagram {
    datagram(
        f.remote,
        to,
        build(&f.remote, &to, (REMOTE_PORT, port), payload),
    )
}

/// smoltcp refuses `bind(0)`; the engine's port 0 asks for an ephemeral
/// port (RFC 6056 3.2), as a socket API's bind to port 0 does.
#[test]
fn bind_to_port_zero_gives_an_ephemeral_port() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let b = bind(&mut udp, None, 0).expect("an ephemeral port");
        assert!((config().ephemeral_low..=config().ephemeral_high).contains(&b.port));
        let c = bind(&mut udp, Some(f.local), 0).expect("an ephemeral port");
        assert_ne!(b.port, c.port, "a wildcard overlaps every address");
    }
}

#[test]
fn bind_twice_is_refused() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        assert!(bind(&mut udp, None, 1).is_ok());
        assert_eq!(bind(&mut udp, None, 1).err(), Some(BindRefusal::InUse));
        assert!(bind(&mut udp, Some(f.local), 2).is_ok());
        assert_eq!(
            bind(&mut udp, Some(f.local), 2).err(),
            Some(BindRefusal::InUse)
        );
        assert_eq!(bind(&mut udp, None, 2).err(), Some(BindRefusal::InUse));
        assert_eq!(
            bind(&mut udp, Some(f.other), 3).err(),
            Some(BindRefusal::NotLocal)
        );
    }
}

#[test]
fn a_send_needs_a_bound_endpoint() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let unbound = Binding {
            address: None,
            port: LOCAL_PORT,
            handle: bind(&mut engine(Host::new(&[f.local])), None, 1)
                .expect("a port")
                .handle,
        };
        assert_eq!(
            send(&mut udp, request(unbound, f.remote, REMOTE_PORT, PAYLOAD)),
            Err(SendRefusal::PortNotSenders)
        );
        assert!(next_out(&mut udp).is_none());
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        assert_eq!(
            send(&mut udp, request(b, f.remote, REMOTE_PORT, PAYLOAD)),
            Ok(f.local)
        );
    }
}

#[test]
fn send_with_a_named_source() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local, f.other]));
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        let mut s = request(b, f.remote, REMOTE_PORT, PAYLOAD);
        s.source = Some(f.other);
        assert_eq!(send(&mut udp, s), Ok(f.other));
        assert!(outgoing(&mut udp).source.same(&f.other));

        // A source this host does not have is refused (RFC 1122 4.1.3.6
        // and 3.2.1.3: a source "MUST be one of its own IP addresses").
        let mut s = request(b, f.remote, REMOTE_PORT, PAYLOAD);
        s.source = Some(f.remote);
        assert_eq!(send(&mut udp, s), Err(SendRefusal::SourceNotLocal));

        // A receive port on one address sends from it and from no other:
        // its port is not the sender's from another address.
        let named = bind(&mut udp, Some(f.local), LOCAL_PORT + 1).expect("a free port");
        let mut s = request(named, f.remote, REMOTE_PORT, PAYLOAD);
        s.source = Some(f.other);
        assert_eq!(send(&mut udp, s), Err(SendRefusal::PortNotSenders));
        assert!(next_out(&mut udp).is_none());
    }
}

/// smoltcp's one-packet transmit buffer refuses a second send until the
/// first is dispatched. The engine takes one command at a time: a second
/// waits, untaken, until IP has taken the first.
#[test]
fn send_dispatch() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let b = bind(&mut udp, Some(f.local), LOCAL_PORT).expect("a free port");
        assert!(next_out(&mut udp).is_none());
        assert_eq!(
            send(&mut udp, request(b, f.remote, REMOTE_PORT, PAYLOAD)),
            Ok(f.local)
        );
        let mut second = FromIter(std::iter::once(Down(Command::<Mem>::Send(request(
            b,
            f.remote,
            REMOTE_PORT,
            b"123456",
        )))));
        assert!(SM::<Down<Command<Mem>>>::step(&mut udp, Time(0), &mut second).is_none());
        let o = outgoing(&mut udp);
        assert!(o.source.same(&f.local) && o.destination.same(&f.remote));
        let bytes = wire(&o);
        assert_eq!(
            &bytes[..8],
            &build(&f.local, &f.remote, (LOCAL_PORT, REMOTE_PORT), PAYLOAD)[..8]
        );
        assert_eq!(&bytes[8..], PAYLOAD);
        assert!(SM::<Down<Command<Mem>>>::step(&mut udp, Time(0), &mut second).is_some());
        assert!(matches!(
            Source::<Up<HostUp<Mem>>>::next(&mut udp),
            Some(Up(FromUdp::Sent(SendOutcome::Sent { .. })))
        ));
        assert_eq!(&wire(&outgoing(&mut udp))[8..], b"123456");
    }
}

#[test]
fn receive_with_room_for_one() {
    for f in families() {
        let mut c = config();
        c.receive_buffer = 8 + PAYLOAD.len();
        let mut udp = engine_with(Host::new(&[f.local]), c);
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        assert!(received(&mut udp, &b).is_none());
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, PAYLOAD));
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, PAYLOAD));
        assert_eq!(udp.drops(DropReason::Full), 1);
        let r = received(&mut udp, &b).expect("delivered");
        assert_eq!(data(&r), PAYLOAD);
        assert!(r.source.same(&f.remote));
        assert_eq!(r.source_port, REMOTE_PORT);
        assert!(r.specific_destination.same(&f.local));
        assert_eq!(r.destination_port, LOCAL_PORT);
        assert!(received(&mut udp, &b).is_none());
        // The room is back once the datagram is read.
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, PAYLOAD));
        assert!(received(&mut udp, &b).is_some());
    }
}

/// RFC 1122 4.1.4: TTL (hop limit) goes to IP as the application set it.
/// smoltcp also panics on a hop limit of 0 (RFC 1122 3.2.1.7: "A host MUST
/// NOT send a datagram with a Time-to-Live (TTL) value of zero"); here that
/// refusal is IP's, which the IP engine makes in its send check.
#[test]
fn the_hop_limit_goes_to_ip_as_set() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let b = bind(&mut udp, Some(f.local), LOCAL_PORT).expect("a free port");
        for ttl in [None, Some(1), Some(0x2a), Some(255)] {
            let mut s = request(b, f.remote, REMOTE_PORT, PAYLOAD);
            s.ttl = ttl;
            assert!(send(&mut udp, s).is_ok());
            assert_eq!(outgoing(&mut udp).hop_limit, ttl);
        }
    }
}

#[test]
fn a_datagram_to_another_port_is_not_taken() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT + 1, PAYLOAD));
        assert!(received(&mut udp, &b).is_none());
        // RFC 1122 4.1.3.1: a port with no listener asks for Port
        // Unreachable.
        assert!(matches!(
            next_out(&mut udp),
            Some(IpRequest::<Mem>::PortUnreachable(p)) if p.datagram.datagram.source.same(&f.remote)
        ));
    }
}

#[test]
fn a_binding_to_one_address_takes_only_that_address() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local, f.other]));
        let port_bound = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        arrive(&mut udp, &from_remote(&f, f.other, LOCAL_PORT, PAYLOAD));
        assert!(received(&mut udp, &port_bound).is_some());

        let ip_bound = bind(&mut udp, Some(f.local), LOCAL_PORT + 1).expect("a free port");
        arrive(&mut udp, &from_remote(&f, f.other, LOCAL_PORT + 1, PAYLOAD));
        assert!(received(&mut udp, &ip_bound).is_none());
        assert!(matches!(
            next_out(&mut udp),
            Some(IpRequest::<Mem>::PortUnreachable(_))
        ));
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT + 1, PAYLOAD));
        assert!(received(&mut udp, &ip_bound).is_some());
    }
}

/// smoltcp's 64-octet transmit buffer refuses 65 octets. The engine keeps
/// no transmit buffer; its limit is IP's `MMS_S` (RFC 1122 3.3.3, 4.1.4),
/// which counts the UDP header.
#[test]
fn a_send_larger_than_mms_s_is_refused() {
    for f in families() {
        let mut host = Host::new(&[f.local]);
        host.mms_s = 8 + 64;
        let mut udp = engine(host);
        let b = bind(&mut udp, Some(f.local), LOCAL_PORT).expect("a free port");
        let too_large = [0x30u8; 65];
        assert_eq!(
            send(&mut udp, request(b, f.remote, REMOTE_PORT, &too_large)),
            Err(SendRefusal::DoesNotFit)
        );
        assert!(next_out(&mut udp).is_none());
        assert_eq!(
            send(
                &mut udp,
                request(b, f.remote, REMOTE_PORT, &too_large[..64])
            ),
            Ok(f.local)
        );
    }
}

#[test]
fn an_empty_datagram_is_delivered() {
    for f in families() {
        let mut c = config();
        c.receive_buffer = 8;
        let mut udp = engine_with(Host::new(&[f.local]), c);
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, &[]));
        let r = received(&mut udp, &b).expect("delivered");
        assert_eq!(data(&r), b"");
        assert_eq!(r.source_port, REMOTE_PORT);
    }
}

#[test]
fn closing_frees_the_endpoint_and_drops_what_it_held() {
    for f in families() {
        let mut udp = engine(Host::new(&[f.local]));
        let b = bind(&mut udp, None, LOCAL_PORT).expect("a free port");
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, PAYLOAD));
        unbind(&mut udp, b);
        assert!(
            received(&mut udp, &b).is_none(),
            "a closed port holds nothing"
        );
        assert_eq!(
            send(&mut udp, request(b, f.remote, REMOTE_PORT, PAYLOAD)),
            Err(SendRefusal::PortNotSenders)
        );
        arrive(&mut udp, &from_remote(&f, f.local, LOCAL_PORT, PAYLOAD));
        assert!(matches!(
            next_out(&mut udp),
            Some(IpRequest::<Mem>::PortUnreachable(_))
        ));
        let again = bind(&mut udp, None, LOCAL_PORT).expect("the port is free again");
        assert!(
            received(&mut udp, &again).is_none(),
            "nothing from before the close"
        );
    }
}

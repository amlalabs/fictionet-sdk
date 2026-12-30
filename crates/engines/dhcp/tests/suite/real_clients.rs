//! The messages that real clients sent, answered by our server.
//!
//! The exchanges are those of `support/captures.rs`: BusyBox udhcpc, ISC
//! dhclient and dhcpcd with four servers. Here our server takes the captured
//! server's place: the same address, and a pool of the one address the
//! captured server gave. So every message is delivered as captured, with
//! nothing patched, at the time it was captured. A second server identifier
//! in an exchange is a client that moved to another network: a new server.
//! The two exchanges in which no server answered are left out.

use std::net::Ipv4Addr;

use crate::support::captures::{EXCHANGES, Exchange, Message};
use fictionet_engine_dhcp::server::{
    Arenas, Authority, Binding, Config, Declined, LeaseRequests, Limits, Memory, Offer, Outcome,
    Place, Pool, REPLY_BYTES_MAX, Restored, Server, Unicast, VendorItems, layout,
};
use fictionet_engine_dhcp::{Codes, Duration, HostContext};
use fictionet_proto_dhcp::dhcp::{self, MessageType};

struct Vectors;

impl Memory for Vectors {
    type Bindings = Vec<Binding>;
    type Offers = Vec<Offer>;
    type Declined = Vec<Declined>;
    type Places = Vec<Place>;
    type Joined = Vec<u8>;
}

fn octets(message: &Message) -> Vec<u8> {
    (0..message.hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&message.hex[i..i + 2], 16).unwrap())
        .collect()
}

fn kind(bytes: &[u8]) -> MessageType {
    dhcp::decode(bytes).unwrap().kind
}

fn given(bytes: &[u8]) -> u32 {
    dhcp::decode(bytes).unwrap().header.yiaddr
}

/// The messages up to the first reply of each server, and on to the next
/// server's: one network each.
fn networks(exchange: &Exchange) -> Vec<(u32, Vec<&Message>)> {
    let mut networks: Vec<(u32, Vec<&Message>)> = Vec::new();
    let mut waiting = Vec::new();
    for message in exchange.messages {
        waiting.push(message);
        if message.from_client {
            continue;
        }
        match networks.last_mut() {
            Some((server, seen)) if *server == message.source => seen.append(&mut waiting),
            _ => networks.push((message.source, std::mem::take(&mut waiting))),
        }
    }
    if let Some((_, seen)) = networks.last_mut() {
        seen.append(&mut waiting);
    }
    networks
}

/// The reply to `request` in the capture, if the server sent one before the
/// client's next message.
fn captured_reply(seen: &[&Message], request: usize) -> Option<Vec<u8>> {
    let next = seen.get(request + 1)?;
    (!next.from_client).then(|| octets(next))
}

/// Delivers what the client sent on one network to a server there. `false`
/// when the client declined the address, after which it is offered no more.
fn serve(name: &str, address: u32, seen: &[&Message]) -> bool {
    let given_there = seen
        .iter()
        .filter(|m| !m.from_client)
        .map(|m| given(&octets(m)))
        .find(|a| *a != 0)
        .unwrap_or(address + 99);
    let pools = [Pool {
        network: address & 0xffff_ff00,
        mask: 0xffff_ff00,
        server_address: address,
        first: given_there,
        last: given_there,
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let config = Config {
        pools: &pools,
        values: &[],
        explicit: &[],
        clients: &[],
        classes: &[],
        subnets: &[],
        recognized: Codes::NONE,
        host: HostContext::STANDARD,
        default_lease: Duration::Seconds(120),
        maximum_lease: Duration::Seconds(120),
        lease_requests: LeaseRequests::Honored,
        offer_hold_ms: 60_000,
        decline_probation_s: None,
        unicast: Unicast::Impossible,
        boot_server: 0,
        server_name: b"",
        boot_file: b"",
        client_id_bytes_max: 64,
        vendor_items: VendorItems::One,
        hardware_clients_max: 1,
    };
    let limits = Limits {
        leases: 1,
        offers: 1,
        declined: 0,
    };
    let l = layout(&limits, &pools).unwrap();
    let undeclined = Declined {
        address: Ipv4Addr::UNSPECIFIED,
        at_s: 0,
    };
    let arenas = Arenas::<Vectors> {
        bindings: vec![Binding::EMPTY; l.bindings],
        offers: vec![Offer::EMPTY; l.offers],
        declined: vec![undeclined; l.declined],
        places: vec![Place::EMPTY; l.places],
        joined: vec![0; l.joined],
    };
    let nothing = Restored {
        bindings: 0,
        declined: 0,
    };
    let mut server = Server::new(config, arenas, 0, nothing).unwrap();
    let mut now_ms = seen[0].at / 1000;
    let mut out = [0; REPLY_BYTES_MAX];
    for (i, message) in seen.iter().enumerate() {
        if !message.from_client {
            continue;
        }
        let at_ms = message.at / 1000;
        assert!(server.tick(at_ms - now_ms));
        now_ms = at_ms;
        let request = octets(message);
        let asked = kind(&request);
        let outcome = server.receive(&request, Ipv4Addr::from_bits(address), &mut out);
        let sent = match outcome {
            Outcome::Reply { length, .. } | Outcome::Commit { length, .. } => Some(&out[..length]),
            _ => None,
        };
        match asked {
            MessageType::Discover => {
                let sent = sent.unwrap_or_else(|| panic!("{name}: {outcome:?}"));
                assert_eq!(kind(sent), MessageType::Offer, "{name}");
                assert_eq!(given(sent), given_there, "{name}");
            }
            MessageType::Request | MessageType::Inform => {
                let theirs = captured_reply(seen, i).expect("every server answered these");
                let sent = sent.unwrap_or_else(|| panic!("{name}: {outcome:?}"));
                assert_eq!(kind(sent), kind(&theirs), "{name}");
                assert_eq!(given(sent), given(&theirs), "{name}");
            }
            MessageType::Decline => {
                assert_eq!(
                    outcome,
                    Outcome::Declined {
                        address: Ipv4Addr::from_bits(given_there)
                    },
                    "{name}"
                );
                return false;
            }
            MessageType::Release => {
                assert_eq!(
                    outcome,
                    Outcome::Released {
                        address: Ipv4Addr::from_bits(given_there)
                    },
                    "{name}"
                );
            }
            other => panic!("{name}: a client sent {other:?}"),
        }
    }
    true
}

#[test]
fn every_captured_client_is_served() {
    let mut declined = 0;
    for exchange in EXCHANGES {
        for (address, seen) in networks(exchange) {
            if !serve(exchange.name, address, &seen) {
                declined += 1;
            }
        }
    }
    assert!(declined > 0, "a client that finds its address in use");
}

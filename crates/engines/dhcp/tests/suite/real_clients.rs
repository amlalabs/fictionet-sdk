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
use std::time::Duration;

use crate::support::captures::{EXCHANGES, Exchange, Message};
use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_dhcp::LeaseTime;
use fictionet_engine_dhcp::server::{Authority, Limits, Outcome, Pool, REPLY_BYTES_MAX, Server};
use fictionet_proto_dhcp::dhcp::{self, MessageType};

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
        network: Cidr::new(Address::v4(address), 24).unwrap(),
        server_address: address.into(),
        first: given_there.into(),
        last: given_there.into(),
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    }];
    let limits = Limits {
        leases: 1,
        offers: 1,
        declined: 0,
    };
    let lease = LeaseTime::Ends(Duration::from_secs(120));
    let mut server = Server::builder(limits, &pools)
        .default_lease(lease)
        .maximum_lease(lease)
        .clients_per_hardware(1)
        .build(Time::ZERO)
        .unwrap();
    let mut now_ms = seen[0].at / 1000;
    let mut out = [0; REPLY_BYTES_MAX];
    for (i, message) in seen.iter().enumerate() {
        if !message.from_client {
            continue;
        }
        let at_ms = message.at / 1000;
        assert!(server.step(fictionet_core::Time::from_millis(
            server.now().as_millis() + at_ms - now_ms
        )));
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

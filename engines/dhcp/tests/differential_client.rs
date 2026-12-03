//! Client scenarios from dhcproto and RFC 2131/2132, through the public step API.
//! Kea-style competing servers and dnsmasq-style authoritative NAK, reboot,
//! INFORM and conflict handling are scenarios from protocol knowledge only;
//! no Kea or dnsmasq source or implementation policy is copied or asserted.
//! dhcproto supplies decoder vectors, not a reference client state machine.

#[path = "support/settings.rs"]
mod settings;

/// Shared with the benchmark so both exercise exactly the same payloads.
pub mod fixtures {
    pub use super::settings::{Heap, Settings};
    use fictionet_engine_dhcp::{
        Action, Client, Duration, Entropy, HostContext, Observation, Output, Phase, Received, Send,
        SendType, XidPolicy,
    };
    use std::rc::Rc;

    pub type Buf = Rc<[u8]>;
    pub type C = Client<Buf, Heap, 4, 16>;
    pub const HW: [u8; 6] = [2, 0, 0, 0, 0, 1];
    pub const SERVER: u32 = 0xc0a8_0001;
    pub const ADDRESS: u32 = 0xc0a8_0003;

    pub struct Fixed;

    impl Entropy for Fixed {
        fn word(&self, index: u64) -> u32 {
            0x1234_5678u32.wrapping_add(index as u32)
        }

        fn bounded(&self, _index: u64, upper: u64) -> u64 {
            upper / 2
        }
    }

    pub fn config() -> Settings {
        Settings {
            htype: 1,
            hw_addr: HW.to_vec(),
            client_id: None,
            prl: Some(vec![1, 3, 6, 51, 58, 59]),
            vendor_class: None,
            requested_ip: None,
            requested_lease: None,
            known_server: None,
            maximum_size: 1500,
            can_receive_unconfigured_unicast: false,
            defaults: Vec::new(),
            values: Vec::new(),
            host: HostContext::STANDARD,
            recognized_vendors: Vec::new(),
            acceptable_servers: None,
            required_offer_parameters: Vec::new(),
            minimum_offer_lease: Duration::Seconds(0),
            collect_milliseconds: 0,
            request_attempts: 4,
            reboot_fallback: true,
            transaction_identifiers: XidPolicy::Random,
            retransmission_identifiers: XidPolicy::Reuse,
            lease_seconds_min: fictionet_engine_dhcp::LEASE_SECONDS_MIN,
            nak_backoff_milliseconds_max: fictionet_engine_dhcp::NAK_BACKOFF_MILLISECONDS_MAX,
        }
    }

    /// dhcproto 0.15.0 src/v4/mod.rs tests::offer and tests::other_offer
    /// (MIT, Copyright 2021 Bluecat). Zero runs are expanded below;
    /// these reproduce the complete 300-octet captures, including padding.
    /// Only xid and the six chaddr octets are patched to match our client.
    // Copyright (c) 2021 Bluecat
    //
    // Permission is hereby granted, free of charge, to any person obtaining a
    // copy of this software and associated documentation files (the Software),
    // to deal in the Software without restriction, including without limitation
    // the rights to use, copy, modify, merge, publish, distribute, sublicense,
    // and/or sell copies of the Software, and to permit persons to whom the
    // Software is furnished to do so, subject to the following conditions:
    //
    // The above copyright notice and this permission notice shall be included
    // in all copies or substantial portions of the Software.
    //
    // THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    // IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    // FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
    // THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR
    // OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE,
    // ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR
    // OTHER DEALINGS IN THE SOFTWARE.
    pub fn captured_offer(xid: u32, second: bool) -> Vec<u8> {
        let mut bytes = if second {
            vec![
                2, 1, 6, 0, 0xa6, 0x80, 0x56, 0x74, 0, 0, 0x80, 0, 0, 0, 0, 0, 192, 168, 0, 149,
                192, 168, 0, 1, 0, 0, 0, 0, 0xde, 0xad, 0xc0, 0xde, 0xca, 0xfe,
            ]
        } else {
            vec![
                2, 1, 6, 0, 0, 0, 0x15, 0x5c, 0, 0, 0x80, 0, 0, 0, 0, 0, 192, 168, 0, 3, 0, 0, 0,
                0, 0, 0, 0, 0, 0xcc, 0, 0x0a, 0xc4, 0, 0,
            ]
        };
        bytes.resize(236, 0);
        bytes.extend_from_slice(if second {
            &[
                99, 130, 83, 99, 53, 1, 2, 54, 4, 192, 168, 0, 1, 51, 4, 0, 0, 0, 120, 58, 4, 0, 0,
                0, 60, 59, 4, 0, 0, 0, 105, 1, 4, 255, 255, 255, 0, 28, 4, 192, 168, 0, 255, 6, 4,
                192, 168, 0, 1, 3, 4, 192, 168, 0, 1, 255,
            ]
        } else {
            &[
                99, 130, 83, 99, 53, 1, 2, 54, 4, 192, 168, 0, 1, 51, 4, 0, 0, 0, 60, 58, 4, 0, 0,
                0, 30, 59, 4, 0, 0, 0, 52, 1, 4, 255, 255, 255, 0, 3, 4, 192, 168, 0, 1, 6, 8, 192,
                168, 0, 1, 192, 168, 1, 1, 255,
            ]
        });
        bytes.resize(300, 0);
        bytes[4..8].copy_from_slice(&xid.to_be_bytes());
        bytes[28..34].copy_from_slice(&HW);
        bytes
    }

    /// Hand-built per RFC 2131 Table 3 and RFC 2132 option layouts: our
    /// codec has no encoder. dhcproto's tests contain no captured ACK or NAK.
    /// ACKs use the first capture's address, server, lease, T1 and T2.
    pub fn server(kind: u8, xid: u32, address: u32, options: &[(u8, &[u8])]) -> Vec<u8> {
        let mut bytes = vec![0; 240];
        bytes[0..3].copy_from_slice(&[2, 1, 6]);
        bytes[4..8].copy_from_slice(&xid.to_be_bytes());
        bytes[16..20].copy_from_slice(&address.to_be_bytes());
        bytes[28..34].copy_from_slice(&HW);
        bytes[236..240].copy_from_slice(&[99, 130, 83, 99]);
        bytes.extend_from_slice(&[53, 1, kind, 54, 4]);
        bytes.extend_from_slice(&SERVER.to_be_bytes());
        for (code, value) in options {
            bytes.push(*code);
            bytes.push(u8::try_from(value.len()).unwrap());
            bytes.extend_from_slice(value);
        }
        bytes.push(255);
        bytes.resize(bytes.len().max(300), 0);
        bytes
    }

    pub fn ack(xid: u32, address: u32) -> Vec<u8> {
        server(
            5,
            xid,
            address,
            &[
                (51, &60u32.to_be_bytes()),
                (58, &30u32.to_be_bytes()),
                (59, &52u32.to_be_bytes()),
                (1, &[255, 255, 255, 0]),
                (3, &[192, 168, 0, 1]),
                (6, &[192, 168, 0, 1, 192, 168, 1, 1]),
            ],
        )
    }

    pub fn received(bytes: Vec<u8>) -> Received<Buf> {
        Received::new(Rc::from(bytes)).expect("valid server payload")
    }

    pub fn consumed(c: &mut C, action: Action<Buf>) {
        assert!(matches!(c.step(&Fixed, action), Observation::Consumed));
    }

    pub fn drain(c: &mut C) -> Vec<Output<Buf>> {
        let mut outputs = Vec::new();
        loop {
            match c.step(&Fixed, Action::Drain) {
                Observation::Output(Some(output)) => outputs.push(output),
                Observation::Output(None) => return outputs,
                other => panic!("drain refused: {other:?}"),
            }
        }
    }

    pub fn one_send(outputs: &[Output<Buf>], kind: SendType) -> Send {
        let sends: Vec<_> = outputs
            .iter()
            .filter_map(|o| match o {
                Output::Send(s) => Some(*s),
                _ => None,
            })
            .collect();
        assert_eq!(sends.len(), 1);
        assert_eq!(sends[0].kind, kind);
        sends[0]
    }

    pub fn start(c: &mut C) -> Send {
        consumed(
            c,
            Action::Command(fictionet_engine_dhcp::Command::Boot(None)),
        );
        let wake = c.wake().expect("initial randomized delay");
        consumed(c, Action::Tick(wake - c.now()));
        assert_eq!(c.phase(), Phase::Selecting);
        one_send(&drain(c), SendType::Discover)
    }

    pub fn requesting(c: &mut C) -> Send {
        let discover = start(c);
        consumed(
            c,
            Action::Receive(received(captured_offer(discover.xid, false))),
        );
        assert_eq!(c.phase(), Phase::Requesting);
        one_send(&drain(c), SendType::Request)
    }
}

#[cfg(test)]
pub mod tests {
    use super::fixtures::*;
    use fictionet_engine_dhcp::{
        Action, Command, Lease, Notice, Output, Phase, ProbeResult, SendType,
    };

    pub fn client() -> C {
        config().client().expect("valid configuration")
    }

    pub fn receive(c: &mut C, bytes: Vec<u8>) {
        consumed(c, Action::Receive(received(bytes)));
    }

    pub fn finish(c: &mut C, address: u32) -> Vec<Output<Buf>> {
        // RFC 2131 sections 3.1 and 4.4.1: verify the address before use.
        assert!(matches!(drain(c).as_slice(), [Output::CheckAddress(a)] if *a == address));
        consumed(c, Action::Probe(address, ProbeResult::Clear));
        assert_eq!(c.phase(), Phase::Bound);
        assert_eq!(c.address(), Some(address));
        let outputs = drain(c);
        assert!(outputs.iter().any(|o| matches!(o,
            Output::Notice(Notice::Initialized(cfg)) if cfg.address == address)));
        outputs
    }

    pub fn bound(c: &mut C) -> Lease<Buf> {
        let request = requesting(c);
        let origin = c.now();
        receive(c, ack(request.xid, ADDRESS));
        let outputs = finish(c, ADDRESS);
        let configuration = outputs
            .into_iter()
            .find_map(|o| match o {
                Output::Notice(Notice::Initialized(cfg)) => Some(cfg),
                _ => None,
            })
            .unwrap();
        // A persisted lease assembled from the observed ACK and send time,
        // not by reading private engine state (RFC 2131 sections 3.2, 4.4.5).
        Lease {
            configuration,
            server: SERVER,
            origin,
            t1: Some(origin + 30_000),
            t2: Some(origin + 52_000),
            expires: Some(origin + 60_000),
        }
    }

    #[test]
    fn captured_offer_and_rfc_ack_bind_the_address() {
        use dhcproto::{Decodable, Decoder, v4};
        use fictionet_proto_dhcp::dhcp;

        // RFC 2131 section 4.4.1. Decode the same inputs with both codecs;
        // compare protocol meaning, never a serialization or debug string.
        let mut c = client();
        let discover = start(&mut c);
        let offer = captured_offer(discover.xid, false);
        let theirs = v4::Message::decode(&mut Decoder::new(&offer)).unwrap();
        assert_eq!(theirs.opts().msg_type(), Some(v4::MessageType::Offer));
        let ours = received(offer.clone());
        assert_eq!(ours.reading().kind, dhcp::MessageType::Offer);
        assert_eq!(ours.reading().header.yiaddr, u32::from(theirs.yiaddr()));
        receive(&mut c, offer);
        let request = one_send(&drain(&mut c), SendType::Request);
        assert_eq!(request.ciaddr, 0);
        assert_eq!(request.requested_ip, Some(ADDRESS));
        assert_eq!(request.server_id, Some(SERVER));
        let bytes = ack(request.xid, ADDRESS);
        let theirs = v4::Message::decode(&mut Decoder::new(&bytes)).unwrap();
        assert_eq!(theirs.opts().msg_type(), Some(v4::MessageType::Ack));
        receive(&mut c, bytes);
        finish(&mut c, ADDRESS);
    }

    #[test]
    fn competing_offers_select_one_advertised_address() {
        // Kea-style offer collection scenario, RFC 2131 section 4.4.1.
        // Which acceptable offer wins is explicitly client policy.
        let mut cfg = config();
        cfg.collect_milliseconds = 1000;
        let mut c: C = cfg.client().unwrap();
        let discover = start(&mut c);
        receive(&mut c, captured_offer(discover.xid, false));
        receive(&mut c, captured_offer(discover.xid, true));
        // The two captures share a server. Add an RFC-built offer from
        // another server without changing either captured payload.
        let other_server = 0xc0a8_0002u32;
        let other_address = 0xc0a8_0020;
        let mut other = server(
            2,
            discover.xid,
            other_address,
            &[(51, &60u32.to_be_bytes())],
        );
        other[245..249].copy_from_slice(&other_server.to_be_bytes());
        receive(&mut c, other);
        consumed(&mut c, Action::Tick(1000));
        let request = one_send(&drain(&mut c), SendType::Request);
        let address = request.requested_ip.unwrap();
        let selected = request.server_id.unwrap();
        assert!(
            [
                (ADDRESS, SERVER),
                (0xc0a8_0095, SERVER),
                (other_address, other_server),
            ]
            .contains(&(address, selected))
        );
        let mut reply = ack(request.xid, address);
        reply[245..249].copy_from_slice(&selected.to_be_bytes());
        receive(&mut c, reply);
        finish(&mut c, address);
    }

    #[test]
    fn wrong_transaction_offer_is_silently_dropped() {
        // RFC 2131 section 4.4.1.
        let mut c = client();
        let discover = start(&mut c);
        receive(&mut c, captured_offer(discover.xid ^ 1, false));
        assert_eq!(c.phase(), Phase::Selecting);
        assert!(drain(&mut c).is_empty());
        receive(&mut c, captured_offer(discover.xid, false));
        one_send(&drain(&mut c), SendType::Request);
    }

    #[test]
    fn wrong_hardware_offer_is_silently_dropped() {
        // RFC 2131 sections 4.1 and 4.4.1, with no client identifier.
        let mut c = client();
        let discover = start(&mut c);
        let mut wrong = captured_offer(discover.xid, false);
        wrong[28] ^= 1;
        receive(&mut c, wrong);
        assert_eq!(c.phase(), Phase::Selecting);
        assert!(drain(&mut c).is_empty());
        receive(&mut c, captured_offer(discover.xid, false));
        one_send(&drain(&mut c), SendType::Request);
    }

    #[test]
    fn authoritative_nak_restarts_requesting() {
        // dnsmasq-style authoritative refusal, RFC 2131 section 4.4.1.
        let mut c = client();
        let request = requesting(&mut c);
        receive(&mut c, server(6, request.xid, 0, &[]));
        assert_eq!(c.phase(), Phase::Init);
        assert_eq!(c.address(), None);
        drain(&mut c);
        let elapsed = c.wake().unwrap() - c.now();
        consumed(&mut c, Action::Tick(elapsed));
        one_send(&drain(&mut c), SendType::Discover);
    }

    #[test]
    fn renew_unicast_rebind_broadcast_and_expire() {
        // RFC 2131 section 4.4.5: T1 < T2 < expiry, unicast then broadcast.
        let mut c = client();
        let lease = bound(&mut c);
        let (t1, t2, end) = (lease.t1.unwrap(), lease.t2.unwrap(), lease.expires.unwrap());
        assert!(c.now() < t1 && t1 < t2 && t2 < end);
        assert_eq!(c.wake(), Some(t1));
        consumed(&mut c, Action::Tick(t1 - lease.origin));
        assert_eq!(c.phase(), Phase::Renewing);
        let renewal = one_send(&drain(&mut c), SendType::Request);
        assert_eq!(renewal.destination, SERVER);
        assert!(!renewal.link_broadcast);
        assert_eq!(renewal.ciaddr, ADDRESS);
        assert_eq!(renewal.server_id, None);
        assert_eq!(renewal.requested_ip, None);
        consumed(&mut c, Action::Tick(t2 - t1));
        assert_eq!(c.phase(), Phase::Rebinding);
        let rebind = one_send(&drain(&mut c), SendType::Request);
        assert_eq!(rebind.destination, u32::MAX);
        assert!(rebind.link_broadcast);
        assert_eq!(rebind.ciaddr, ADDRESS);
        assert_eq!(rebind.server_id, None);
        assert_eq!(rebind.requested_ip, None);
        consumed(&mut c, Action::Tick(end - t2));
        assert_eq!(c.phase(), Phase::Init);
        assert_eq!(c.address(), None);
        assert!(
            drain(&mut c)
                .iter()
                .any(|o| matches!(o, Output::Notice(Notice::StopAddress(a)) if *a == ADDRESS))
        );
    }

    #[test]
    fn renewal_ack_extends_the_lease() {
        // RFC 2131 section 4.4.5.
        let mut c = client();
        let lease = bound(&mut c);
        consumed(&mut c, Action::Tick(lease.t1.unwrap() - lease.origin));
        let request = one_send(&drain(&mut c), SendType::Request);
        let origin = c.now();
        receive(&mut c, ack(request.xid, ADDRESS));
        assert_eq!(c.phase(), Phase::Bound);
        assert_eq!(c.address(), Some(ADDRESS));
        assert!(c.wake().unwrap() > origin);
        assert!(drain(&mut c).iter().any(
            |o| matches!(o, Output::Notice(Notice::Initialized(cfg)) if cfg.address == ADDRESS)
        ));
    }

    #[test]
    fn address_conflict_declines_and_delays_restart() {
        // dnsmasq-style conflict recovery, RFC 2131 sections 3.1, 4.4.1.
        let mut c = client();
        let request = requesting(&mut c);
        receive(&mut c, ack(request.xid, ADDRESS));
        assert!(matches!(drain(&mut c).as_slice(), [Output::CheckAddress(a)] if *a == ADDRESS));
        consumed(&mut c, Action::Probe(ADDRESS, ProbeResult::InUse));
        let decline = one_send(&drain(&mut c), SendType::Decline);
        assert_eq!(decline.destination, u32::MAX);
        assert_eq!(decline.server_id, Some(SERVER));
        assert_eq!(decline.requested_ip, Some(ADDRESS));
        assert_eq!(decline.ciaddr, 0);
        assert_eq!(c.address(), None);
        assert_eq!(c.phase(), Phase::Init);
        assert!(c.wake().unwrap() >= c.now() + 10_000);
    }

    pub fn reboot(c: &mut C, saved: Lease<Buf>) -> fictionet_engine_dhcp::Send {
        consumed(c, Action::Command(Command::Boot(Some(saved))));
        // INIT-REBOOT is transient: Boot pumps the immediate REQUEST in
        // this API. RFC 2131 section 4.4.2 requires no discovery delay.
        assert_eq!(c.phase(), Phase::Rebooting);
        let request = one_send(&drain(c), SendType::Request);
        assert_eq!(request.ciaddr, 0);
        assert_eq!(request.server_id, None);
        assert_eq!(request.requested_ip, Some(ADDRESS));
        request
    }

    #[test]
    fn saved_lease_reboot_ack_binds_without_discover() {
        // Kea/dnsmasq-style remembered address confirmation, RFC 2131 section 3.2.
        let saved = bound(&mut client());
        let mut c = client();
        let request = reboot(&mut c, saved);
        receive(&mut c, ack(request.xid, ADDRESS));
        finish(&mut c, ADDRESS);
    }

    #[test]
    fn saved_lease_reboot_nak_restarts_discovery() {
        // Authoritative server rejects an old subnet, RFC 2131 section 3.2.
        let saved = bound(&mut client());
        let mut c = client();
        let request = reboot(&mut c, saved);
        receive(&mut c, server(6, request.xid, 0, &[]));
        assert_eq!(c.phase(), Phase::Init);
        assert_eq!(c.address(), None);
        drain(&mut c);
        let elapsed = c.wake().unwrap() - c.now();
        consumed(&mut c, Action::Tick(elapsed));
        one_send(&drain(&mut c), SendType::Discover);
    }

    #[test]
    fn inform_ack_configures_without_allocating_a_lease() {
        // Kea/dnsmasq-style static host, RFC 2131 sections 3.4 and 4.4.3.
        let mut c = client();
        consumed(&mut c, Action::Command(Command::Inform(ADDRESS)));
        let inform = one_send(&drain(&mut c), SendType::Inform);
        assert_eq!(inform.ciaddr, ADDRESS);
        assert_eq!(inform.requested_ip, None);
        assert_eq!(inform.lease_time, None);
        receive(
            &mut c,
            server(5, inform.xid, 0, &[(1, &[255, 255, 255, 0])]),
        );
        assert_eq!(c.phase(), Phase::Informed);
        assert_eq!(c.address(), None);
        assert_eq!(c.wake(), None);
        assert!(drain(&mut c).iter().any(
            |o| matches!(o, Output::Notice(Notice::Initialized(cfg)) if cfg.address == ADDRESS)
        ));
    }

    #[test]
    fn release_unicasts_and_stops_using_the_address() {
        // RFC 2131 sections 4.4.4 and 4.4.6, Table 5.
        let mut c = client();
        bound(&mut c);
        consumed(&mut c, Action::Command(Command::Release));
        let outputs = drain(&mut c);
        let release = one_send(&outputs, SendType::Release);
        assert_eq!(release.destination, SERVER);
        assert_eq!(release.ciaddr, ADDRESS);
        assert_eq!(release.server_id, Some(SERVER));
        assert_eq!(release.requested_ip, None);
        assert_eq!(c.address(), None);
        assert!(
            outputs
                .iter()
                .any(|o| matches!(o, Output::Notice(Notice::StopAddress(a)) if *a == ADDRESS))
        );
    }

    #[test]
    fn overloaded_file_and_sname_options_are_used() {
        // RFC 2132 section 9.3: file then sname extend the options area.
        let mut cfg = config();
        cfg.required_offer_parameters = vec![1, 3];
        // covered describes overrides of fallback rows, not every option
        // present in the packet. Supply both rows to observe the overrides.
        cfg.defaults = vec![
            fictionet_engine_dhcp::Parameter {
                code: 1,
                value: fictionet_engine_dhcp::Value::Addr(0xffff_0000),
            },
            fictionet_engine_dhcp::Parameter {
                code: 3,
                value: fictionet_engine_dhcp::Value::Addrs(fictionet_engine_dhcp::Span {
                    start: 0,
                    length: 4,
                }),
            },
        ];
        cfg.values = 0xc0a8_0002u32.to_be_bytes().to_vec();
        let mut c: C = cfg.client().unwrap();
        let discover = start(&mut c);
        for kind in [2, 5] {
            let mut bytes = server(kind, discover.xid, ADDRESS, &[(52, &[3])]);
            bytes[108..121].copy_from_slice(&[51, 4, 0, 0, 0, 60, 1, 4, 255, 255, 255, 0, 255]);
            bytes[44..51].copy_from_slice(&[3, 4, 192, 168, 0, 1, 255]);
            receive(&mut c, bytes);
            if kind == 2 {
                one_send(&drain(&mut c), SendType::Request);
            }
        }
        let outputs = finish(&mut c, ADDRESS);
        assert!(outputs.iter().any(|o| matches!(o,
            Output::Notice(Notice::Initialized(cfg)) if cfg.covered.has(1) && cfg.covered.has(3))));
    }

    #[test]
    fn echoed_client_identifier_allows_offer_and_ack() {
        // RFC 2132 section 9.14, updated by RFC 6842 section 3.
        let id = [1, 2, 0, 0, 0, 0, 1];
        let mut cfg = config();
        cfg.client_id = Some(id.to_vec());
        let mut c: C = cfg.client().unwrap();
        let discover = start(&mut c);
        receive(
            &mut c,
            server(
                2,
                discover.xid,
                ADDRESS,
                &[(51, &60u32.to_be_bytes()), (61, &id)],
            ),
        );
        let request = one_send(&drain(&mut c), SendType::Request);
        receive(
            &mut c,
            server(
                5,
                request.xid,
                ADDRESS,
                &[(51, &60u32.to_be_bytes()), (61, &id)],
            ),
        );
        finish(&mut c, ADDRESS);
    }

    #[test]
    fn mismatched_client_identifier_is_silently_dropped() {
        // RFC 6842 section 3 requires comparison even when chaddr matches.
        let mut cfg = config();
        cfg.client_id = Some(vec![1, 2, 0, 0, 0, 0, 1]);
        let mut c: C = cfg.client().unwrap();
        let discover = start(&mut c);
        receive(
            &mut c,
            server(
                2,
                discover.xid,
                ADDRESS,
                &[(51, &60u32.to_be_bytes()), (61, &[1, 2, 0, 0, 0, 0, 2])],
            ),
        );
        assert_eq!(c.phase(), Phase::Selecting);
        assert!(drain(&mut c).is_empty());
    }

    #[test]
    fn bootrequest_op_is_refused_at_receive_boundary() {
        use fictionet_engine_dhcp::{Observation, Received};
        use std::rc::Rc;

        // RFC 2131 Table 1 and section 3: server responses are BOOTREPLY.
        let mut c = client();
        let discover = start(&mut c);
        let mut wrong = captured_offer(discover.xid, false);
        wrong[0] = 1;
        assert!(Received::new(Rc::<[u8]>::from(wrong)).is_none());
        assert_eq!(c.phase(), Phase::Selecting);
        assert!(matches!(
            c.step(&Fixed, Action::Drain),
            Observation::Output(None)
        ));
    }

    #[test]
    fn infinite_lease_does_not_expire_after_the_largest_finite_duration() {
        // RFC 2132 section 9.2 and RFC 2131 section 3.3: all ones is infinity.
        let mut c = client();
        let request = requesting(&mut c);
        receive(
            &mut c,
            server(5, request.xid, ADDRESS, &[(51, &u32::MAX.to_be_bytes())]),
        );
        finish(&mut c, ADDRESS);
        consumed(&mut c, Action::Tick(u64::from(u32::MAX) * 1000 + 1));
        assert_eq!(c.phase(), Phase::Bound);
        assert_eq!(c.address(), Some(ADDRESS));
        assert!(
            drain(&mut c)
                .iter()
                .all(|o| !matches!(o, Output::Notice(Notice::StopAddress(_))))
        );
    }
}

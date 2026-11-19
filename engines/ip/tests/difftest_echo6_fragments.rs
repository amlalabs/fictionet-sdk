//! An IPv6 Echo Reply larger than the path. RFC 4443 4.2: "The data received
//! in the ICMPv6 Echo Request message MUST be returned entirely and
//! unmodified in the ICMPv6 Echo Reply message." RFC 8200 5: a packet larger
//! than the path MTU is sent by the source in fragments ("a node may use the
//! IPv6 Fragment header to fragment the packet at the source"); the engine's
//! spec takes that choice for ICMP (`Transition.emitIcmp6Fragments`).

use std::rc::Rc;

use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::Bytewise;
use fictionet_engine_ip::{Buffer, Config, Ip, List, Local4, Message, Prefix6, Set256};

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl Buffer for Buf {
    type Draft = Vec<u8>;

    fn draft(len: usize) -> Vec<u8> {
        vec![0; len]
    }

    fn write(draft: &mut Vec<u8>, at: usize, bytes: &[u8]) {
        let end = (at + bytes.len()).min(draft.len());
        if at < end {
            draft[at..end].copy_from_slice(&bytes[..end - at]);
        }
    }

    fn seal(draft: Vec<u8>) -> Self {
        Buf(Rc::from(draft))
    }
}

type Engine = Ip<Buf, 64, 8, 128, 256>;

const HOST6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const ROUTER6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_00fe;
/// Off-link: outside the host's /64.
const REMOTE6: u128 = 0x2001_0db8_0001_0000_0000_0000_0000_0005;

fn config() -> Config {
    let mut own6 = List::<u128>::EMPTY;
    own6.items[0] = HOST6;
    own6.len = 1;
    let mut on_link6 = List::<Prefix6>::EMPTY;
    on_link6.items[0] = Prefix6 {
        prefix: HOST6,
        bits: 64,
    };
    on_link6.len = 1;
    let mut gateways6 = List::<u128>::EMPTY;
    gateways6.items[0] = ROUTER6;
    gateways6.len = 1;
    Config {
        local4: List::<Local4>::EMPTY,
        broadcast4: List::<u32>::EMPTY,
        groups4: List::<u32>::EMPTY,
        own6,
        anycast6: List::<u128>::EMPTY,
        groups6: List::<u128>::EMPTY,
        on_link6,
        gateways4: List::<u32>::EMPTY,
        gateways6,
        upper4: Set256::EMPTY.with(17),
        upper6: Set256::EMPTY.with(17),
        known_option6: Set256::EMPTY,
        mtu4: 1500,
        mtu6: 1500,
        emtu4: 65535,
        emtu6: 65535,
        timeout4: 30000,
        slots: 8,
        mdl_beyond_minute: 0,
        default_ttl: 64,
        default_hop_limit: 64,
        error_rate: 10,
        error_burst: 4,
        probe_interval: 600000,
        unreachable6: true,
        // Discovery off: EMTU_S to an off-link destination is the IPv6
        // minimum, 1280 (RFC 8200 5).
        discover4: false,
        discover6: false,
        pmtu_age: None,
        state_budget: 1 << 30,
        id_seed: [3; 32],
    }
}

/// An Echo Request from the off-link remote with `data` octets of data.
fn echo_request6(data: usize, sequence: u16) -> Buf {
    let mut icmp = vec![128, 0, 0, 0, 0x12, 0x34];
    icmp.extend_from_slice(&sequence.to_be_bytes());
    icmp.extend((0..data).map(|i| (i * 7) as u8));
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&REMOTE6.to_be_bytes());
    pseudo.extend_from_slice(&HOST6.to_be_bytes());
    pseudo.extend_from_slice(&(icmp.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, 58]);
    let mut sum = Internet::new();
    sum.run(&pseudo);
    sum.run(&icmp);
    // `value` is already the complemented sum, the field to write.
    let field = sum.value();
    icmp[2..4].copy_from_slice(&field.to_be_bytes());
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    p.extend_from_slice(&[58, 64]);
    p.extend_from_slice(&REMOTE6.to_be_bytes());
    p.extend_from_slice(&HOST6.to_be_bytes());
    p.extend_from_slice(&icmp);
    Buf(Rc::from(p))
}

/// The octets of every frame the engine has sent, drained.
fn frames(e: &mut Engine) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(f) = e.take_transmitted() {
        let mut bytes = f.head[..usize::from(f.head_len)].to_vec();
        bytes.extend_from_slice(f.body.bytes());
        out.push(bytes);
    }
    out
}

/// A request that fits the host's link (1448 octets on an MTU of 1500) but
/// whose reply does not fit EMTU_S to the off-link sender (1280) is answered,
/// in fragments, every one within 1280 octets, and the reply's data comes
/// back whole.
#[test]
#[ignore = "difftest finding 3, see board"]
fn a_large_echo_reply6_goes_in_fragments() {
    let mut e = Engine::new(config(), 0).expect("valid configuration");
    // Check the request is well formed: a small one is answered whole.
    assert!(e.step(Message::Packet6(echo_request6(56, 1), false)));
    assert!(e.emit_icmp());
    let small = frames(&mut e);
    assert_eq!(small.len(), 1);
    assert_eq!(small[0][40], 129, "an Echo Reply");

    assert!(e.step(Message::Packet6(echo_request6(1400, 2), false)));
    assert!(e.holds_icmp(), "the reply is queued");
    assert!(e.emit_icmp(), "the reply is sent");
    let sent = frames(&mut e);
    assert!(sent.len() >= 2, "the reply goes in fragments");
    let mut data = 0usize;
    for f in &sent {
        assert!(f.len() <= 1280, "every fragment fits the IPv6 minimum MTU");
        assert_eq!(f[6], 44, "a Fragment header follows the IPv6 header");
        data += f.len() - 48;
    }
    // The fragmentable part is the 8-octet ICMPv6 header and 1400 data octets.
    assert_eq!(data, 8 + 1400);
}

/// Whatever the engine does with a reply it cannot send, a later reply that
/// fits must not wait behind it for ever (RFC 4443 4.2: "Every node MUST
/// implement an ICMPv6 Echo responder function").
#[test]
#[ignore = "difftest finding 3, see board"]
fn an_unsendable_echo_reply6_does_not_block_later_ones() {
    let mut e = Engine::new(config(), 0).expect("valid configuration");
    assert!(e.step(Message::Packet6(echo_request6(1400, 1), false)));
    assert!(e.step(Message::Packet6(echo_request6(56, 2), false)));
    // Drive the encoder and the clock as a stack would.
    let mut now = 0;
    for _ in 0..8 {
        while e.emit_icmp() {}
        now += 1000;
        assert!(e.step(Message::Tick(now)));
    }
    let sent = frames(&mut e);
    let answered = sent
        .iter()
        .any(|f| f[6] == 58 && f[40] == 129 && u16::from_be_bytes([f[46], f[47]]) == 2);
    assert!(answered, "the second request is answered");
}

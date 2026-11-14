//! Kani proof over the checksum flags of the core `Packet`. Compiled only
//! under `cargo kani -p fictionet-world`, as a child module of
//! `world/src/packet.rs`, which is the only module that can set a flag.

use super::*;

/// After any three steps of verifying, editing a byte, editing the header
/// and cloning, a flag is set only if the stack set it and no later edit
/// could have changed what it covers: `bytes_mut` clears both flags, and
/// `header_mut` clears `ip_header` and keeps `transport`. Equality ignores
/// flags, and an edit that changed a byte changes the bytes compared.
#[kani::proof]
#[kani::unwind(5)]
fn checksum_flags_clear_on_any_byte_change() {
    let bytes: [u8; 2] = kani::any();
    let mut packet = Packet::new(bytes.to_vec());
    let mut ip_header = false;
    let mut transport = false;
    for _ in 0..3 {
        match kani::any::<u8>() % 4 {
            0 => {
                let set = Checksums {
                    ip_header: kani::any(),
                    transport: kani::any(),
                };
                packet = Packet::verified(packet.into_bytes(), set);
                (ip_header, transport) = (set.ip_header, set.transport);
            }
            1 => {
                let before = packet.clone();
                let value: u8 = kani::any();
                packet.bytes_mut()[0] = value;
                assert_eq!(packet == before, before[0] == value);
                (ip_header, transport) = (false, false);
            }
            2 => {
                let value: u8 = kani::any();
                packet.header_mut()[0] = value;
                ip_header = false;
            }
            _ => packet = packet.clone(),
        }
        assert_eq!(packet.checksums().ip_header, ip_header);
        assert_eq!(packet.checksums().transport, transport);
    }
}

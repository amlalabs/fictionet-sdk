//! A client send as the octets RFC 2131 section 2 (Figure 1) and Table 5
//! put on the wire, with the RFC 2132 option layouts. The engine leaves
//! encoding to its caller (`Send` names the fields; the configuration holds
//! those constant for the interface), and our codec has no encoder, so the
//! paired benchmark encodes with this to do the same work as a client that
//! emits packets.

use fictionet_engine_dhcp::{ClientConfig, Diagnostic, Duration, Prl, Send, SendType};

fn push(out: &mut Vec<u8>, code: u8, value: &[u8]) {
    out.push(code);
    out.push(value.len() as u8);
    out.extend_from_slice(value);
}

/// Appends the BOOTREQUEST `send` describes to `out`, padded to the
/// 300-octet BOOTP minimum.
pub fn encode(send: &Send, cfg: &ClientConfig, out: &mut Vec<u8>) {
    let start = out.len();
    let hw = &cfg.hw_addr;
    out.extend_from_slice(&[1, cfg.htype, hw.len() as u8, 0]);
    out.extend_from_slice(&send.xid.to_be_bytes());
    out.extend_from_slice(&send.secs.to_be_bytes());
    out.extend_from_slice(&(if send.broadcast { 0x8000u16 } else { 0 }).to_be_bytes());
    out.extend_from_slice(&send.ciaddr.to_be_bytes());
    out.extend_from_slice(&[0; 12]);
    out.extend_from_slice(hw);
    out.resize(start + 236, 0);
    out.extend_from_slice(&[99, 130, 83, 99]);
    let kind = match send.kind {
        SendType::Discover => 1,
        SendType::Request => 3,
        SendType::Decline => 4,
        SendType::Release => 7,
        SendType::Inform => 8,
    };
    push(out, 53, &[kind]);
    if let Some(id) = &cfg.client_id {
        push(out, 61, id);
    }
    if let Some(a) = send.requested_ip {
        push(out, 50, &a.to_be_bytes());
    }
    if let Some(s) = send.server_id {
        push(out, 54, &s.to_be_bytes());
    }
    if let Some(d) = send.lease_time {
        let w = match d {
            Duration::Seconds(s) => s,
            Duration::Infinity => u32::MAX,
        };
        push(out, 51, &w.to_be_bytes());
    }
    if let Some(prl) = &cfg.prl {
        match send.prl {
            Prl::Omitted => {}
            Prl::Configured => push(out, 55, prl),
            Prl::Filtered => {
                let kept: Vec<u8> = prl
                    .iter()
                    .copied()
                    .filter(|c| !matches!(c, 51 | 58 | 59))
                    .collect();
                push(out, 55, &kept);
            }
        }
    }
    if send.extras {
        push(out, 57, &cfg.maximum_size.to_be_bytes());
        if let Some(v) = &cfg.vendor_class {
            push(out, 60, v);
        }
    }
    match send.diagnostic {
        Diagnostic::None => {}
        Diagnostic::InUse => push(out, 56, b"address in use"),
        Diagnostic::Released => push(out, 56, b"released"),
    }
    out.push(255);
    if out.len() < start + 300 {
        out.resize(start + 300, 0);
    }
}

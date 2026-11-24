//! A client send encoded on the wire via `fictionet-engine-dhcp`'s
//! [`Send::encode`], which delegates to `fictionet-proto-dhcp`'s encoder.

use fictionet_engine_dhcp::{ClientConfig, Send};

/// Appends the BOOTREQUEST `send` describes to `out`, padded to the
/// 300-octet BOOTP minimum, from the configuration `cfg` and its values
/// arena `values`.
pub fn encode(send: &Send, cfg: &ClientConfig, values: &[u8], out: &mut Vec<u8>) {
    let start = out.len();
    let cap = 576usize.max(usize::from(cfg.maximum_size));
    out.resize(start + cap, 0);
    let len = send
        .encode(cfg, values, &mut out[start..])
        .expect("client send encodes");
    out.truncate(start + len);
}

//! A received client message as the server reads it: the codec's reading
//! of the fixed fields (`decode`), and the joined value of each option the
//! server acts on (RFC 3396 section 7), read with `dhcp::option` into the
//! request's own octets. The spec's `Message.opts` for these codes.

use fictionet_proto_dhcp::dhcp;

use super::{Key, KeyKind};
use crate::Duration;

/// The longest joined value of an option the server reads: one option
/// instance, and no more than a key keeps (`KEY_BYTES_MAX`).
pub(super) const OPTION_BYTES_MAX: usize = 255;

/// The longest message the server reads: the UDP payload of a 1500-octet
/// Ethernet frame (1500 less 20 octets of IP header and 8 of UDP header).
pub const REQUEST_BYTES_MAX: usize = 1472;

/// The joined value of an option, when the message has one
/// (`Message.opts c`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Octets {
    pub present: bool,
    pub length: usize,
    pub bytes: [u8; OPTION_BYTES_MAX],
}

impl Octets {
    const ABSENT: Self = Self {
        present: false,
        length: 0,
        bytes: [0; OPTION_BYTES_MAX],
    };

    /// The value's octets.
    pub fn value(&self) -> &[u8] {
        &self.bytes[..self.length]
    }
}

/// An address option (`Message.addrOpt`): absent, present but not four
/// octets, or an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Address {
    Absent,
    Invalid,
    Valid(u32),
}

impl Address {
    /// `addrOpt`: the address of a valid value.
    pub const fn valid(self) -> Option<u32> {
        match self {
            Self::Valid(a) => Some(a),
            _ => None,
        }
    }
}

/// The request.
#[derive(Clone, Copy, Debug)]
pub(super) struct Request {
    pub kind: dhcp::MessageType,
    pub header: dhcp::Header,
    pub chaddr: [u8; 16],
    /// Option 54, 'server identifier'.
    pub server_id: Address,
    /// Option 50, 'requested IP address'.
    pub requested: Address,
    /// Option 51, 'IP address lease time', when its value is valid
    /// (`durationOpt 51`).
    pub lease: Option<Duration>,
    /// Option 55, 'parameter request list'.
    pub prl: Octets,
    /// Option 60, 'vendor class identifier'.
    pub class: Octets,
    /// Option 61, 'client identifier'.
    pub client_id: Octets,
}

/// The joined value of option `code`, gathered into `scratch` (as long as
/// the payload); `None` when it is longer than [`OPTION_BYTES_MAX`].
fn joined(
    payload: &[u8],
    overload: dhcp::Overload,
    code: u8,
    scratch: &mut [u8],
) -> Option<Octets> {
    let mut out = Octets::ABSENT;
    match dhcp::option(payload, overload, code, scratch) {
        dhcp::Value::Absent => Some(out),
        dhcp::Value::Held(n) => {
            if n > OPTION_BYTES_MAX {
                return None;
            }
            out.present = true;
            out.length = n;
            out.bytes[..n].copy_from_slice(&scratch[..n]);
            Some(out)
        }
        dhcp::Value::NoRoom => None,
    }
}

/// The big-endian word of the first four octets.
fn word(o: &Octets) -> u32 {
    crate::values::be32(&o.bytes, 0)
}

/// An address option read from its joined value.
fn address(o: &Octets) -> Address {
    if !o.present {
        return Address::Absent;
    }
    if o.length == 4 {
        Address::Valid(word(o))
    } else {
        Address::Invalid
    }
}

/// A duration option read from its joined value (`Kind.duration`).
fn duration(o: &Octets) -> Option<Duration> {
    if !o.present {
        return None;
    }
    if o.length == 4 {
        Some(crate::duration_of(word(o)))
    } else {
        None
    }
}

/// The 16 octets of 'chaddr'.
fn chaddr(payload: &[u8]) -> [u8; 16] {
    let mut out = [0; 16];
    out.copy_from_slice(dhcp::chaddr(payload));
    out
}

/// The address and lease options.
struct Scalars {
    server_id: Address,
    requested: Address,
    lease: Option<Duration>,
}

/// Options 54, 50 and 51; `None` when one is longer than the server reads.
fn scalars(payload: &[u8], overload: dhcp::Overload, scratch: &mut [u8]) -> Option<Scalars> {
    let server_id = match joined(payload, overload, 54, scratch) {
        Some(o) => address(&o),
        None => return None,
    };
    let requested = match joined(payload, overload, 50, scratch) {
        Some(o) => address(&o),
        None => return None,
    };
    let lease = match joined(payload, overload, 51, scratch) {
        Some(o) => duration(&o),
        None => return None,
    };
    Some(Scalars {
        server_id,
        requested,
        lease,
    })
}

/// Options 55, 60 and 61.
struct Lists {
    prl: Octets,
    class: Octets,
    client_id: Octets,
}

/// Options 55, 60 and 61; `None` when one is longer than the server reads.
fn lists(payload: &[u8], overload: dhcp::Overload, scratch: &mut [u8]) -> Option<Lists> {
    let prl = match joined(payload, overload, 55, scratch) {
        Some(o) => o,
        None => return None,
    };
    let class = match joined(payload, overload, 60, scratch) {
        Some(o) => o,
        None => return None,
    };
    let client_id = match joined(payload, overload, 61, scratch) {
        Some(o) => o,
        None => return None,
    };
    Some(Lists {
        prl,
        class,
        client_id,
    })
}

impl Request {
    /// The request `payload` holds: a message the codec reads, whose 'op'
    /// is BOOTREQUEST exactly when its type is one a client sends (RFC 2131
    /// section 3.1), of at most [`REQUEST_BYTES_MAX`] octets, each option the
    /// server reads no longer than it reads,
    /// and a client identifier of at most `id_max` octets. `None`
    /// otherwise.
    pub fn read(payload: &[u8], id_max: usize) -> Option<Self> {
        if payload.len() > REQUEST_BYTES_MAX {
            return None;
        }
        let message = match dhcp::decode(payload) {
            Ok(m) => m,
            Err(_) => return None,
        };
        if !message.direction_ok() {
            return None;
        }
        let overload = message.overload;
        let mut scratch = [0; REQUEST_BYTES_MAX];
        let s = match scalars(payload, overload, &mut scratch) {
            Some(s) => s,
            None => return None,
        };
        let l = match lists(payload, overload, &mut scratch) {
            Some(l) => l,
            None => return None,
        };
        if l.client_id.length > id_max {
            return None;
        }
        Some(Self {
            kind: message.kind,
            header: message.header,
            chaddr: chaddr(payload),
            server_id: s.server_id,
            requested: s.requested,
            lease: s.lease,
            prl: l.prl,
            class: l.class,
            client_id: l.client_id,
        })
    }

    /// `Message.key`: the client identifier, else 'htype' and the client's
    /// hardware address ('hlen' octets of 'chaddr').
    pub fn key(&self) -> Key {
        let mut key = Key::EMPTY;
        if self.client_id.present {
            key.kind = KeyKind::ClientId;
            key.length = self.client_id.length;
            key.octets[..self.client_id.length].copy_from_slice(self.client_id.value());
        } else {
            let hlen = self.header.hlen as usize;
            key.kind = KeyKind::Hardware;
            key.htype = self.header.htype;
            key.length = hlen;
            key.octets[..hlen].copy_from_slice(&self.chaddr[..hlen]);
        }
        key
    }

    /// `Message.requests c`: the parameter request list holds `code`.
    pub fn requests(&self, code: u8) -> bool {
        let list = self.prl.value();
        let mut i = 0;
        while i < list.len() {
            if list[i] == code {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The BROADCAST bit (RFC 2131 Figure 2).
    pub const fn broadcast(&self) -> bool {
        self.header.flags >= 0x8000
    }

    /// `Message.requestAddr`: 'ciaddr' when set, else the requested
    /// address.
    pub const fn request_address(&self) -> Option<u32> {
        if self.header.ciaddr != 0 {
            return Some(self.header.ciaddr);
        }
        self.requested.valid()
    }
}

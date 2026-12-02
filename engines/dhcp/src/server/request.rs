//! A received client message as the server reads it: the codec's reading
//! of the fixed fields (`decode`), and the joined value of each option the
//! server acts on (RFC 3396 section 7), gathered with `dhcp::option` into
//! the server's joined-value arena. The spec's `Message.opts` for these
//! codes.
//!
//! Every message the codec decodes is read, and every joined value whole,
//! of any length: a value is never longer than its message, and the codec
//! decodes messages of at most [`dhcp::MAX_MESSAGE`] octets, so each of the
//! arena's three regions of that size holds any value.

use fictionet_proto_dhcp::dhcp;

use super::{Hardware, Key, KeyKind};
use crate::Duration;

/// The octets of one region of the joined-value arena: the longest message
/// the codec decodes, [`dhcp::MAX_MESSAGE`].
pub(super) const REGION_BYTES: usize = 65_507;

/// Where the client identifier's region starts: after two regions.
const CLIENT_ID_START: usize = 131_014;

/// The octets of the joined-value arena: a region for the parameter
/// request list (and before it the address and lease options), one for the
/// vendor class identifier, and one for the client identifier.
pub const JOINED_BYTES: usize = 196_521;

/// Where the joined value of an option is in the joined-value arena, when
/// the message has one (`Message.opts c`).
#[derive(Clone, Copy, Debug)]
pub(super) struct Octets {
    pub present: bool,
    pub start: usize,
    pub length: usize,
}

impl Octets {
    const ABSENT: Self = Self {
        present: false,
        start: 0,
        length: 0,
    };

    /// The value's octets in the joined-value arena.
    pub fn value<'a>(&self, joined: &'a [u8]) -> &'a [u8] {
        &joined[self.start..self.start + self.length]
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

/// The joined value of option `code`, gathered into the region of
/// `arena` from `start`; `None` when it does not fit there, which a
/// message the codec decodes never does.
fn gather(
    payload: &[u8],
    overload: dhcp::Overload,
    code: u8,
    arena: &mut [u8],
    start: usize,
) -> Option<Octets> {
    let region = &mut arena[start..start + REGION_BYTES];
    match dhcp::option(payload, overload, code, region) {
        dhcp::Value::Absent => Some(Octets::ABSENT),
        dhcp::Value::Held(n) => Some(Octets {
            present: true,
            start,
            length: n,
        }),
        dhcp::Value::NoRoom => None,
    }
}

/// An address option read from its joined value.
fn address(o: &Octets, joined: &[u8]) -> Address {
    if !o.present {
        return Address::Absent;
    }
    if o.length == 4 {
        Address::Valid(crate::values::be32(joined, o.start))
    } else {
        Address::Invalid
    }
}

/// A duration option read from its joined value (`Kind.duration`).
fn duration(o: &Octets, joined: &[u8]) -> Option<Duration> {
    if !o.present {
        return None;
    }
    if o.length == 4 {
        Some(crate::duration_of(crate::values::be32(joined, o.start)))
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

/// Options 54, 50 and 51, each read from the first region as soon as it
/// is gathered there.
fn scalars(payload: &[u8], overload: dhcp::Overload, arena: &mut [u8]) -> Option<Scalars> {
    let server_id = match gather(payload, overload, 54, arena, 0) {
        Some(o) => address(&o, arena),
        None => return None,
    };
    let requested = match gather(payload, overload, 50, arena, 0) {
        Some(o) => address(&o, arena),
        None => return None,
    };
    let lease = match gather(payload, overload, 51, arena, 0) {
        Some(o) => duration(&o, arena),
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

/// Options 55, 60 and 61, each in its own region.
fn lists(payload: &[u8], overload: dhcp::Overload, arena: &mut [u8]) -> Option<Lists> {
    let prl = match gather(payload, overload, 55, arena, 0) {
        Some(o) => o,
        None => return None,
    };
    let class = match gather(payload, overload, 60, arena, REGION_BYTES) {
        Some(o) => o,
        None => return None,
    };
    let client_id = match gather(payload, overload, 61, arena, CLIENT_ID_START) {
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
    /// section 3.1), with the joined values of the options the server
    /// reads in `arena` (at least [`JOINED_BYTES`] octets). `None`
    /// otherwise.
    pub fn read(payload: &[u8], arena: &mut [u8]) -> Option<Self> {
        let message = match dhcp::decode(payload) {
            Ok(m) => m,
            Err(_) => return None,
        };
        if !message.direction_ok() {
            return None;
        }
        let overload = message.overload;
        let s = match scalars(payload, overload, arena) {
            Some(s) => s,
            None => return None,
        };
        let l = match lists(payload, overload, arena) {
            Some(l) => l,
            None => return None,
        };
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
    /// hardware address ('hlen' octets of 'chaddr'). The client identifier
    /// is at most `KEY_BYTES_MAX` octets.
    pub fn key(&self, joined: &[u8]) -> Key {
        let mut key = Key::EMPTY;
        if self.client_id.present {
            key.kind = KeyKind::ClientId;
            key.length = self.client_id.length;
            key.octets[..self.client_id.length].copy_from_slice(self.client_id.value(joined));
        } else {
            let hlen = self.header.hlen as usize;
            key.kind = KeyKind::Hardware;
            key.htype = self.header.htype;
            key.length = hlen;
            key.octets[..hlen].copy_from_slice(&self.chaddr[..hlen]);
        }
        key
    }

    /// The hardware address: 'htype' and 'hlen' octets of 'chaddr'.
    pub fn hardware(&self) -> Hardware {
        let hlen = self.header.hlen as usize;
        let length = if hlen > 16 { 16 } else { hlen };
        let mut hw = Hardware::EMPTY;
        hw.htype = self.header.htype;
        hw.length = length as u8;
        hw.octets[..length].copy_from_slice(&self.chaddr[..length]);
        hw
    }

    /// `Message.requests c`: the parameter request list holds `code`.
    pub fn requests(&self, joined: &[u8], code: u8) -> bool {
        let list = self.prl.value(joined);
        let mut i = 0;
        while i < list.len() {
            if list[i] == code {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether the request names its client: a client identifier, or a
    /// hardware address of at least one octet. RFC 2131 section 4.2: "If
    /// the client does not provide a 'client identifier' option, the server
    /// MUST use the contents of the 'chaddr' field to identify the client";
    /// with 'hlen' 0 that is no octets, which every such client shares.
    pub const fn identified(&self) -> bool {
        self.client_id.present | (self.header.hlen != 0)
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

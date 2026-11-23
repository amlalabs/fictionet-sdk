//! The parameters of a reply, one function per spec function of
//! `selectParameters` in `engines/dhcp/verification/DhcpEngineSpec.lean`:
//! the Host Requirements defaults the server recognizes
//! (`ServerConfig.hostDefaults`), by code, the administrative tables
//! (`lookupParameters`), the selection itself, `optionOrder`, and the
//! selection less what contradicts the offer a request accepts
//! (`offerAgrees`); and the frame of a reply (`replyBase`) and its route
//! (`serverDestination` with `ReplyRoute`'s broadcast fallback).
//! `Server::receive` calls them; until it exists they are used only by
//! the tests and the proofs.
#![allow(dead_code)]

use alloc::vec::Vec;

use fictionet_proto_dhcp::dhcp;

use super::receive::same_key;
use super::{ClientKey, Dest, HeldOffer, Reply, ReplyType, ServerConfig, Unicast};
use crate::{Codes, Parameter, Value, configuration_code, same_value};

/// What a reply copies from the request it answers (RFC 2131 Table 3,
/// RFC 6842 section 3) and what its route depends on (section 4.1): the
/// fields of the engine `Message` that `replyBase` and
/// `serverDestination` read. `Server::receive` reads it once per message.
pub(super) struct Request {
    pub kind: dhcp::MessageType,
    pub htype: u8,
    /// 'chaddr', 'hlen' octets.
    pub hw_addr: Vec<u8>,
    pub xid: u32,
    /// The BROADCAST bit of 'flags'.
    pub broadcast: bool,
    pub ciaddr: u32,
    pub giaddr: u32,
    /// Option 61.
    pub client_id: Option<Vec<u8>>,
}

/// `replyBase`: RFC 2131 Table 3 and sections 3.4 and 4.3.5, RFC 6842
/// section 3. A reply of type `kind` from the server address `own` to `request`: the
/// transaction, hardware and relay identity copied, 'ciaddr' only in an
/// ACK to a DHCPREQUEST, the boot fields empty in a NAK, and the message
/// option "OK" or "NAK". No lease, timers or parameters yet.
pub(super) fn reply_base(
    config: &ServerConfig,
    request: &Request,
    kind: ReplyType,
    own: u32,
) -> Reply {
    let (server_name, boot_file) = boot_names(config, kind);
    let broadcast = request.broadcast || (matches!(kind, ReplyType::Nak) && request.giaddr != 0);
    Reply {
        kind,
        htype: request.htype,
        hw_addr: request.hw_addr.clone(),
        xid: request.xid,
        broadcast,
        ciaddr: reply_ciaddr(request, kind),
        yiaddr: 0,
        siaddr: boot_server(config, kind),
        giaddr: request.giaddr,
        server_id: own,
        lease_time: None,
        renewal_time: None,
        rebinding_time: None,
        client_id: client_id(request),
        parameters: Vec::new(),
        server_name,
        boot_file,
        diagnostic: Some(diagnostic(kind)),
    }
}

/// 'ciaddr' of a reply: the request's in an ACK to a DHCPREQUEST, else 0
/// (RFC 2131 Table 3).
fn reply_ciaddr(request: &Request, kind: ReplyType) -> u32 {
    if !matches!(kind, ReplyType::Ack) {
        return 0;
    }
    let asked = request.kind;
    if matches!(asked, dhcp::MessageType::Request) {
        request.ciaddr
    } else {
        0
    }
}

/// 'siaddr' of a reply: the boot server, 0 in a NAK (RFC 2131 Table 3).
fn boot_server(config: &ServerConfig, kind: ReplyType) -> u32 {
    if matches!(kind, ReplyType::Nak) {
        0
    } else {
        config.boot_server
    }
}

/// 'sname' and 'file' of a reply: the configured ones, empty in a NAK
/// (RFC 2131 Table 3).
fn boot_names(config: &ServerConfig, kind: ReplyType) -> (Vec<u8>, Vec<u8>) {
    if matches!(kind, ReplyType::Nak) {
        (Vec::new(), Vec::new())
    } else {
        (config.server_name.clone(), config.boot_file.clone())
    }
}

/// The request's client identifier, copied (RFC 6842 section 3).
fn client_id(request: &Request) -> Option<Vec<u8>> {
    match &request.client_id {
        Some(id) => Some(id.clone()),
        None => None,
    }
}

/// The message option of a reply (RFC 2132 section 9.9): "NAK" in a NAK,
/// "OK" otherwise.
fn diagnostic(kind: ReplyType) -> Vec<u8> {
    let mut text = Vec::new();
    if matches!(kind, ReplyType::Nak) {
        text.push(b'N');
        text.push(b'A');
        text.push(b'K');
    } else {
        text.push(b'O');
        text.push(b'K');
    }
    text
}

/// `serverDestination`, with `ReplyRoute`'s broadcast fallback (RFC 2131
/// sections 3.4, 4.1, 4.3.2 and 4.3.5): an INFORM's reply to its
/// 'ciaddr', a relayed one to the relay, a local NAK broadcast, a client
/// with an address to it, a client that set the BROADCAST bit broadcast, and
/// otherwise to the offered address at the client's hardware address,
/// broadcast when the lower layer cannot send there without ARP.
pub(super) fn reply_destination(request: &Request, reply: &Reply, unicast: Unicast) -> Dest {
    let own = reply.server_id;
    let asked = request.kind;
    if matches!(asked, dhcp::MessageType::Inform) {
        return client_route(own, request.ciaddr);
    }
    if request.giaddr != 0 {
        return Dest {
            src_ip: own,
            dst_ip: request.giaddr,
            dst_port: 67,
            link_broadcast: false,
            link_dst: None,
        };
    }
    let replied = reply.kind;
    if matches!(replied, ReplyType::Nak) {
        return broadcast_route(own);
    }
    if request.ciaddr != 0 {
        return client_route(own, request.ciaddr);
    }
    if request.broadcast {
        return broadcast_route(own);
    }
    if matches!(unicast, Unicast::Possible) {
        Dest {
            src_ip: own,
            dst_ip: reply.yiaddr,
            dst_port: 68,
            link_broadcast: false,
            link_dst: Some(request.hw_addr.clone()),
        }
    } else {
        broadcast_route(own)
    }
}

/// To the client's own address, port 68.
const fn client_route(own: u32, address: u32) -> Dest {
    Dest {
        src_ip: own,
        dst_ip: address,
        dst_port: 68,
        link_broadcast: false,
        link_dst: None,
    }
}

/// To the limited broadcast address, port 68.
const fn broadcast_route(own: u32) -> Dest {
    Dest {
        src_ip: own,
        dst_ip: 0xffff_ffff,
        dst_port: 68,
        link_broadcast: true,
        link_dst: None,
    }
}

/// RFC 1122 section 3.3.6 and RFC 2132 section 5.3: the standard subnet
/// broadcast address (`DhcpHostDefaults.broadcastAddress`).
pub(super) fn broadcast_address(network: u32, mask: u32) -> u32 {
    network | !mask
}

/// `ServerConfig.hostDefaults` of pool `pool`, at `code`: the Host
/// Requirements default for the pool's subnet
/// (`DhcpHostDefaults.subnetDefault`: the subnet's broadcast address for
/// option 28, RFC 1122's defaults otherwise) when the server recognizes
/// `code`. A pool out of range has none.
pub(super) fn host_default(config: &ServerConfig, pool: usize, code: u8) -> Option<Value> {
    if pool >= config.pools.len() {
        return None;
    }
    if !config.recognized.has(code) {
        return None;
    }
    if code == 28 {
        let p = &config.pools[pool];
        return Some(Value::Addr(broadcast_address(p.network, p.mask)));
    }
    crate::host_requirement(&config.host, code)
}

/// A default's value is `value`. Defaults are flags, 32-bit numbers and
/// addresses (`defaultParameter`); no other value equals one.
pub(super) fn same_default(default: &Value, value: &Value) -> bool {
    match default {
        Value::Flag(a) => match value {
            Value::Flag(b) => *a == *b,
            _ => false,
        },
        Value::U32(a) => match value {
            Value::U32(b) => *a == *b,
            _ => false,
        },
        Value::Addr(a) => match value {
            Value::Addr(b) => *a == *b,
            _ => false,
        },
        _ => false,
    }
}

/// `p` is one of the pool's Host Requirements defaults (the test that
/// leaves it out of an existing binding's parameters in
/// `selectParameters`): its code has a default and its value is it.
pub(super) fn is_host_default(config: &ServerConfig, pool: usize, p: &Parameter) -> bool {
    match host_default(config, pool, p.code) {
        Some(d) => same_default(&d, &p.value),
        None => false,
    }
}

/// The value `selectParameters` gives a requested code (RFC 2131 section
/// 4.3.1): the first configured value in specificity order (client, class,
/// subnet, existing binding, explicit default), else the pool's Host
/// Requirements default for it, else none.
#[allow(clippy::too_many_arguments)]
pub(super) fn requested_value(
    config: &ServerConfig,
    existing: &[Parameter],
    client: &[Parameter],
    class: &[Parameter],
    subnet: &[Parameter],
    pool: usize,
    code: u8,
) -> Option<Parameter> {
    if let Some(p) = first_with_code(client, code) {
        return Some(p);
    }
    if let Some(p) = first_with_code(class, code) {
        return Some(p);
    }
    if let Some(p) = first_with_code(subnet, code) {
        return Some(p);
    }
    if let Some(p) = first_with_code(existing, code) {
        return Some(p);
    }
    match first_with_code(&config.explicit_defaults, code) {
        Some(p) => Some(p),
        None => match host_default(config, pool, code) {
            Some(value) => Some(Parameter { code, value }),
            None => None,
        },
    }
}

/// The first parameter in `list` with `code`.
fn first_with_code(list: &[Parameter], code: u8) -> Option<Parameter> {
    let mut i = 0;
    while i < list.len() {
        if list[i].code == code {
            return Some(list[i].clone());
        }
        i += 1;
    }
    None
}

/// The values of the requested codes, first occurrence of each code, in
/// request order, configuration codes only; and the set of every code the
/// client requested. RFC 2131 section 4.3.1: a requested code without any
/// configured or Host Requirements value stays absent, so no later rule may
/// supply it either. Each distinct code is looked up once: a repeated code
/// is already decided.
#[allow(clippy::too_many_arguments)]
pub(super) fn take_requested(
    config: &ServerConfig,
    existing: &[Parameter],
    client: &[Parameter],
    class: &[Parameter],
    subnet: &[Parameter],
    pool: usize,
    requested: &[u8],
) -> (Vec<Parameter>, Codes) {
    let mut out = Vec::new();
    let mut asked = Codes::NONE;
    let mut i = 0;
    while i < requested.len() {
        take_code(
            config,
            existing,
            client,
            class,
            subnet,
            pool,
            requested[i],
            &mut out,
            &mut asked,
        );
        i += 1;
    }
    (out, asked)
}

/// The first request of a code takes it; its value joins the selection
/// when the code is a configuration code and it has one.
#[allow(clippy::too_many_arguments)]
fn take_code(
    config: &ServerConfig,
    existing: &[Parameter],
    client: &[Parameter],
    class: &[Parameter],
    subnet: &[Parameter],
    pool: usize,
    code: u8,
    out: &mut Vec<Parameter>,
    asked: &mut Codes,
) {
    if asked.has(code) {
        return;
    }
    asked.add(code);
    if !configuration_code(code) {
        return;
    }
    if let Some(p) = requested_value(config, existing, client, class, subnet, pool, code) {
        out.push(p);
    }
}

/// Whether the pool's Host Requirements defaults are left out of a list:
/// an existing binding's are (`selectParameters`), a table's are not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Defaults {
    Kept,
    Dropped,
}

/// Whether `p` joins the selection: its code is not taken (requested or
/// already chosen), it is a configuration code, and it is not a dropped
/// Host Requirements default.
fn wanted(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    taken: &Codes,
    p: &Parameter,
) -> bool {
    if taken.has(p.code) {
        return false;
    }
    if !configuration_code(p.code) {
        return false;
    }
    match defaults {
        Defaults::Kept => true,
        Defaults::Dropped => {
            if is_host_default(config, pool, p) {
                return false;
            }
            true
        }
    }
}

/// `firstParameters` of the selection and `list`: each parameter of `list`
/// that is `wanted` is appended and takes its code (RFC 2131 section
/// 4.3.1: an earlier rule is never overridden).
pub(super) fn take_first(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    list: &[Parameter],
    mut out: Vec<Parameter>,
    mut taken: Codes,
) -> (Vec<Parameter>, Codes) {
    let mut i = 0;
    while i < list.len() {
        take_one(config, pool, defaults, &list[i], &mut out, &mut taken);
        i += 1;
    }
    (out, taken)
}

/// `p` joins the selection and takes its code when it is `wanted`.
fn take_one(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    p: &Parameter,
    out: &mut Vec<Parameter>,
    taken: &mut Codes,
) {
    if wanted(config, pool, defaults, taken, p) {
        taken.add(p.code);
        out.push(p.clone());
    }
}

/// `lookupParameters` of the client table: the parameters of the first row
/// for `key`, none without one.
pub(super) fn client_parameters<'a>(
    rows: &'a [(ClientKey, Vec<Parameter>)],
    key: &ClientKey,
) -> &'a [Parameter] {
    let mut i = 0;
    while i < rows.len() {
        if same_key(&rows[i].0, key) {
            return &rows[i].1;
        }
        i += 1;
    }
    &[]
}

/// `lookupParameters` of the class table at the vendor class, exact octet
/// matching (RFC 2132 section 9.13); none without a class.
pub(super) fn class_parameters<'a>(
    rows: &'a [(Vec<u8>, Vec<Parameter>)],
    class: Option<&[u8]>,
) -> &'a [Parameter] {
    match class {
        None => &[],
        Some(class) => {
            let mut i = 0;
            while i < rows.len() {
                if crate::same(&rows[i].0, class) {
                    return &rows[i].1;
                }
                i += 1;
            }
            &[]
        }
    }
}

/// `lookupParameters` of the subnet table at `pool`.
pub(super) fn subnet_parameters(rows: &[(usize, Vec<Parameter>)], pool: usize) -> &[Parameter] {
    let mut i = 0;
    while i < rows.len() {
        if rows[i].0 == pool {
            return &rows[i].1;
        }
        i += 1;
    }
    &[]
}

/// `selectParameters` (RFC 2131 section 4.3.1, RFC 2132 sections 8.4 and
/// 9.13): the requested values first, then, for every code not requested,
/// the first value of the existing binding (less the pool's Host
/// Requirements defaults), the client's, the class's and the subnet's,
/// configuration codes only. `requested` is the parameter request list
/// (empty without one), `class` the vendor class and `key` the client key.
pub(super) fn select_parameters(
    config: &ServerConfig,
    existing: &[Parameter],
    requested: &[u8],
    class: Option<&[u8]>,
    key: &ClientKey,
    pool: usize,
) -> Vec<Parameter> {
    let client = client_parameters(&config.client_parameters, key);
    let class = class_parameters(&config.class_parameters, class);
    let subnet = subnet_parameters(&config.subnet_parameters, pool);
    let (out, taken) = take_requested(config, existing, client, class, subnet, pool, requested);
    let (out, taken) = take_first(config, pool, Defaults::Dropped, existing, out, taken);
    let (out, taken) = take_first(config, pool, Defaults::Kept, client, out, taken);
    let (out, taken) = take_first(config, pool, Defaults::Kept, class, out, taken);
    let (out, _) = take_first(config, pool, Defaults::Kept, subnet, out, taken);
    out
}

/// `optionOrder` (RFC 2132 sections 3.3 and 9.8): with a router option
/// present, the subnet mask moves to the front; the others keep their
/// order. The selection's codes are distinct, so there is at most one
/// subnet mask.
pub(super) fn option_order(ps: &mut [Parameter]) {
    if !has_code(ps, 3) {
        return;
    }
    if let Some(i) = position(ps, 1) {
        to_front(ps, i);
    }
}

/// Whether a parameter has `code`.
fn has_code(ps: &[Parameter], code: u8) -> bool {
    let mut i = 0;
    while i < ps.len() {
        if ps[i].code == code {
            return true;
        }
        i += 1;
    }
    false
}

/// The index of the first parameter with `code`.
fn position(ps: &[Parameter], code: u8) -> Option<usize> {
    let mut i = 0;
    while i < ps.len() {
        if ps[i].code == code {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Moves `ps[i]` to the front, the ones before it one place on.
fn to_front(ps: &mut [Parameter], i: usize) {
    let mut j = i;
    while j > 0 {
        ps.swap(j - 1, j);
        j -= 1;
    }
}

/// Whether a request selects the held offer `o` (`offerAgrees`): the
/// offer is for its client key, from the server it names, of the address
/// it requests.
fn selects(o: &HeldOffer, key: &ClientKey, server_id: Option<u32>, requested: Option<u32>) -> bool {
    let server_named = match server_id {
        Some(a) => a == o.message.server_id,
        None => false,
    };
    let address = match requested {
        Some(a) => a == o.address,
        None => false,
    };
    server_named & address && same_key(&o.key, key)
}

/// Whether the offered parameter `q` has `p`'s code and another value.
fn conflict(q: &Parameter, p: &Parameter) -> bool {
    (q.code == p.code) && !same_value(&q.value, &p.value)
}

/// Whether an offered parameter of `prior` conflicts with `p`, stopping at
/// the first.
fn conflicts(prior: &[Parameter], p: &Parameter) -> bool {
    let mut i = 0;
    while i < prior.len() {
        if conflict(&prior[i], p) {
            return true;
        }
        i += 1;
    }
    false
}

/// The parameters of `selection` that no parameter of `prior` conflicts
/// with, in order.
fn agreeing_with(prior: &[Parameter], selection: Vec<Parameter>) -> Vec<Parameter> {
    let mut kept = Vec::new();
    for p in selection {
        if !conflicts(prior, &p) {
            kept.push(p);
        }
    }
    kept
}

/// `filter (offerAgrees s request)` (RFC 2131 section 3.1): the selection
/// less every parameter that conflicts with a held offer the request
/// selects, so a DHCPACK never contradicts the DHCPOFFER it accepts.
pub(super) fn agreeing(
    offers: &[HeldOffer],
    key: &ClientKey,
    server_id: Option<u32>,
    requested: Option<u32>,
    selection: Vec<Parameter>,
) -> Vec<Parameter> {
    let mut kept = selection;
    let mut i = 0;
    while i < offers.len() {
        if selects(&offers[i], key, server_id, requested) {
            kept = agreeing_with(&offers[i].message.parameters, kept);
        }
        i += 1;
    }
    kept
}

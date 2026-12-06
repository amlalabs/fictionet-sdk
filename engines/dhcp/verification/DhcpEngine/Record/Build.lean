import FictionetEngineDhcp

/-! # One builder per native record the check values use

The check files (`Top/**/Check.lean`) run the code on concrete values that
no code builds. Each native record type they need has one builder here: a
function taking the fields that matter, with every other field defaulted to
a plain value (zero, `none`, `false`, empty). The check values are written
through these, so a field the Rust code adds changes the builder of its
type, not every check. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpBuild

/-- An entropy source answering `word` and `bounded` (both `0` by default). -/
def entropy {E : Type} (word : E → U64 → Result U32 := fun _ _ => ok 0#u32)
    (bounded : E → U64 → U64 → Result U64 := fun _ _ _ => ok 0#u64) : Entropy E :=
  { word, bounded }

/-- A span of an arena (empty at `0` by default). -/
@[simp] def span (start : Usize := 0#usize) (length : Usize := 0#usize) : server.config.Span :=
  { start, length }

/-- A host context (no link features, a 7200 s keepalive by default). -/
def hostContext (ethernet : Bool := false) (tcp_keepalive : Bool := false)
    (router_discovery : Bool := false) (multicast : Bool := false)
    (keepalive_interval_seconds : U32 := 7200#u32) : HostContext :=
  { ethernet, tcp_keepalive, router_discovery, multicast, keepalive_interval_seconds }

/-- A client configuration for the hardware address `chaddr`. -/
@[simp] def clientConfig (chaddr : Std.Array U8 16#usize) (htype : U8 := 1#u8) (hlen : U8 := 6#u8)
    (client_id : ClientId := ClientId.Absent) (prl : Option server.config.Span := none)
    (vendor_class : Option server.config.Span := none) (requested_ip : Option U32 := none)
    (requested_lease : Option Duration := none) (known_server : Option U32 := none)
    (maximum_size : U16 := 576#u16) (can_receive_unconfigured_unicast : Bool := false)
    (host : HostContext := HostContext.STANDARD)
    (acceptable_servers : Option server.config.Span := none)
    (required_offer_parameters : server.config.Span := span)
    (minimum_offer_lease : Duration := Duration.Seconds 0#u32)
    (collect_milliseconds : U64 := 0#u64) (request_attempts : U64 := 4#u64)
    (reboot_fallback : Bool := false) (transaction_identifiers : XidPolicy := XidPolicy.Random)
    (retransmission_identifiers : XidPolicy := XidPolicy.Reuse)
    (lease_seconds_min : U32 := 0#u32) (nak_backoff_milliseconds_max : U64 := 0#u64) :
    ClientConfig :=
  { htype, hlen, chaddr, client_id, prl, vendor_class, requested_ip, requested_lease,
    known_server, maximum_size, can_receive_unconfigured_unicast, host, acceptable_servers,
    required_offer_parameters, minimum_offer_lease, collect_milliseconds, request_attempts,
    reboot_fallback, transaction_identifiers, retransmission_identifiers, lease_seconds_min,
    nak_backoff_milliseconds_max }

/-- An empty queue of `N` slots. -/
def emptyQueue (T : Type) (N : Usize) : fictionet_core.queue.Queue T N :=
  { slots := Array.repeat N none, head := 0#usize, len := 0#usize }

/-- The four arenas of a client. -/
@[simp] def arenas {M V D W S : Type} (values : V) (defaults : D) (vendors : W) (scratch : S) :
    Arenas M V D W S :=
  { values, defaults, vendors, scratch }

/-- A client in phase `phase` on `config`, `index` and `arenas`: no offers,
outputs, lease or timers, every counter zero. -/
@[simp] def client {B M V D W S : Type} {OFFERS OUT : Usize} (config : ClientConfig)
    (index : dhcp.Index) (arenas : Arenas M V D W S)
    (phase : Phase := Phase.Init) (now : U64 := 0#u64) (next_at : Option U64 := none)
    (choose_at : Option U64 := none) (xid : U32 := 0#u32) (last_xid : Option U32 := none)
    (entropy_index : U64 := 0#u64) (tries : U64 := 0#u64) (started_at : U64 := 0#u64)
    (request_at : U64 := 0#u64) (discover_secs : U16 := 0#u16)
    (discover_destination : U32 := BROADCAST) (known_tried : Bool := false)
    (discover_sent : Bool := false) (reboot_rejected : Bool := false)
    (nak_backoff_ms : U64 := 0#u64)
    (inform_address : Option U32 := none) (previous_address : Option U32 := none)
    (offer_count : Usize := 0#usize) (lease : Option (Lease B) := none)
    (candidate : Option (Lease B) := none) (chosen : Option (Offer B) := none)
    (remembered : Option (Lease B) := none) (releasing : Option (Lease B) := none)
    (release_ahead : Usize := 0#usize)
    (offers : Std.Array (Option (Offer B)) OFFERS := Array.repeat OFFERS none)
    (outputs : fictionet_core.queue.Queue (Output B) OUT := emptyQueue (Output B) OUT)
    (host_rows : Codes := Codes.NONE) (fallback_broadcast : Bool := false)
    (fallback_mask : Option U32 := none) : Client B M V D W S OFFERS OUT :=
  { now, next_at, choose_at, phase, xid, last_xid, entropy_index, tries, started_at,
    request_at, discover_secs, discover_destination, known_tried, discover_sent,
    reboot_rejected, nak_backoff_ms, inform_address, previous_address, offer_count, lease,
    candidate, chosen, remembered, releasing, release_ahead, offers, outputs, config, host_rows,
    fallback_broadcast, fallback_mask, index, arenas }

/-- The configuration a lease gives: the address `address`, nothing else. -/
def configuration {B : Type} (address : U32) (source : Option (Received B) := none)
    (vendor : Bool := false) (covered : Codes := Codes.NONE) (broadcast : Option U32 := none) :
    Configuration B :=
  { address, source, vendor, covered, broadcast }

/-- A lease of `configuration` from `server`, taken at `origin`. -/
@[simp] def lease {B : Type} (configuration : Configuration B) (server : U32) (origin : U64 := 0#u64)
    (t1 : Option U64 := none) (t2 : Option U64 := none) (expires : Option U64 := none) :
    Lease B :=
  { configuration, server, origin, t1, t2, expires }

/-- The times of a lease from `server`. -/
def times (server : U32) (t1 : Option U64 := none) (t2 : Option U64 := none)
    (expires : Option U64 := none) : Times :=
  { server, t1, t2, expires }

/-- The lease facts of a reply (none by default). -/
@[simp] def facts (server_id : Option U32 := none) (lease_time : Option Duration := none)
    (renewal : Option Duration := none) (rebinding : Option Duration := none)
    (mask : Option U32 := none) : Facts :=
  { server_id, lease_time, renewal, rebinding, mask }

/-- A received message: its octets and their reading. -/
@[simp] def received {B : Type _} (payload : B) (reading : dhcp.Message) : Received B :=
  { payload, reading }

/-- An offer kept from `message`, from `server`. -/
@[simp] def offer {B : Type _} (message : Received B) (server : U32) (acceptable : Bool := true) :
    Offer B :=
  { message, server, acceptable }

/-- A send (a DHCPDISCOVER with every field zero, `none` or `false` by
default). -/
def send (kind : SendType := .Discover) (xid : U32 := 0#u32) (secs : U16 := 0#u16)
    (broadcast : Bool := false) (ciaddr : U32 := 0#u32) (server_id : Option U32 := none)
    (requested_ip : Option U32 := none) (lease_time : Option Duration := none)
    (prl : Prl := .Omitted) (extras : Bool := false) (diagnostic : Diagnostic := .None)
    (source : U32 := 0#u32) (destination : U32 := 0#u32) (link_broadcast : Bool := false) :
    Send :=
  { kind, xid, secs, broadcast, ciaddr, server_id, requested_ip, lease_time, prl, extras,
    diagnostic, source, destination, link_broadcast }

/-- A client layout of `scratch_bytes` scratch octets. -/
def layout (scratch_bytes : Usize) : Layout :=
  { scratch_bytes }

/-- A stored parameter entry (empty by default). -/
@[simp] def stored (code : U8 := 0#u8) (start : U16 := 0#u16) (length : U8 := 0#u8) : server.Stored :=
  { code, start, length }

/-- A declined row (address `0` at second `0` by default). -/
def declined (address : U32 := 0#u32) (at_s : U64 := 0#u64) : server.Declined :=
  { address, at_s }

/-- What a restore brought back. -/
@[simp] def restored (bindings : Usize := 0#usize) (declined : Usize := 0#usize) : server.Restored :=
  { bindings, declined }

/-- A client key (an empty hardware key by default). -/
@[simp] def key (kind : server.config.KeyKind := .Hardware) (htype : U8 := 0#u8)
    (length : Usize := 0#usize) (octets : Std.Array U8 255#usize := Array.repeat 255#usize 0#u8) :
    server.Key :=
  { kind, htype, length, octets }

end DhcpBuild

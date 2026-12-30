import DhcpEngine.Record.Address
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
    (client_id : Identifier := Identifier.Absent) (prl : Option server.config.Span := none)
    (vendor_class : Option server.config.Span := none)
    (requested_ip : Option core.net.ip_addr.Ipv4Addr := none)
    (requested_lease : Option Duration := none)
    (known_server : Option core.net.ip_addr.Ipv4Addr := none)
    (maximum_size : U16 := 576#u16) (can_receive_unconfigured_unicast : Bool := false)
    (host : HostContext := HostContext.STANDARD)
    (acceptable_servers : Option server.config.Span := none)
    (required_offer_parameters : server.config.Span := span)
    (defaults : server.config.Span := span)
    (minimum_offer_lease : Duration := Duration.Seconds 0#u32)
    (collect_milliseconds : U64 := 0#u64) (request_attempts : U64 := 4#u64)
    (reboot_fallback : Bool := false) (sequential_identifiers : Bool := false)
    (new_identifier_on_retry : Bool := false)
    (lease_seconds_min : U32 := 0#u32) (nak_backoff_milliseconds_max : U64 := 0#u64) :
    ClientConfig :=
  { opened := 0#u64, htype, hlen, chaddr, client_id, prl, vendor_class, requested_ip, requested_lease,
    known_server, maximum_size, can_receive_unconfigured_unicast, host, acceptable_servers,
    required_offer_parameters, defaults, minimum_offer_lease, collect_milliseconds, request_attempts,
    reboot_fallback, sequential_identifiers, new_identifier_on_retry, lease_seconds_min,
    nak_backoff_milliseconds_max }

/-- The settings of a client whose hardware address is `hardware`, with the
defaults of `Client::builder`. -/
@[simp] def settings (hardware : Hardware) : setup.Settings :=
  { hardware, client_id := .Absent, request_list := none, vendor_class := none
    recognized_vendors := Slice.from [] (by simp), requested_address := none
    requested_lease := none, known_server := none, message_bytes := 576#u16
    hears_unicast_unconfigured := false, host := HostContext.STANDARD
    defaults := Slice.from [] (by simp), accept_servers := none
    require_options := Slice.from [] (by simp), lease_least := .Ends ⟨0#u64, 0#u32, by decide⟩
    collect_offers := { seconds := 0#u64, nanoseconds := 0#u32 }, request_attempts := 4#u64
    reboot_fallback := true, sequential_identifiers := false, new_identifier_on_retry := false
    bound_lease_least := { seconds := 20#u64, nanoseconds := 0#u32 }
    nak_backoff_most := { seconds := 60#u64, nanoseconds := 0#u32 } }

/-- An empty queue in the memory `slots`. -/
def emptyQueue {T S : Type} (slots : S) : fictionet_core.queue.Ring T S :=
  { slots, head := 0#usize, len := 0#usize, marker := () }

/-- The memory of a client. -/
@[simp] def arenas {B M O Q V W S : Type} (offers : O) (outputs : Q) (values : V) (vendors : W)
    (scratch : S) : Arenas B M O Q V W S :=
  { offers, outputs, values, vendors, scratch }

/-- A client in phase `phase` on `config`, `index` and `arenas`: no offers,
outputs, lease or timers, every counter zero. -/
@[simp] def client {B M O Q V W S : Type} (config : ClientConfig)
    (index : dhcp.Index) (arenas : Arenas B M O Q V W S)
    (phase : Phase := Phase.Init) (now : U64 := 0#u64) (next_at : Option U64 := none)
    (choose_at : Option U64 := none) (xid : U32 := 0#u32) (last_xid : Option U32 := none)
    (entropy_index : U64 := 0#u64) (tries : U64 := 0#u64) (started_at : U64 := 0#u64)
    (request_at : U64 := 0#u64) (discover_secs : U16 := 0#u16)
    (discover_destination : core.net.ip_addr.Ipv4Addr := DhcpAddress.broadcast)
    (known_tried : Bool := false)
    (discover_sent : Bool := false) (reboot_rejected : Bool := false)
    (nak_backoff_ms : U64 := 0#u64)
    (inform_address : Option core.net.ip_addr.Ipv4Addr := none)
    (previous_address : Option core.net.ip_addr.Ipv4Addr := none)
    (offer_count : Usize := 0#usize) (lease : Option (Lease B) := none)
    (candidate : Option (Lease B) := none) (chosen : Option (Offer B) := none)
    (remembered : Option (Lease B) := none) (releasing : Option (Lease B) := none)
    (release_ahead : Usize := 0#usize)
    (host_rows : Codes := Codes.NONE) (fallback_broadcast : Bool := false)
    (fallback_mask : Option U32 := none) : Client B M O Q V W S :=
  { now, next_at, choose_at, phase, xid, last_xid, entropy_index, tries, started_at,
    request_at, discover_secs, discover_destination, known_tried, discover_sent,
    reboot_rejected, nak_backoff_ms, inform_address, previous_address, offer_count, lease,
    candidate, chosen, remembered, releasing, release_ahead, config, host_rows,
    fallback_broadcast, fallback_mask, index, offers := arenas.offers,
    outputs := emptyQueue arenas.outputs, values := arenas.values, vendors := arenas.vendors,
    scratch := arenas.scratch }

/-- The configuration a lease gives: the address `address`, nothing else. -/
def configuration {B : Type} (address : core.net.ip_addr.Ipv4Addr)
    (source : Option (Received B) := none)
    (vendor : Bool := false) (covered : Codes := Codes.NONE)
    (broadcast : Option core.net.ip_addr.Ipv4Addr := none) :
    Configuration B :=
  { address, source, vendor, covered, broadcast }

/-- A lease of `configuration` from `server`, taken at `origin`. -/
@[simp] def lease {B : Type} (configuration : Configuration B) (server : core.net.ip_addr.Ipv4Addr)
    (origin : U64 := 0#u64)
    (t1 : Option U64 := none) (t2 : Option U64 := none) (expires : Option U64 := none) :
    Lease B :=
  { configuration, server, origin, t1, t2, expires }

/-- The times of a lease from `server`. -/
def times (server : core.net.ip_addr.Ipv4Addr) (t1 : Option U64 := none) (t2 : Option U64 := none)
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
@[simp] def offer {B : Type _} (message : Received B)
    (server : core.net.ip_addr.Ipv4Addr) : Offer B :=
  { message, server }

/-- A send (a DHCPDISCOVER with every field zero, `none` or `false` by
default). -/
def send (kind : SendType := .Discover) (xid : U32 := 0#u32) (secs : U16 := 0#u16)
    (broadcast : Bool := false) (ciaddr : core.net.ip_addr.Ipv4Addr := DhcpAddress.unspecified)
    (server_id : Option core.net.ip_addr.Ipv4Addr := none)
    (requested_ip : Option core.net.ip_addr.Ipv4Addr := none) (lease_time : Option Duration := none)
    (prl : Prl := .Omitted) (extras : Bool := false) (diagnostic : Diagnostic := .None)
    (source : core.net.ip_addr.Ipv4Addr := DhcpAddress.unspecified)
    (destination : core.net.ip_addr.Ipv4Addr := DhcpAddress.unspecified)
    (link_broadcast : Bool := false) :
    Send :=
  { kind, xid, secs, broadcast, ciaddr, server_id, requested_ip, lease_time, prl, extras,
    diagnostic, source, destination, link_broadcast }

/-- A stored parameter entry (empty by default). -/
@[simp] def stored (code : U8 := 0#u8) (start : U16 := 0#u16) (length : U8 := 0#u8) : server.Stored :=
  { code, start, length }

/-- A declined row (address `0` at second `0` by default). -/
def declined (address : core.net.ip_addr.Ipv4Addr := DhcpAddress.unspecified)
    (at_s : U64 := 0#u64) : server.Declined :=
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

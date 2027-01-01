import Ip.Spec.HostPaths

/-! # Named views of `rfc/ip` host paths

Views of the path and send rules of `Ip.Spec.HostPaths`: `CacheAfterSend`,
`Ipv4Built`, `Ipv6Built`, `PathForgotten`, `PathUpdated`, `PmtuRaised`,
`Redirected` and `Replaceable`. Each view is a structure with one named field
per conjunct of the spec's definition, in the spec's order and with the spec's
text, and the two theorems between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation Ipv4HostMaySend Ipv4Option
  Ipv4OriginatedOptions frameIpv4Options interpretAll)

/-- The facts of `CacheAfterSend` (RFC 1122 3.3.1.2), by name. -/
structure CacheAfterSendFields (cfg : HostConfig) (st : HostPaths) (k : PathKey)
    (hop : List UInt8) (st' : HostPaths) : Prop where
  failed_eq : st'.failed = st.failed
  positive_eq : st'.positive = st.positive
  paths_eq : st'.paths = st.paths
  routes_from : (∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, hop, none⟩)
  route_cached : (direct cfg k.ipv6 k.source k.destination = false →
    st'.route k = some (((st.route k).filter (decide <| ·.gateway = hop)).getD ⟨k, hop, none⟩))

/-- `CacheAfterSend`, read by name. -/
theorem CacheAfterSend.fields {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    {st' : HostPaths}
    (hview : CacheAfterSend cfg st k hop st') :
    CacheAfterSendFields cfg st k hop st' := by
  obtain ⟨x_failed_eq, x_positive_eq, x_paths_eq, x_routes_from, x_route_cached⟩ := hview
  exact ⟨x_failed_eq, x_positive_eq, x_paths_eq, x_routes_from, x_route_cached⟩

/-- `CacheAfterSend`, from its named facts. -/
theorem CacheAfterSendFields.spec {cfg : HostConfig} {st : HostPaths} {k : PathKey}
    {hop : List UInt8} {st' : HostPaths}
    (hview : CacheAfterSendFields cfg st k hop st') :
    CacheAfterSend cfg st k hop st' := by
  obtain ⟨x_failed_eq, x_positive_eq, x_paths_eq, x_routes_from, x_route_cached⟩ := hview
  exact ⟨x_failed_eq, x_positive_eq, x_paths_eq, x_routes_from, x_route_cached⟩

/-- A send along the entry the path has, or on-link, changes nothing. -/
theorem cacheAfterSend_same {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    (held : direct cfg k.ipv6 k.source k.destination = false → ∃ e, st.route k = some e ∧ e.gateway = hop) :
    CacheAfterSend cfg st k hop st :=
  ⟨rfl, rfl, rfl, fun _ => .inl, fun remote => by
    obtain ⟨e, found, rfl⟩ := held remote
    rw [found, Option.filter_some, decide_eq_true rfl]; rfl⟩

/-- A send puts the entry of its hop first, where the path's entry is that one or none. -/
theorem cacheAfterSend_put {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    (plain : ∀ e, st.route k = some e → e = ⟨k, hop, none⟩) :
    CacheAfterSend cfg st k hop { st with routes := ⟨k, hop, none⟩ :: st.routes } := by
  refine ⟨rfl, rfl, rfl, fun e member => (List.mem_cons.mp member).symm, fun _ => ?_⟩
  cases found : st.route k with
  | none => simp [HostPaths.route]
  | some e => simp [HostPaths.route, plain e found, Option.filter]

/-- The facts of `Ipv4Built` (RFC 791 3.2 SEND, RFC 1122 3.2.1), by name. -/
structure Ipv4BuiltFields (cfg : HostConfig) (clockMs : Nat) (req : Send) (d : Ipv4Datagram)
    (floorHeld : Bool := false) : Prop where
  ipv4 : req.ipv6 = false
  source_len : req.source.length = 4
  destination_len : req.destination.length = 4
  src_eq : d.header.src = addr4 req.source
  dst_eq : d.header.dst = addr4 req.destination
  protocol_eq : d.header.protocol.toNat = req.protocol
  tos_eq : d.header.tos.toNat = req.tos
  ttl_eq : d.header.ttl.toNat = req.hopLimit.getD cfg.defaultTtl
  df_honored : d.header.df = req.df4 floorHeld
  mf_clear : d.header.mf = false
  offset_zero : d.header.fragmentOffset.toNat = 0
  payload_eq : d.payload = req.payload
  options : (∃ supplied time, requestOptions4 req.options = some supplied ∧
                  Ipv4OriginatedOptions (addr4 req.source) clockMs time supplied d.header.options)
  total_length : d.header.totalLength.toNat = 20 + req.options.length + req.payload.length
  encodes : (∃ b, Ipv4Encodes d b)
  may_send : Ipv4HostMaySend (hostAddresses cfg) req.initializing true
                   false d

/-- `Ipv4Built`, read by name. -/
theorem Ipv4Built.fields {cfg : HostConfig} {clockMs : Nat} {req : Send} {d : Ipv4Datagram}
    {floorHeld : Bool}
    (hview : Ipv4Built cfg clockMs req d floorHeld) :
    Ipv4BuiltFields cfg clockMs req d floorHeld := by
  obtain ⟨x_ipv4, x_source_len, x_destination_len, x_src_eq, x_dst_eq, x_protocol_eq, x_tos_eq,
      x_ttl_eq, x_df_honored, x_mf_clear, x_offset_zero, x_payload_eq, x_options, x_total, x_encodes,
      x_may_send⟩ := hview
  exact ⟨x_ipv4, x_source_len, x_destination_len, x_src_eq, x_dst_eq, x_protocol_eq, x_tos_eq,
      x_ttl_eq, x_df_honored, x_mf_clear, x_offset_zero, x_payload_eq, x_options, x_total, x_encodes,
      x_may_send⟩

/-- `Ipv4Built`, from its named facts. -/
theorem Ipv4BuiltFields.spec {cfg : HostConfig} {clockMs : Nat} {req : Send} {d : Ipv4Datagram}
    {floorHeld : Bool}
    (hview : Ipv4BuiltFields cfg clockMs req d floorHeld) :
    Ipv4Built cfg clockMs req d floorHeld := by
  obtain ⟨x_ipv4, x_source_len, x_destination_len, x_src_eq, x_dst_eq, x_protocol_eq, x_tos_eq,
      x_ttl_eq, x_df_honored, x_mf_clear, x_offset_zero, x_payload_eq, x_options, x_total, x_encodes,
      x_may_send⟩ := hview
  exact ⟨x_ipv4, x_source_len, x_destination_len, x_src_eq, x_dst_eq, x_protocol_eq, x_tos_eq,
      x_ttl_eq, x_df_honored, x_mf_clear, x_offset_zero, x_payload_eq, x_options, x_total, x_encodes,
      x_may_send⟩

/-- The facts of `Ipv6Built` (RFC 8200 3, RFC 4291 2.5.2), by name. -/
structure Ipv6BuiltFields (cfg : HostConfig) (req : Send) (f : StackBoundary.Frame)
    (pk : FictionetSpec.Ip.Ipv6Packet) (off : Nat) : Prop where
  ipv6 : req.ipv6 = true
  source_len : req.source.length = 16
  destination_len : req.destination.length = 16
  unspecified_initializing : (unspecified6 req.source = true → Initialization6Send req = true)
  encodes : FictionetSpec.Ip.Ipv6Encodes (protocolConfig6 cfg) pk f.bytes
  may_send : FictionetSpec.Ip.Ipv6NodeMaySend (nodeAddresses cfg) true pk.header
  tail_upper : pk.tail = .upper req.protocol off
  options_eq : slice f.bytes 40 (off - 40) = req.options
  no_options : (req.options = [] → pk.exts = [] ∧ off = 40)
  src_eq : pk.header.src = addr6 req.source
  dst_eq : pk.header.dst = addr6 req.destination
  tos_eq : pk.header.trafficClass.toNat = req.tos
  hop_limit_eq : pk.header.hopLimit.toNat = req.hopLimit.getD cfg.defaultHopLimit
  payload_eq : pk.body = req.payload
  frame_tos : f.tos = req.tos

/-- `Ipv6Built`, read by name. -/
theorem Ipv6Built.fields {cfg : HostConfig} {req : Send} {f : StackBoundary.Frame}
    (hview : Ipv6Built cfg req f) :
    ∃ (pk : FictionetSpec.Ip.Ipv6Packet) (off : Nat), Ipv6BuiltFields cfg req f pk off := by
  obtain ⟨x_ipv6, x_source_len, x_destination_len, x_unspecified_initializing, x_pk, x_off,
      x_encodes, x_may_send, x_tail_upper, x_options_eq, x_no_options, x_src_eq, x_dst_eq,
      x_tos_eq, x_hop_limit_eq, x_payload_eq, x_frame_tos⟩ := hview
  exact ⟨x_pk, x_off, x_ipv6, x_source_len, x_destination_len, x_unspecified_initializing,
      x_encodes, x_may_send, x_tail_upper, x_options_eq, x_no_options, x_src_eq, x_dst_eq,
      x_tos_eq, x_hop_limit_eq, x_payload_eq, x_frame_tos⟩

/-- `Ipv6Built`, from its named facts. -/
theorem Ipv6BuiltFields.spec {cfg : HostConfig} {req : Send} {f : StackBoundary.Frame}
    {pk : FictionetSpec.Ip.Ipv6Packet} {off : Nat}
    (hview : Ipv6BuiltFields cfg req f pk off) :
    Ipv6Built cfg req f := by
  obtain ⟨x_ipv6, x_source_len, x_destination_len, x_unspecified_initializing, x_encodes,
      x_may_send, x_tail_upper, x_options_eq, x_no_options, x_src_eq, x_dst_eq, x_tos_eq,
      x_hop_limit_eq, x_payload_eq, x_frame_tos⟩ := hview
  exact ⟨x_ipv6, x_source_len, x_destination_len, x_unspecified_initializing, pk, off, x_encodes,
      x_may_send, x_tail_upper, x_options_eq, x_no_options, x_src_eq, x_dst_eq, x_tos_eq,
      x_hop_limit_eq, x_payload_eq, x_frame_tos⟩

/-- The facts of `PathForgotten` (RFC 1191 6.3, RFC 8201 4), by name. -/
structure PathForgottenFields (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (st' : HostPaths) : Prop where
  increase_allowed : IncreaseAllowed cfg st now k
  pmtu_forgotten : st'.pmtuOf cfg k = none
  others_kept : (∀ k', k' ≠ pmtuKey cfg k → st'.pathOf k' = st.pathOf k')
  routes_eq : st'.routes = st.routes
  failed_eq : st'.failed = st.failed
  positive_eq : st'.positive = st.positive

/-- `PathForgotten`, read by name. -/
theorem PathForgotten.fields {cfg : HostConfig} {st : HostPaths} {now : Nat} {k : PathKey}
    {st' : HostPaths}
    (hview : PathForgotten cfg st now k st') :
    PathForgottenFields cfg st now k st' := by
  obtain ⟨x_increase_allowed, x_pmtu_forgotten, x_others_kept, x_routes_eq, x_failed_eq,
      x_positive_eq⟩ := hview
  exact ⟨x_increase_allowed, x_pmtu_forgotten, x_others_kept, x_routes_eq, x_failed_eq,
      x_positive_eq⟩

/-- `PathForgotten`, from its named facts. -/
theorem PathForgottenFields.spec {cfg : HostConfig} {st : HostPaths} {now : Nat} {k : PathKey}
    {st' : HostPaths}
    (hview : PathForgottenFields cfg st now k st') :
    PathForgotten cfg st now k st' := by
  obtain ⟨x_increase_allowed, x_pmtu_forgotten, x_others_kept, x_routes_eq, x_failed_eq,
      x_positive_eq⟩ := hview
  exact ⟨x_increase_allowed, x_pmtu_forgotten, x_others_kept, x_routes_eq, x_failed_eq,
      x_positive_eq⟩

/-- The facts of `PathUpdated`, by name. -/
structure PathUpdatedFields (st : HostPaths) (e : PathEntry) (st' : HostPaths) : Prop where
  entry_set : st'.pathOf e.key = some e
  others_kept : (∀ k, k ≠ e.key → st'.pathOf k = st.pathOf k)
  routes_eq : st'.routes = st.routes
  failed_eq : st'.failed = st.failed
  positive_eq : st'.positive = st.positive

/-- `PathUpdated`, read by name. -/
theorem PathUpdated.fields {st : HostPaths} {e : PathEntry} {st' : HostPaths}
    (hview : PathUpdated st e st') :
    PathUpdatedFields st e st' := by
  obtain ⟨x_entry_set, x_others_kept, x_routes_eq, x_failed_eq, x_positive_eq⟩ := hview
  exact ⟨x_entry_set, x_others_kept, x_routes_eq, x_failed_eq, x_positive_eq⟩

/-- `PathUpdated`, from its named facts. -/
theorem PathUpdatedFields.spec {st : HostPaths} {e : PathEntry} {st' : HostPaths}
    (hview : PathUpdatedFields st e st') :
    PathUpdated st e st' := by
  obtain ⟨x_entry_set, x_others_kept, x_routes_eq, x_failed_eq, x_positive_eq⟩ := hview
  exact ⟨x_entry_set, x_others_kept, x_routes_eq, x_failed_eq, x_positive_eq⟩

/-- The facts of `PmtuRaised` (RFC 1191 6.3, RFC 8201 4), by name. -/
structure PmtuRaisedFields (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (pmtu : Nat) (st' : HostPaths) : Prop where
  discovers : discovers cfg k.ipv6 = true
  increase_allowed : IncreaseAllowed cfg st now k
  raises : st.estimate cfg k < pmtu
  le_first_hop : pmtu ≤ firstHopMtu cfg k.ipv6
  updated : PathUpdated st ⟨pmtuKey cfg k, pmtu, (st.pmtuOf cfg k).bind PathEntry.tooBigAt, some now, false⟩ st'

/-- `PmtuRaised`, read by name. -/
theorem PmtuRaised.fields {cfg : HostConfig} {st : HostPaths} {now : Nat} {k : PathKey}
    {pmtu : Nat} {st' : HostPaths}
    (hview : PmtuRaised cfg st now k pmtu st') :
    PmtuRaisedFields cfg st now k pmtu st' := by
  obtain ⟨x_discovers, x_increase_allowed, x_raises, x_le_first_hop, x_updated⟩ := hview
  exact ⟨x_discovers, x_increase_allowed, x_raises, x_le_first_hop, x_updated⟩

/-- `PmtuRaised`, from its named facts. -/
theorem PmtuRaisedFields.spec {cfg : HostConfig} {st : HostPaths} {now : Nat} {k : PathKey}
    {pmtu : Nat} {st' : HostPaths}
    (hview : PmtuRaisedFields cfg st now k pmtu st') :
    PmtuRaised cfg st now k pmtu st' := by
  obtain ⟨x_discovers, x_increase_allowed, x_raises, x_le_first_hop, x_updated⟩ := hview
  exact ⟨x_discovers, x_increase_allowed, x_raises, x_le_first_hop, x_updated⟩

/-- The facts of `Redirected` (RFC 1122 3.2.2.2, 3.3.1.2), by name; `own` is the gateway in whose place the entry
stands. -/
structure RedirectedFields (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey) (g : List UInt8)
    (st' : HostPaths) (own : List UInt8) : Prop where
  marked : MarkedFor cfg st sender k own
  route_set : st'.route k = some ⟨k, g, some own⟩
  routes_from : (∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, g, some own⟩)
  failed_eq : st'.failed = st.failed
  paths_eq : st'.paths = st.paths
  positive_kept : (st'.positive = st.positive ∨ st'.positive = sender :: st.positive)

/-- `Redirected`, from its named facts. -/
theorem RedirectedFields.spec {cfg : HostConfig} {st : HostPaths} {sender : List UInt8} {k : PathKey}
    {g : List UInt8} {st' : HostPaths} {own : List UInt8}
    (hview : RedirectedFields cfg st sender k g st' own) :
    Redirected cfg st sender k g st' :=
  ⟨⟨own, hview.marked, hview.route_set, hview.routes_from⟩, hview.failed_eq, hview.paths_eq, hview.positive_kept⟩

/-- The facts of `Replaceable` (RFC 1122 3.3.1.4), by name. -/
structure ReplaceableFields (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) (g : List UInt8)
    (d : List UInt8) : Prop where
  ipv4 : ipv6 = false
  gateway_failed : g ∈ st.failed
  alternative_listed : d ∈ cfg.gateways4
  alternative_live : d ∉ st.failed

/-- `Replaceable`, read by name. -/
theorem Replaceable.fields {cfg : HostConfig} {st : HostPaths} {ipv6 : Bool} {g : List UInt8}
    (hview : Replaceable cfg st ipv6 g) :
    ∃ (d : List UInt8), ReplaceableFields cfg st ipv6 g d := by
  obtain ⟨x_ipv4, x_gateway_failed, x_d, x_alternative_listed, x_alternative_live⟩ := hview
  exact ⟨x_d, x_ipv4, x_gateway_failed, x_alternative_listed, x_alternative_live⟩

/-- `Replaceable`, from its named facts. -/
theorem ReplaceableFields.spec {cfg : HostConfig} {st : HostPaths} {ipv6 : Bool} {g : List UInt8}
    {d : List UInt8}
    (hview : ReplaceableFields cfg st ipv6 g d) :
    Replaceable cfg st ipv6 g := by
  obtain ⟨x_ipv4, x_gateway_failed, x_alternative_listed, x_alternative_live⟩ := hview
  exact ⟨x_ipv4, x_gateway_failed, d, x_alternative_listed, x_alternative_live⟩

/-- A route cache may take up any path that was sent on. -/
theorem cacheAfterSend_exists (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8) :
    ∃ entries, CacheAfterSend cfg st k hop { st with routes := entries } := by
  cases found : (st.route k).filter (decide <| ·.gateway = hop) with
  | none =>
    exact ⟨⟨k, hop, none⟩ :: st.routes, rfl, rfl, rfl, fun _ member => (List.mem_cons.mp member).symm, fun _ => by
      rw [found]; simp [HostPaths.route]⟩
  | some e =>
    exact ⟨st.routes, rfl, rfl, rfl, fun _ => .inl, fun _ => by
      rw [found]; exact (Option.filter_eq_some_iff.mp found).1⟩

end FictionetSpec.Ip.Host

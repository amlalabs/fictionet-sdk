module

public import AddressesRoutes

@[expose] public section

namespace AddressesRoutes

namespace Examples

/-- RFC 1122 3.2.1.3(a): source zero remains usable regardless of broadcast choices. -/
theorem zero_not_broadcast_source (host : Host4) :
    broadcastSource4 host 0#32 = false := by
  simp [broadcastSource4]

theorem initialization_send (host : Host4) :
    MaySend4 host true true true 0#32 0xffffffff#32 := by
  simp [MaySend4, zero_not_broadcast_source, thisNetwork4, broadcast4, classify]

theorem initialization_receive (host : Host4) :
    Receive4 host true 0#32 0xffffffff#32 true := by
  simp [Receive4, Destined4, zero_not_broadcast_source, broadcast4, classify]

theorem zero_source_requires_initialization (host : Host4)
    (outside linkBroadcast : Bool) (destination : BitVec 32) :
    ¬ MaySend4 host false outside linkBroadcast 0#32 destination := by
  simp [MaySend4, thisNetwork4]

/-- RFC 1122 3.3.6: receive recognition and the send form are separate settings.
`standardHost4` recognizes and sends only the -1 forms. `recommendedHost4` is the
RFC's recommended setup: it recognizes the 0 forms and keeps the default -1 send
form. `legacyHost4` also chose the 0 send form. -/
def standardHost4 : Host4 :=
  { own := [0xc0000201#32], directedBroadcast := [0xc00002ff#32], groups := [] }
def recommendedHost4 : Host4 :=
  { standardHost4 with directedBroadcast := [0#32, 0xc0000200#32, 0xc00002ff#32] }
def legacyHost4 : Host4 := { recommendedHost4 with zeroFormSend := true }

/-- RFC 1122 3.3.6: the send option defaults to the standard (-1) form. -/
example : standardHost4.zeroFormSend = false ∧ recommendedHost4.zeroFormSend = false := by
  decide

theorem legacy_zero_send :
    MaySend4 legacyHost4 false true true 0xc0000201#32 0#32 := by decide

/-- RFC 1122 3.3.6: a 0-form directed broadcast is an ordinary destination
outside this network; the send option governs only {0,0}. -/
theorem legacy_directed_zero_send :
    MaySend4 legacyHost4 false true true 0xc0000201#32 0xc0000200#32 := by decide

/-- RFC 1122 3.2.1.3(a), 3.3.6: the recommended setup accepts {0,0} on receive
and sends the -1 form, and the spec never permits it to send to {0,0}. Before
the send form was separated from recognition, listing 0.0.0.0 for receive made
this send permitted; this theorem keeps that counterexample rejected. -/
theorem recommended_zero_recognized_not_sent :
    Receive4 recommendedHost4 true 0xc0000202#32 0#32 true ∧
    ¬ MaySend4 recommendedHost4 false true true 0xc0000201#32 0#32 ∧
    ¬ MaySend4 recommendedHost4 true true true 0#32 0#32 ∧
    MaySend4 recommendedHost4 false true true 0xc0000201#32 0xffffffff#32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Receive4
    decide
  · decide
  · decide
  · decide

/-- RFC 1122 3.3.6: choosing the 0 send form does not require recognizing
{0,0} on receive; the two settings are independent. -/
theorem zero_send_without_recognition :
    MaySend4 { standardHost4 with zeroFormSend := true } false true true
      0xc0000201#32 0#32 ∧
    Receive4 { standardHost4 with zeroFormSend := true } true 0xc0000202#32 0#32 false := by
  unfold Receive4
  decide

theorem legacy_zero_receive :
    Receive4 legacyHost4 true 0xc0000202#32 0#32 true := by
  unfold Receive4
  decide

theorem legacy_zero_initialization :
    MaySend4 legacyHost4 true true true 0#32 0#32 ∧
    Receive4 legacyHost4 true 0#32 0#32 true := by
  unfold Receive4
  decide

theorem unconfigured_zero_rejected :
    ¬ MaySend4 standardHost4 false true true 0xc0000201#32 0#32 ∧
    Receive4 standardHost4 true 0xc0000202#32 0#32 false := by
  unfold Receive4
  decide

theorem nonzero_this_network_destination_rejected :
    ¬ MaySend4 { legacyHost4 with directedBroadcast := [7#32] }
      false true true 0xc0000201#32 7#32 := by decide

theorem nonzero_initialization_source :
    MaySend4 legacyHost4 true true true 7#32 0xffffffff#32 ∧
    Receive4 legacyHost4 true 7#32 0xffffffff#32 true := by
  unfold Receive4
  decide

theorem directed_broadcast_sources_rejected :
    ∀ source ∈ [0xc0000200#32, 0xc00002ff#32, 0xffffffff#32],
      ¬ MaySend4 { legacyHost4 with own := [source] }
        true true true source 0xffffffff#32 ∧
      Receive4 legacyHost4 true source 0xffffffff#32 false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩ <;> unfold Receive4 <;> decide

/-- RFC 4632 5.2: the parent's 192.168.0.0/16 leads upward. -/
def parent : Route Nat := ⟨⟨.v4 0xc0a80000#32, ⟨16, by decide⟩⟩, .forward 1⟩

/-- RFC 4632 5.2: the child's aggregate 192.168.64.0/19 prevents a loop. -/
def aggregate : Route Nat := ⟨⟨.v4 0xc0a84000#32, ⟨19, by decide⟩⟩, .discard⟩

/-- RFC 4632 5.2: when 192.168.65.0/24 is reachable, its route is more specific. -/
def specific : Route Nat := ⟨⟨.v4 0xc0a84100#32, ⟨24, by decide⟩⟩, .forward 2⟩

/-- RFC 4632 5.2's loss-of-connectivity example must discard 192.168.65.1. -/
theorem aggregate_hole : LongestMatch [parent, aggregate] (.v4 0xc0a84101#32)
    (some aggregate) := by decide

theorem aggregate_no_fallback : ¬ LongestMatch [parent, aggregate] (.v4 0xc0a84101#32)
    (some parent) := by decide

theorem safe_aggregate (destination : Address) :
    AggregateSafe aggregate.destinationPrefix destination (some aggregate) := by
  intro _
  exact Or.inl rfl

/-- RFC 4632 5.2: an explicit discard is retained after losing more specifics. -/
theorem aggregate_after_specific_loss : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some aggregate) (some aggregate) := by decide

/-- RFC 4632 5.1 rule 2: without an explicit discard, a guard discards the hole. -/
theorem aggregate_without_discard : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some parent) none := by decide

theorem rejects_aggregate_hole : ¬ AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some parent) (some parent) := by decide

theorem rejects_aggregate_forwarding_tie : ¬ AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some { aggregate with action := .forward 3 })
    (some { aggregate with action := .forward 3 }) := by decide

/-- Explicitly withdrawing the generated aggregate removes its discard duty. -/
theorem permits_aggregate_withdrawal : AggregateSelection []
    (.v4 0xc0a84101#32) (some parent) (some parent) := by decide

theorem outside_aggregate_keeps_parent : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a80101#32) (some parent) (some parent) := by decide

/-- The aggregate wrapper still refuses configurations above its capacity. -/
theorem rejects_aggregate_over_capacity {S : Type} {table : RouteOperations S Nat}
    {ops : AggregateOperations table} (obligations : AggregateObligations 1 ops) :
    ops.configure [aggregate.destinationPrefix] [parent, aggregate] = .ok none := by
  obtain ⟨result, actual, config⟩ :=
    obligations.configure [aggregate.destinationPrefix] [parent, aggregate]
  cases result with
  | none => exact actual
  | some s => exact False.elim (by simpa using config.1)

/-- RFC 4632 5.1: two forwarding /20 routes fully cover the generated /19. -/
def lowerHalf : Route Nat := ⟨⟨.v4 0xc0a84000#32, ⟨20, by decide⟩⟩, .forward 2⟩
def upperHalf : Route Nat := ⟨⟨.v4 0xc0a85000#32, ⟨20, by decide⟩⟩, .forward 3⟩

theorem covered_aggregate_capacity : [lowerHalf, upperHalf].length ≤ 2 := by decide

theorem covered_aggregate_lower :
    LongestMatch [lowerHalf, upperHalf] (.v4 0xc0a84000#32) (some lowerHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a84000#32)
      (some lowerHalf) (some lowerHalf) := by decide

theorem covered_aggregate_upper :
    LongestMatch [lowerHalf, upperHalf] (.v4 0xc0a85fff#32) (some upperHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a85fff#32)
      (some upperHalf) (some upperHalf) := by decide

/-- Losing half of the coverage still cannot expose the parent's route. -/
theorem coverage_loss_discards :
    LongestMatch [parent, lowerHalf] (.v4 0xc0a85001#32) (some parent) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a85001#32)
      (some parent) none := by decide

theorem covered_specific_forwarding (destination : Address) :
    AggregateSelection [aggregate.destinationPrefix] destination (some lowerHalf) (some lowerHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] destination (some upperHalf) (some upperHalf) := by
  constructor <;> simp [AggregateSelection, AggregateSafe, aggregate, lowerHalf, upperHalf]

/-- Every address in the /19 has a forwarding match in one of the two /20s. -/
theorem covered_aggregate (destination : BitVec 32)
    (inside : contains aggregate.destinationPrefix (.v4 destination) = true) :
    ∃ result, LongestMatch [lowerHalf, upperHalf] (.v4 destination) result ∧
      AggregateSelection [aggregate.destinationPrefix] (.v4 destination) result result := by
  have coverage : contains lowerHalf.destinationPrefix (.v4 destination) = true ∨
      contains upperHalf.destinationPrefix (.v4 destination) = true := by
    simp [contains, aggregate, lowerHalf, upperHalf, Address.width, Address.value] at inside ⊢
    omega
  rcases coverage with lower | upper
  · refine ⟨some lowerHalf, ?_, (covered_specific_forwarding _).1⟩
    simpa [LongestMatch, lowerHalf, upperHalf] using lower
  · refine ⟨some upperHalf, ?_, (covered_specific_forwarding _).2⟩
    simpa [LongestMatch, lowerHalf, upperHalf] using upper

theorem more_specific : LongestMatch [parent, aggregate, specific] (.v4 0xc0a84101#32)
    (some specific) := by decide

theorem no_match : LongestMatch [parent, aggregate] (.v4 0x0a000001#32) none := by decide

/-- RFC 4291 2.3: a full-length IPv6 prefix matches only the identical address. -/
theorem ipv6_host_prefix : contains
    ⟨.v6 0x20010db8000000000000000000000001#128, ⟨128, by decide⟩⟩
    (.v6 0x20010db8000000000000000000000002#128) = false := by decide

theorem cannot_hide_match : ¬ LongestMatch [parent, aggregate] (.v4 0xc0a84101#32) none := by decide

/-- RFC 4632 5.1 prescribes specificity, leaving the equal-length choice open. -/
def alternate : Route Nat := { specific with action := .forward 3 }

theorem tie_first : LongestMatch [specific, alternate] (.v4 0xc0a84101#32)
    (some specific) := by decide

theorem tie_second : LongestMatch [specific, alternate] (.v4 0xc0a84101#32)
    (some alternate) := by decide

/-- RFC 4291 2.8: a configured host interface and its mandatory group. -/
def iface : Interface6 := {
  physical := true
  unicast := [0xfe800000000000000000000000000001#128]
  anycast := []
  groups := [0xff0200000000000000000001ff000001#128]
  routerSubnets := [] }

def node : Node6 := ⟨false, [iface]⟩

/-- RFC 4291 2.7, 2.7.1: permanent zero-group addresses FF00:: through FF0F:: are
reserved; for non-zero scopes (1..15), transient (T = 1) zero-group addresses
remain allowed. Scope 0 is reserved for all multicast addresses. -/
theorem zero_group_scopes : ∀ scope ∈ (List.range 16).drop 1,
    ¬ MulticastAssignment6 (BitVec.ofNat 128 (0xff00 * 2 ^ 112 + scope * 2 ^ 112)) ∧
    MulticastAssignment6 (BitVec.ofNat 128 (0xff10 * 2 ^ 112 + scope * 2 ^ 112)) := by decide

theorem rejects_scope_zero_permanent_assignment :
    ¬ MulticastAssignment6 0xff000000000000000000000000000000#128 := by decide

theorem rejects_scope_zero_transient_zero_group :
    ¬ MulticastAssignment6 0xff100000000000000000000000000000#128 := by decide

theorem rejects_scope_zero_transient_assignment :
    ¬ MulticastAssignment6 0xff100000000000000000000000000001#128 := by decide

theorem transient_zero_group_interface : Interface6Valid
    { iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] } := by
  simp [Interface6Valid, iface]
  decide

theorem transient_zero_group_delivery : Destined6
    ⟨false, [{ iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] }]⟩
    { iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] }
    true 0xff120000000000000000000000000000#128 := by decide

/-- RFC 4007 5, 8, 9: distinct arrival links give distinct link-local zones. -/
def linkA : Interface6 := { iface with link := 1 }
def linkB : Interface6 := { iface with
  link := 2
  unicast := [0xfe800000000000000000000000000002#128]
  groups := [0xff0200000000000000000001ff000002#128] }
def twoLinks : Node6 := ⟨false, [linkA, linkB]⟩

theorem two_links_valid : Node6Valid twoLinks := by
  simp [Node6Valid, twoLinks, linkA, linkB, iface, Interface6Valid]
  decide

theorem rejects_other_link_unicast : ¬ Required6 twoLinks linkB
    0xfe800000000000000000000000000001#128 := by
  simp [Required6, twoLinks, linkA, linkB, iface]
  decide

theorem rejects_other_link_delivery : ¬ Destined6 twoLinks linkB true
    0xfe800000000000000000000000000001#128 := by
  intro h
  exact rejects_other_link_unicast h.2.2.2.2

theorem drops_other_link_packet : Receive6 twoLinks linkB true
    0xfe800000000000000000000000000099#128
    0xfe800000000000000000000000000001#128 false := by
  exact Or.inl rejects_other_link_delivery

theorem cannot_deliver_other_link_packet : ¬ Receive6 twoLinks linkB true
    0xfe800000000000000000000000000099#128
    0xfe800000000000000000000000000001#128 true := by
  exact rejects_other_link_delivery

theorem accepts_own_link : Destined6 twoLinks linkA true
    0xfe800000000000000000000000000001#128 := by decide

theorem accepts_shared_link : Destined6 ⟨false, [linkA, { linkB with link := 1 }]⟩
    { linkB with link := 1 } true
    0xfe800000000000000000000000000001#128 := by decide

def anycastLinkA : Interface6 := { linkA with
  anycast := [0xfe800000000000000000000000000003#128]
  groups := linkA.groups ++ [0xff0200000000000000000001ff000003#128] }

def anycastNode : Node6 := ⟨false, [anycastLinkA, linkB]⟩

theorem anycast_node_valid : Node6Valid anycastNode := by
  simp [Node6Valid, anycastNode, anycastLinkA, linkA, linkB, iface, Interface6Valid]
  decide

theorem rejects_other_link_anycast : ¬ Required6
    anycastNode linkB 0xfe800000000000000000000000000003#128 := by
  simp [Required6, anycastNode, anycastLinkA, linkA, linkB, iface]
  decide

theorem accepts_global_other_interface : Destined6
    ⟨false, [{ linkA with unicast := linkA.unicast ++ [0x20010db8000000000000000000000001#128] },
      linkB]⟩ linkB true 0x20010db8000000000000000000000001#128 := by decide

/-- A nonempty valid configuration witnesses that the host duties are consistent. -/
theorem valid_host : Node6Valid node := by
  simp only [Node6Valid, node, List.mem_cons, List.not_mem_nil, or_false]
  intro current hc
  subst current
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      have h : a = 0xfe800000000000000000000000000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro a ha
      have h : a = 0xfe800000000000000000000000000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro a ha
      have h : a = 0xff0200000000000000000001ff000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro p hp
      exact False.elim (List.not_mem_nil hp)
  constructor
  · intro _
    exact ⟨0xfe800000000000000000000000000001#128, by decide, by decide⟩
  · constructor
    · decide
    · intro _
      rfl

theorem accepts_all_nodes : Destined6 node iface true
    0xff020000000000000000000000000001#128 := by decide

theorem virtual_link_requires_link_local : ¬ Node6Valid
    ⟨false, [{ iface with physical := false, unicast := [], groups := [] }]⟩ := by
  intro h
  have current := h _ List.mem_cons_self
  rcases current.2.1 rfl with ⟨a, ha, _⟩
  exact List.not_mem_nil ha

theorem router_anycast_is_configured : ¬ Interface6Valid
    { iface with routerSubnets := [⟨.v6 0xfe800000000000000000000000000000#128,
        ⟨64, by decide⟩⟩] } := by
  intro h
  rcases h.2.2.2 _ List.mem_cons_self with ⟨a, ha, _⟩
  exact List.not_mem_nil ha

/-- RFC 4291 2.7.1: the predefined solicited-node group IDs have scope two only. -/
theorem rejects_solicited_site_scope : ¬ MulticastAssignment6
    0xff0500000000000000000001ff000001#128 := by decide

theorem rejects_solicited_interface : ¬ Interface6Valid
    { iface with groups := iface.groups ++ [0xff0500000000000000000001ff000001#128] } := by
  intro h
  exact rejects_solicited_site_scope (h.2.2.1 _ (by simp [iface]))

theorem solicited_scopes : ∀ scope ∈ List.range 16,
    (MulticastAssignment6
      (BitVec.ofNat 128 (0xff0000000000000000000001ff000000 + scope * 2 ^ 112)) ↔ scope = 2) ∧
    (MulticastAssignment6
      (BitVec.ofNat 128 (0xff0000000000000000000001ffffffff + scope * 2 ^ 112)) ↔ scope = 2) := by
  decide

/-- RFC 4291 2.7: transient group IDs do not inherit permanent assignments. -/
theorem permits_transient_solicited_id : MulticastAssignment6
    0xff1500000000000000000001ff000001#128 := by decide

theorem permits_neighboring_group_ids :
    MulticastAssignment6 0xff0500000000000000000001feffffff#128 ∧
    MulticastAssignment6 0xff050000000000000000000200000000#128 := by decide

theorem rejects_external_loopback : ¬ Destined6 node iface true 1#128 := by decide

theorem rejects_scope_zero : ¬ MaySend6 node true 0xfe800000000000000000000000000001#128
    0xff000000000000000000000000000101#128 := by decide

/-- RFC 4291 2.7 says SHOULD NOT originate scope fifteen, rather than MUST NOT. -/
theorem permits_scope_fifteen : MaySend6 node true 0xfe800000000000000000000000000001#128
    0xff0f0000000000000000000000000101#128 := by decide

theorem no_cross_link : ¬ MayForward6 (fun _ _ => 0) 1 2
    0xfe800000000000000000000000000001#128 0x20010db8000000000000000000000001#128 := by decide

theorem no_unspecified_forward : ¬ MayForward6 (fun _ _ => 0) 1 1 0#128
    0x20010db8000000000000000000000001#128 := by decide

theorem no_multicast_scope_escape : ¬ MayForward6 (fun _ link => link) 1 2
    0x20010db8000000000000000000000001#128 0xff050000000000000000000000000101#128 := by decide

/-- RFC 4291 2.7; RFC 4007 5: global multicast ignores administrative labels. -/
theorem global_multicast_forwarding (regions : ScopeRegions) (ingress egress : Nat) :
    MayForward6 regions ingress egress 0x20010db8000000000000000000000001#128
      0xff0e0000000000000000000000000101#128 := by
  simp [MayForward6, classify, effectiveScope6, scope6]

theorem scope_fifteen_forwarding (regions : ScopeRegions) (ingress egress : Nat) :
    MayForward6 regions ingress egress 0x20010db8000000000000000000000001#128
      0xff0f0000000000000000000000000101#128 := by
  simp [MayForward6, classify, effectiveScope6, scope6]

theorem no_link_multicast_escape : ¬ MayForward6 (fun _ _ => 0) 1 2
    0x20010db8000000000000000000000001#128 0xff020000000000000000000000000101#128 := by decide

theorem no_ipv4_link_local_forward : ¬ MayForward4 0xa9fe0101#32 0xc0000201#32 := by decide

/-! ### Link-local multicast forwarding witnesses -/

theorem permits_transient_link_local_multicast :
    MulticastAssignment6 0xff120000000000000000000000000001#128 := by decide

theorem accepts_internal_interface_local_multicast :
    Destined6 node iface false 0xff010000000000000000000000000001#128 := by decide

theorem rejects_external_interface_local_multicast :
    ¬ Destined6 node iface true 0xff010000000000000000000000000001#128 := by decide

theorem permits_internal_send_interface_local_multicast :
    MaySend6 node false 0xfe800000000000000000000000000001#128
      0xff010000000000000000000000000001#128 := by decide

theorem rejects_external_send_interface_local_multicast :
    ¬ MaySend6 node true 0xfe800000000000000000000000000001#128
      0xff010000000000000000000000000001#128 := by decide

theorem permits_ipv4_unicast_forward :
    MayForward4 0xc0000201#32 0xc6336401#32 := by decide

theorem rejects_ipv4_this_network_source_forward :
    ¬ MayForward4 0x00000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_this_network_dest_forward :
    ¬ MayForward4 0xc0000201#32 0x00000000#32 := by decide

theorem rejects_ipv4_multicast_source_forward :
    ¬ MayForward4 0xe0000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_class_e_source_forward :
    ¬ MayForward4 0xf0000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_class_e_dest_forward :
    ¬ MayForward4 0xc0000201#32 0xf0000001#32 := by decide

/-- Full and zero-capacity insertion refuse without evicting any route. -/
theorem full_table : InsertResult 1 [specific] alternate false [specific] := by decide
theorem zero_capacity : InsertResult 0 [] specific false [] := by decide
theorem insertion : InsertResult 1 [] specific true [specific] := by decide
theorem erase_outside : eraseRow [specific] 100 = [specific] := by decide

end Examples

end AddressesRoutes

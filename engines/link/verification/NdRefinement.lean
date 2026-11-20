import LinkEngineSpec

/-! Facts connecting the engine's ND fields to the protocol's sender rules. -/

namespace LinkNdRefinement

open LinkEngineSpec LinkEngineSpec.Interface

theorem encodes_ns_source {sender : Link.Nd.Sender} {cause : Link.Nd.Cause}
    {target : Ip6} {opts : List Link.Nd.RawOption} {ip : IpFields} {icmp : Bytes}
    (h : Link.Nd.Encodes sender cause (.ns target) opts ip icmp) :
    sender.assigned ip.src ∨
      (Link.Nd.isUnspecified ip.src = true ∧ sender.dadInProgress target) := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.1

theorem encodes_ns_target {sender : Link.Nd.Sender} {cause : Link.Nd.Cause}
    {target : Ip6} {opts : List Link.Nd.RawOption} {ip : IpFields} {icmp : Bytes}
    (h : Link.Nd.Encodes sender cause (.ns target) opts ip icmp) :
    Link.Nd.isMulticast target = false := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A solicited NA requires its actual triggering NS as encoder context. -/
theorem encodes_unsolicited_na_clear {sender : Link.Nd.Sender}
    {router solicited override : Bool} {target : Ip6}
    {opts : List Link.Nd.RawOption} {ip : IpFields} {icmp : Bytes}
    (h : Link.Nd.Encodes sender .none (.na router solicited override target) opts ip icmp) :
    solicited = false := by
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Every link-address option is rewritten when the interface's hardware
address changes, including packets already waiting for output. -/
theorem currentLinkAddress_options (s : State) (p : Packet6) (m : NdMessage)
    (control : (currentLinkAddress s p).content = .nd m) :
    ∀ address, .sourceLinkAddr address ∈ m.options ∨ .targetLinkAddr address ∈ m.options →
      address = s.config.mac.toList := by
  cases p with
  | mk source destination content nextHop =>
    cases content with
    | data bytes => cases control
    | nd message =>
      simp only [currentLinkAddress, Packet6.content, Content.nd.injEq] at control
      subst m
      intro address member
      rcases member with member | member
      all_goals
        obtain ⟨option, _, eq⟩ := List.mem_map.mp member
        cases option <;> simp_all

/-- Refreshing queued link-address options does not reserve extra outputs. -/
theorem linkAddressChanged_output_length (s : State) (mac : Mac) (c : Choices) :
    (linkAddressChanged s mac c).out.length = s.out.length := by
  unfold linkAddressChanged
  split
  · rfl
  · exact List.length_map _

/-- The source selector always returns a currently assigned source. -/
theorem solicitationSource_assigned (s : State) (prompt source : Ip6)
    (h : solicitationSource s prompt = some source) : assigned s source = true := by
  unfold solicitationSource at h
  split at h
  · cases h
    assumption
  · cases found : s.addresses.find?
        (fun a => a.status != .tentative && alive s.now a.validUntil) with
    | none => simp [found] at h
    | some a =>
      simp only [found, Option.map_some, Option.some.injEq] at h
      subst source
      have member := List.mem_of_find?_eq_some found
      have valid := List.find?_some found
      simp only [assigned, List.any_eq_true]
      exact ⟨a, member, by simpa using valid⟩

/-- Withdrawal cancels every queued control packet licensed by the address,
including its DAD solicitation, whose source is unspecified. -/
theorem removeAddress_cancels (s : State) (a : Ip6) (o : Output)
    (queued : o ∈ (removeAddress s a).out) : o.controlUsesAddress a = false := by
  unfold removeAddress at queued
  dsimp only at queued
  split at queued
  · simpa using (List.mem_filter.mp queued).2
  · simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at queued
    rcases queued with queued | rfl
    · simpa using (List.mem_filter.mp queued).2
    · rfl

/-- Completing DAD cancels any remaining probes for that address and every
queued Router Solicitation that was formed before any address was assigned. -/
theorem reportAssigned_cancels (s : State) (a : LocalAddress) (o : Output)
    (queued : o ∈ (reportAssigned s a).out) : o.obsoleteOnAssignment a.address = false := by
  unfold reportAssigned at queued
  split at queued
  all_goals
    simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at queued
    first
    | (rcases queued with (queued | rfl) | rfl
       · simpa using (List.mem_filter.mp queued).2
       · rfl
       · rfl)
    | (rcases queued with queued | rfl
       · simpa using (List.mem_filter.mp queued).2
       · rfl)

/-- A duplicate hardware-derived link-local address disables IPv6 and
cancels control traffic for every address on the interface. -/
theorem duplicateAddress_disabled_cancels (s : State) (a : Ip6)
    (derived : (s.addresses.any fun old => old.address == a && old.hardwareDerived) = true)
    (linkLocal : Link.Nd.isLinkLocal a = true) (o : Output)
    (queued : o ∈ (duplicateAddress s a).out) : o.isNd = false := by
  simp only [duplicateAddress, derived, linkLocal, Bool.true_and, ite_eq_left] at queued
  simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at queued
  rcases queued with queued | rfl
  · simpa using (List.mem_filter.mp queued).2
  · rfl

private theorem installAddress_noNd (s : State) (a : LocalAddress) (c : Choices)
    (multicastRa : Bool) (before : ∀ o ∈ s.out, o.isNd = false) :
    ∀ o ∈ (installAddress s a c multicastRa).out, o.isNd = false := by
  simp only [installAddress, reportAssigned, emit]
  split_ifs
  all_goals simp_all [Output.isNd]
  all_goals aesop

private theorem installAddresses_noNd (s : State) (addresses : List LocalAddress)
    (c : Choices) (before : ∀ o ∈ s.out, o.isNd = false) :
    ∀ o ∈ (addresses.foldl (fun acc a => installAddress acc a c false) s).out,
      o.isNd = false := by
  induction addresses generalizing s with
  | nil => exact before
  | cons address addresses ih =>
    exact ih _ (installAddress_noNd _ _ _ _ before)

/-- Reinitialization cannot leak ND packets formed using the previous
address assignment and DAD state. Address setup emits only lifecycle events. -/
theorem reinitialize_cancels (s : State) (c : Choices) :
    ∀ o ∈ (reinitialize s c).out, o.isNd = false := by
  unfold reinitialize
  apply installAddress_noNd
  apply installAddresses_noNd
  intro o member
  simp only [emit, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_filter] at member
  rcases member with (member | rfl) | rfl
  · simpa using member.2
  · rfl
  · rfl

/-- The output queue is observable after withdrawal, before any drain. -/
def beforeWithdrawal : State := (step Examples.start .tick Examples.choices).2

def dadOutput : Output :=
  .ipv6 (Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.localAddress))
    (dadPacket Examples.localAddress)

def withdrawnDad : State :=
  (step beforeWithdrawal (.withdraw Examples.localAddress) Examples.choices).2

theorem withdrawnDad_run :
    Run Examples.start [.tick, .withdraw Examples.localAddress] [none, none] withdrawnDad := by
  refine .cons (s' := beforeWithdrawal) ⟨Examples.choices, ?_⟩
    (.cons ⟨Examples.choices, ?_⟩ (.nil _))
  · decide +kernel
  · decide +kernel

theorem withdrawnDad_pending :
    dadOutput ∉ withdrawnDad.out ∧
    withdrawnDad.addresses = [] := by
  decide +kernel

/-- Completion after the full RetransTimer removes both the old probe and
the Router Solicitation formed while no address was assigned. -/
theorem dad_assignment_cancels :
    let s := serviceDad { beforeWithdrawal with now := 1001 } Examples.localAddress
    assigned s Examples.localAddress = true ∧
    dadOutput ∉ s.out ∧
    ∀ o ∈ s.out, o.obsoleteOnAssignment Examples.localAddress = false := by
  decide +kernel

/-- A queued NS uses the current Ethernet address after a hardware-address
change, before it is drained or serialized. -/
theorem queued_ns_mac_refreshed :
    let p := nsPacket Examples.start Examples.localAddress Examples.peer false
    let s := linkAddressChanged { Examples.start with out := [.ipv6
      (Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.peer)) p] }
      Link.Examples.yMac Examples.choices
    s.out = [.ipv6 (Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.peer))
      { p with content := .nd ⟨.ns Examples.peer, [.sourceLinkAddr Link.Examples.yMac.toList]⟩ }] := by
  decide +kernel

/-- A DAD solicitation whose address was withdrawn cannot satisfy the
current sender contract, irrespective of the chosen ICMPv6 octets. -/
theorem withdrawnDad_not_encodable (cause : Link.Nd.Cause)
    (opts : List Link.Nd.RawOption) (ip : IpFields) (icmp : Bytes)
    (source : ip.src = unspecified) :
    ¬ Link.Nd.Encodes (senderOf withdrawnDad) cause
      (.ns Examples.localAddress) opts ip icmp := by
  intro encoded
  have h := encodes_ns_source encoded
  simp only [senderOf] at h
  simp [assigned, tentative, withdrawnDad_pending.2, source] at h

/-- An untagged IPv4 or IPv6 frame with at most 1500 client octets, padded
with zeros to the minimum size, is a frame the sender may emit and a
station frame: a basic frame with zero pad (IEEE 802.3 clauses 3.2.7 and
3.2.8; RFC 894). -/
private theorem untagged_ip_encodes (source destination : Mac) (kind : Nat) (bytes : Bytes)
    (individual : Link.Eth.isGroup source = false)
    (ip : kind = Link.Eth.etherTypeIPv4 ∨ kind = Link.Eth.etherTypeIPv6)
    (fits : bytes.length ≤ Link.Eth.maxClientData) :
    ∃ wire, Link.Eth.Encodes ⟨destination, source, none, .typed kind bytes⟩ wire
      ∧ StationFrame ⟨destination, source, none, .typed kind bytes⟩ wire := by
  let request : Link.Eth.Request := ⟨destination, source, none, .typed kind bytes⟩
  let pad : Bytes := List.replicate (Link.Eth.minFrameNoFcs - (14 + bytes.length)) 0
  have h : (Link.Eth.header request).length = 14 := by
    simp [request, Link.Eth.header, Link.Eth.Client.lengthType, Link.u16]
  change bytes.length ≤ 1500 at fits
  have encoded : Link.Eth.Encodes request (Link.Eth.header request ++ bytes ++ pad) := by
    refine ⟨individual, ?_, ?_, ?_, ?_, ?_, pad, ?_, rfl⟩
    · change (Link.Eth.header request).length + bytes.length ≤ Link.Eth.FrameLimit.envelope.withoutFcs
      rw [h]
      change 14 + bytes.length ≤ 1996
      omega
    · intro _ impossible
      cases impossible
    · intro et data eq
      cases eq
      rcases ip with rfl | rfl <;> decide
    · intro _ data eq
      have notTag : kind ≠ Link.Eth.tpidCTag := by
        rcases ip with rfl | rfl <;> decide
      exact notTag (Link.Eth.Client.typed.inj eq).1
    · intro _ impossible
      cases impossible
    · change Link.Eth.padLengthOk 14 bytes.length pad.length
      unfold Link.Eth.padLengthOk pad
      simp only [List.length_replicate]
      by_cases min : Link.Eth.minFrameNoFcs ≤ 14 + bytes.length
      · exact Or.inl ⟨min, Nat.sub_eq_zero_of_le min⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  refine ⟨Link.Eth.header request ++ bytes ++ pad, encoded, rfl, ⟨?_, encoded⟩,
    pad, fun x member => List.eq_of_mem_replicate member, rfl⟩
  change (Link.Eth.header request).length + bytes.length ≤ Link.Eth.FrameLimit.basic.withoutFcs
  rw [h]
  change 14 + bytes.length ≤ 1514
  omega

/-- RFC 894: an IPv4 output of at most 1500 octets with the resolved
hardware address has a frame, including the limited-broadcast path.
`send4_fits` shows `send4` queues no longer one. -/
theorem ipv4_output_encodable (s : State) (layer : Link.Nd.Ipv6Layer) (cause : Link.Nd.Cause)
    (dst : Mac) (p : Packet4) (individual : Link.Eth.isGroup s.config.mac = false)
    (fits : p.bytes.length ≤ ipv4Mtu) :
    ∃ wire, OutputFrame s layer cause (.ipv4 dst.toList p) wire := by
  obtain ⟨wire, encoded, station⟩ := untagged_ip_encodes s.config.mac dst Link.Eth.etherTypeIPv4
    p.bytes individual (.inl rfl) fits
  exact ⟨wire, _, rfl, rfl, rfl, ⟨fits, encoded, station.2.2⟩, station⟩

/-- RFC 2464 sections 2, 3 and 7: IPv6 data of at most 1500 octets has a
frame, with the Ethernet multicast mapping retained alongside the packet
bytes. `send6_fits` shows `send6` routes no packet longer than the link
MTU, which is at most 1500. -/
theorem ipv6_data_output_encodable (s : State) (layer : Link.Nd.Ipv6Layer) (cause : Link.Nd.Cause)
    (dst : Mac) (p : Packet6) (bytes : Bytes) (data : p.content = .data bytes)
    (individual : Link.Eth.isGroup s.config.mac = false)
    (group : Link.Nd.isMulticast p.destination = true → dst = Link.Nd.multicastMac p.destination)
    (fits : bytes.length ≤ Link.Nd.maxEthernetMtu) :
    ∃ wire, OutputFrame s layer cause (.ipv6 dst p) wire := by
  obtain ⟨wire, encoded, station⟩ := untagged_ip_encodes s.config.mac dst Link.Eth.etherTypeIPv6
    bytes individual (.inr rfl) fits
  refine ⟨wire, ?_⟩
  simp only [OutputFrame, data]
  exact ⟨_, rfl, rfl, ⟨Nat.le_refl _, fits, rfl, ⟨⟨bytes, rfl⟩, group⟩, encoded⟩, station⟩

#print axioms solicitationSource_assigned
#print axioms removeAddress_cancels
#print axioms reportAssigned_cancels
#print axioms duplicateAddress_disabled_cancels
#print axioms reinitialize_cancels
#print axioms withdrawnDad_run
#print axioms dad_assignment_cancels
#print axioms queued_ns_mac_refreshed
#print axioms withdrawnDad_not_encodable
#print axioms ipv4_output_encodable
#print axioms ipv6_data_output_encodable

end LinkNdRefinement

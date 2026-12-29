import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! Native receive and Link notice delivery preserve the UDP source cache. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The stack's copy of what UDP reads of IP is untouched: its sources, addresses and payload sizes. -/
abbrev UdpSourceCacheEq (before out : stackOn! lm im) : Prop :=
  out.sources = before.sources ∧ out.addresses = before.addresses ∧ out.sizes = before.sizes ∧
    out.generation = before.generation

theorem UdpSourceCacheEq.trans {before mid out : stackOn! lm im}
    (next : UdpSourceCacheEq mid out) (prior : UdpSourceCacheEq before mid) : UdpSourceCacheEq before out :=
  ⟨next.1.trans prior.1, next.2.1.trans prior.2.1, next.2.2.1.trans prior.2.2.1, next.2.2.2.trans prior.2.2.2⟩

theorem sync_link_due_keeps_udp_source_fields
    {before out : stackOn! lm im} (returned : Stack.sync_link_due lm.mem im.mem before = ok out) :
    UdpSourceCacheEq before out := by
  rw [StackEffect.sync_link_due_eq] at returned
  split at returned <;> cases Library.ok_inj returned <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem ip_refused_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : stackOn! lm im} {ss ss' : S} {now : U64} {why : fictionet_interface_packets.Taken}
    (returned : Stack.ip_refused lm.mem im.mem upper before ss now why = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.ip_refused at returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, done⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj done
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Native Link delivery retains the cached UDP sources and addresses. -/
theorem deliver_frame_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : stackOn! lm im} {ss ss' : S} {frame : Slice U8}
    (returned : Stack.deliver_frame lm.mem im.mem upper before ss frame = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.deliver_frame at returned
  obtain ⟨⟨arrival, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨⟨handled, _⟩, finish, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have kept := sync_link_due_keeps_udp_source_fields refresh
  cases arrival with
  | Done =>
    unfold Stack.link_took at finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Held =>
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Refused why =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
    exact kept
  | Up packet =>
    obtain ⟨⟨refused, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    cases refused with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj finish
      exact kept
    | some why =>
      have refused := ip_refused_keeps_udp_source_fields upper finish
      exact kept.trans refused

/-- Dispatching pending Link notices updates IP state before the generation
check, while retaining the existing cached UDP fields. -/
theorem drain_link_up_keeps_udp_source_fields {S : Type} (upper : Upper S)
    {before out : stackOn! lm im} {ss ss' : S}
    (returned : Stack.drain_link_up lm.mem im.mem upper before ss = ok (out, ss')) :
    UdpSourceCacheEq before out := by
  unfold Stack.drain_link_up at returned
  obtain ⟨⟨_, _, _⟩, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨synced, refresh, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj rest
  have fields := sync_link_due_keeps_udp_source_fields refresh
  exact fields

/-- Address validity depends only on the two cached address fields. -/
theorem StackUdpAddressValidity.of_cache_eq
    {before out : stackOn! lm im} (valid : StackUdpAddressValidity before)
    (primary : out.sources = before.sources) (addresses : out.addresses = before.addresses) :
    StackUdpAddressValidity out := by
  constructor
  · rw [primary]; exact valid.s4_not_group
  · rw [primary]; exact valid.s6_not_group
  · rw [primary, addresses]; exact valid.addrs4
  · rw [addresses]; exact valid.addrs6_not_group

theorem StackUdpSourcesValid.of_cache_eq
    {before out : stackOn! lm im} (valid : StackUdpSourcesValid before)
    (primary : out.sources = before.sources) (addresses : out.addresses = before.addresses) :
    StackUdpSourcesValid out :=
  StackUdpAddressValidity.of_cache_eq valid primary addresses

#print axioms sync_link_due_keeps_udp_source_fields
#print axioms deliver_frame_keeps_udp_source_fields
#print axioms drain_link_up_keeps_udp_source_fields
#print axioms StackUdpSourcesValid.of_cache_eq
#print axioms StackUdpAddressValidity.of_cache_eq
end StackGlue.Poll

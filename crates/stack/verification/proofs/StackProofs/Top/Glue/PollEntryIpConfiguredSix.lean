import StackProofs.Top.Glue.PollEntryIpConfiguredState
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import IpLayer.Top.Form.Commit
import IpLayer.Lemmas.Reconfig.Inv

/-! The IPv6 addresses of a configured host: how the clause follows from `SixRel`, the
router it gives, and that a configuration installs an address only on a host that had one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem ConfiguredSix.of_sixRel_held {six : Configured6} {e6 : Addresses6} {gateway6 : U128}
    {room : Nat} {v : Whole.Six} (h : SixRel six e6 gateway6 v) (fits : e6.held.length ≤ room) :
    ConfiguredSix six e6 gateway6 room v where
  configured := h.configured
  networks := h.networks
  held := h.held
  held_assigned := by
    rw [← h.held_assigned, h.held, List.take_of_length_le (by simpa using fits)]
  gateway := h.gateway
  router := h.router
  default := h.default

theorem ConfiguredSix.defaultRouter {six : Configured6} {e6 : Addresses6} {gateway6 : U128}
    {room : Nat} {v : Whole.Six} (h : ConfiguredSix six e6 gateway6 room v) :
    v.defaultRouter = routerOf gateway6 := by
  rw [h.default]
  unfold Whole.Six.defaultRouter
  rw [h.gateway, h.router]
  by_cases none : six.gateway = 0#u128 <;> simp [none, routerOf]

/-- The assigned addresses are those of the entries reported unique. -/
theorem six_assigned_mem {v : Whole.Six} {address : List UInt8 × Nat} :
    address ∈ v.assigned ↔ ∃ entry ∈ v.configured, entry.assigned = true ∧ entry.cidr = address := by
  unfold Whole.Six.assigned
  simp only [List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨e, ⟨inside, on, _⟩ | ⟨inside, on, _⟩, rfl⟩ <;> exact ⟨e, inside, on, rfl⟩
  · rintro ⟨e, inside, on, rfl⟩
    cases old : e.deprecated
    · exact ⟨e, .inl ⟨inside, on, old⟩, rfl⟩
    · exact ⟨e, .inr ⟨inside, on, old⟩, rfl⟩

/-- A configuration installs an IPv6 address only on a host that held one: what it installs
was reported unique before. -/
theorem _root_.IpLayerTop.IpCommit.Fits.held_before {change : IpCommit} {gateway4 : U32} {q : Whole.State}
    (fits : change.Fits gateway4 q) (before : q.six.held = q.six.assigned.take change.room)
    (installed : change.addrs6.held ≠ []) : q.six.held ≠ [] := by
  intro none
  have some' : change.six.assigned.take change.room ≠ [] := by
    rw [← fits.held_assigned, fits.held]; simpa using installed
  have room : change.room ≠ 0 := fun zero => some' (by rw [zero, List.take_zero])
  have empty : q.six.assigned = [] := by
    rw [before, List.take_eq_nil_iff] at none
    exact none.resolve_left room
  obtain ⟨address, inside⟩ := List.exists_mem_of_ne_nil _
    (fun zero => some' (by rw [zero, List.take_nil]) : change.six.assigned ≠ [])
  obtain ⟨entry, configured, on, _⟩ := six_assigned_mem.mp inside
  have same := fits.flags entry configured
  unfold sixFlags at same
  cases found : q.six.configured.find? fun old => decide (old.cidr.1 = entry.cidr.1) with
  | none => rw [found] at same; simp [on] at same
  | some old =>
    rw [found] at same
    have on' : old.assigned = true := by
      have e := congrArg Prod.fst same
      simpa [on] using e.symm
    have member : old.cidr ∈ q.six.assigned :=
      six_assigned_mem.mpr ⟨old, List.mem_of_find?_eq_some found, on', rfl⟩
    rw [empty] at member
    cases member

#print axioms ConfiguredSix.of_sixRel_held
#print axioms ConfiguredSix.defaultRouter
#print axioms IpCommit.Fits.held_before

end StackGlue.Poll

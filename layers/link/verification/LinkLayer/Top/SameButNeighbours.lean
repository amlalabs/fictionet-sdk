import LinkLayer.Effect.Decide
import LinkLayer.Effect.Wake
import LinkLayer.Effect.WrapResolved
import LinkLayer.Top.Broadcasts.Idle

/-! # Calls that ignore the ARP table

`wake`, `supports_family`, and bare IP `wrap_resolved` do not read the ARP table. Two links
differing only in their ARP table (`SameButNeighbours`) behave identically under these calls, and
`wake` always succeeds on any link state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- `wake` always succeeds on any link state. -/
theorem wake_runs (s : ArrayLink) :
    ∃ wake, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = ok wake := by
  obtain ⟨w, hw, _⟩ := LinkEffect.wake_effect Mem s
  exact ⟨w, hw⟩

private theorem wake_run_eq {a b : ArrayLink} {wa wb : U64} (same : SameButNeighbours a b)
    (ra : LinkEffect.WakeRun a wa) (rb : LinkEffect.WakeRun b wb) : wb = wa := by
  have defEq : LinkEffect.deferredAt b.deferred b.now = LinkEffect.deferredAt a.deferred a.now := by
    rw [same]
  have plainEq : LinkEffect.plainWake b = LinkEffect.plainWake a := by
    rw [same]; rfl
  have upEq : b.owed_up_len = a.owed_up_len := congrArg (·.owed_up_len) same
  have owedEq : LinkEffect.owedNow b ↔ LinkEffect.owedNow a := by
    rw [same]; exact Iff.rfl
  have nowEq : b.now = a.now := congrArg (·.now) same
  have arpEq : b.arp_due = a.arp_due := congrArg (·.arp_due) same
  have dueEq : b.due = a.due := congrArg (·.due) same
  cases ra with
  | plain ha =>
    cases rb with
    | plain _ => exact plainEq
    | held hb _ => rw [defEq, ha] at hb; cases hb
  | held ha da =>
    cases rb with
    | plain hb => rw [defEq, ha] at hb; cases hb
    | held _ db =>
      cases da with
      | up hua =>
        cases db with
        | up _ => rfl
        | next hub _ _ => rw [upEq] at hub; exact absurd hua hub
        | timer hub _ => rw [upEq] at hub; exact absurd hua hub
      | next hua hoa hva =>
        cases db with
        | up hub => rw [upEq] at hub; exact absurd hub hua
        | next _ _ hvb =>
          apply UScalar.eq_of_val_eq
          rw [hvb, hva, nowEq]
        | timer _ hob => exact absurd (owedEq.mpr hoa) hob
      | timer hua hoa =>
        cases db with
        | up hub => rw [upEq] at hub; exact absurd hub hua
        | next _ hob _ => exact absurd (owedEq.mp hob) hoa
        | timer _ _ => rw [arpEq, dueEq]

/-- Two links differing only in their ARP table return the same `wake`. -/
theorem wake_same_but_neighbours {a b : ArrayLink} (same : SameButNeighbours a b) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem b =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem a := by
  obtain ⟨wa, ha, ra⟩ := LinkEffect.wake_effect Mem a
  obtain ⟨wb, hb, rb⟩ := LinkEffect.wake_effect Mem b
  rw [ha, hb, wake_run_eq same ra rb]

/-- On a bare IP medium, `wrap_resolved` leaves the link and octets unchanged and respects
`SameButNeighbours`. -/
theorem wrap_resolved_same_but_neighbours {a b a' : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    {before octets : Slice U8} (bare : a.medium = .Ip) (same : SameButNeighbours a b)
    (ran : Link.wrap_resolved Mem a now request mac before = ok (a', octets)) :
    ∃ b', Link.wrap_resolved Mem b now request mac before = ok (b', octets) ∧
      a'.medium = .Ip ∧ SameButNeighbours a' b' ∧
      a'.neighbours = a.neighbours ∧ b'.neighbours = b.neighbours := by
  cases LinkEffect.wrap_resolved_to_run Mem ran with
  | bare _ =>
    have bareB : b.medium = .Ip := (congrArg (·.medium) same).trans bare
    exact ⟨b, LinkEffect.wrap_resolved_of_run Mem (.bare bareB), bare, same, rfl, rfl⟩
  | v4 eth _ _ _ => rw [bare] at eth; cases eth
  | v6 eth _ _ _ _ => rw [bare] at eth; cases eth

/-- Two links differing only in their ARP table answer `supports_family` alike. -/
theorem supports_family_same_but_neighbours {a b : ArrayLink} (same : SameButNeighbours a b)
    (address : addresses.Address) :
    Link.supports_family Mem b address = Link.supports_family Mem a address := by
  have mtu : b.device_mtu = a.device_mtu := congrArg (·.device_mtu) same
  rw [LinkEffect.supports_family_eq, LinkEffect.supports_family_eq, mtu]

#print axioms wake_runs
#print axioms wake_same_but_neighbours
#print axioms wrap_resolved_same_but_neighbours
#print axioms supports_family_same_but_neighbours

end LinkLayerTop

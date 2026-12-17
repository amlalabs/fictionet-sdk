import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryRechecked

/-! # The late entry in the words of the public source history

The case proposed for `PublicSourceEntry` is `late (occ) (pos)`. Its native entry is the
one `occ.heldAt pos` matches. Its recheck is `(occ.heldAt pos).rechecked`: an ordinary
wildcard or named entry, whose phase is true of the host it was checked at. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry of `occ` at `pos`, marked `.Held`. -/
def PublicSourceOccurrence.heldAt (occ : PublicSourceOccurrence) (pos : Nat) : PublicSourceEntry :=
  match occ with
  | .wildcard o => .wildcard ⟨o, pos, .syncedHeld⟩
  | .named o => .named ⟨o, pos, .Held⟩
  | .bootstrap o => .late (.bootstrap o) pos

/-- It is what `UdpHeldEntry` says of the native entry, whatever the host has now. -/
theorem PublicSourceOccurrence.heldAt_entry {occ : PublicSourceOccurrence} {pos : Nat} {pay : List U8} {m : Meta}
    (entry : (occ.heldAt pos).Match pay m) : UdpHeldEntry m := by
  cases occ with
  | wildcard o =>
    obtain ⟨_, marked, entry⟩ := entry
    cases marked
    exact ⟨⟨_, _, _, _, entry.entryEq⟩, by
      rw [entry.localEq, entry.remoteEq]; exact coldWildcard_same_family o.remoteOk⟩
  | named o =>
    have entry : ExplicitUdpEntry o .Held pay m := entry
    exact ⟨⟨_, _, _, _, entry.entryEq⟩, by rw [entry.localEq, entry.remoteEq]; exact o.sameFamily⟩
  | bootstrap _ => exact False.elim entry

/-- The native recheck of it at `c`, late or not: the ordinary entry lane 157's recheck
gives, at the same place, with its phase true at `c`. -/
theorem PublicSourceOccurrence.heldAt_rechecked {occ : PublicSourceOccurrence} {pos : Nat} {pay : List U8}
    {m m' : Meta} {c : Cfg} (ok_ : CfgOk c) (chosen : Usize) (err : Option fictionet_interface_datagrams.SendRefusal)
    (entry : (occ.heldAt pos).Match pay m) (checked : QueueRechecked c.s4 c.s6 c.addrs m m') :
    ((occ.heldAt pos).rechecked c.s4 c.s6 c.addrs).Match pay m' ∧
      ((occ.heldAt pos).rechecked c.s4 c.s6 c.addrs).QueuedPhase c chosen err ∧
      ((occ.heldAt pos).rechecked c.s4 c.s6 c.addrs).occ = occ ∧
      ((occ.heldAt pos).rechecked c.s4 c.s6 c.addrs).pos = pos := by
  cases occ with
  | wildcard o =>
    obtain ⟨_, marked, entry⟩ := entry
    cases marked
    exact ⟨⟨_, ColdWildcardTracked.rechecked_check c.s4 c.s6 _, (entry.recheck (.inr rfl) checked).1⟩,
      ColdWildcardTracked.rechecked_queuedPhase c chosen err _, rfl, rfl⟩
  | named o =>
    have entry : ExplicitUdpEntry o .Held pay m := entry
    obtain ⟨now, moved, entry'⟩ := entry.recheck ok_ (.inr (.inl rfl)) checked
    have is_ : now = recheckOf o.source .Held (UdpEffect.checkOf c.s4 c.s6 c.addrs o.source) := by
      rcases moved with ⟨here, rfl⟩ | ⟨gone, rfl⟩
      · rw [(checkOf_held_iff_mem_hostAddressesOf ok_ o.nonzero).mpr here]; rfl
      · rw [(checkOf_unchecked_iff_not_mem_hostAddressesOf ok_ o.nonzero).mpr gone]
    subst is_
    refine ⟨entry', ?_, rfl, rfl⟩
    show ExplicitUdpTracked.QueuedPhase ⟨o, pos, _⟩ c
    rcases moved with ⟨here, is_⟩ | ⟨gone, is_⟩ <;> rw [is_]
    · exact here
    · have after : recheckOf o.source .Held .Unchecked = .Withdrawn ∨ recheckOf o.source .Held .Unchecked = .Unchecked := by
        unfold recheckOf; split <;> simp
      rcases after with e | e <;> rw [e]
      · exact gone
      · trivial
  | bootstrap _ => exact False.elim entry

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.ordinaryAt (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    Option Udp.Host.PendingSend :=
  entry.ordinaryEntry.bind fun p => if p.1 = slot then some p.2 else none

private theorem head_filterMap_id {A B : Type} (f : A → Option B) {l : List A} {b : B}
    (found : (l.filterMap f).head? = some b) :
    ∃ (i : Nat) (entry : A), l[i]? = some entry ∧ f entry = some b ∧
      ∀ (j : Nat) (earlier : A), j < i → l[j]? = some earlier → f earlier = none := by
  induction l with
  | nil => cases found
  | cons entry rest ih =>
    cases h : f entry with
    | none =>
      obtain ⟨i, selected, read, selectedPacket, prior⟩ := ih (by simpa [h] using found)
      refine ⟨i + 1, selected, read, selectedPacket, ?_⟩
      intro j earlier before readBefore
      cases j with
      | zero => obtain rfl : entry = earlier := Option.some.inj readBefore; exact h
      | succ j => exact prior j earlier (Nat.lt_of_succ_lt_succ before) readBefore
    | some packet =>
      have samePacket : packet = b := Option.some.inj (by simpa [h] using found)
      exact ⟨0, entry, rfl, h.trans (congrArg some samePacket), fun _ _ before => (Nat.not_lt_zero _ before).elim⟩

theorem PublicUdpOrdinalAlignment.ordinary_head_id {ledger : List PublicUdpOrdinalEntry}
    {history : PublicSourceHistory} {tagged : List (Usize × Udp.Host.PendingSend)}
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {packet : Udp.Host.PendingSend} (first : (pendingAtRow slot tagged).head? = some packet) :
    ∃ (id : Nat) (entry : PublicUdpOrdinalEntry), ledger[id]? = some entry ∧
      entry.ordinaryAt slot = some packet ∧
      ∀ (j : Nat) (earlier : PublicUdpOrdinalEntry),
        j < id → ledger[j]? = some earlier → earlier.ordinaryAt slot = none := by
  rw [← aligned.ordinary, pendingAtRow, List.filterMap_filterMap] at first
  exact head_filterMap_id (PublicUdpOrdinalEntry.ordinaryAt slot) first

variable {B : Type}

#print axioms PublicUdpOrdinalAlignment.ordinary_head_id
end StackGlue.Poll

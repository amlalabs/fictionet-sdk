import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

def PublicUdpOrdinalEntry.ordinaryAt (slot : Usize) (entry : PublicUdpOrdinalEntry) :
    Option Udp.Host.PendingSend :=
  entry.ordinaryEntry.bind fun p => if p.1 = slot then some p.2 else none

theorem PublicUdpOrdinalEntry.queued_packet {entry : PublicUdpOrdinalEntry} {slot : Usize}
    {packet : Udp.Host.PendingSend} (read : entry.ordinaryAt slot = some packet) :
    ∃ pos, entry.queued = some (.ordinary slot pos packet) := by
  obtain ⟨⟨i, x⟩, ordinary, here⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨place, queued, is⟩ := Option.bind_eq_some_iff.mp ordinary
  cases place with
  | ordinary i' pos x' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj is)
    split at here
    · rename_i eq
      obtain rfl := Option.some.inj here
      exact ⟨pos, by rw [queued, show i' = slot from eq]⟩
    · cases here
  | _ => cases is

theorem publicUdpOrdinaryLedger_split
    {ledger : List PublicUdpOrdinalEntry} {earlier later : List (Usize × Udp.Host.PendingSend)}
    {slot : Usize} {packet : Udp.Host.PendingSend}
    (split : ledger.filterMap PublicUdpOrdinalEntry.ordinaryEntry = earlier ++ (slot, packet) :: later) :
    ∃ before entry after, ledger = before ++ entry :: after ∧
      before.filterMap PublicUdpOrdinalEntry.ordinaryEntry = earlier ∧
      entry.ordinaryEntry = some (slot, packet) ∧ after.filterMap PublicUdpOrdinalEntry.ordinaryEntry = later := by
  induction ledger generalizing earlier with
  | nil => simp at split
  | cons entry tail ih =>
    cases h : entry.ordinaryEntry with
    | none =>
      obtain ⟨before, picked, after, sameLedger, pre, pickedOrdinary, post⟩ := ih (by simpa [h] using split)
      exact ⟨entry :: before, picked, after, congrArg (entry :: ·) sameLedger, by simpa [h] using pre,
        pickedOrdinary, post⟩
    | some ordinary =>
      cases earlier with
      | nil =>
        have parts : ordinary = (slot, packet) ∧ tail.filterMap PublicUdpOrdinalEntry.ordinaryEntry = later := by
          simpa [h] using split
        exact ⟨[], entry, tail, rfl, rfl, h.trans (congrArg some parts.1), parts.2⟩
      | cons first prior =>
        have parts : ordinary = first ∧
            tail.filterMap PublicUdpOrdinalEntry.ordinaryEntry = prior ++ (slot, packet) :: later := by
          simpa [h] using split
        obtain ⟨before, picked, after, sameLedger, pre, pickedOrdinary, post⟩ := ih parts.2
        exact ⟨entry :: before, picked, after, congrArg (entry :: ·) sameLedger, by simp [h, parts.1, pre],
          pickedOrdinary, post⟩

end StackGlue.Poll

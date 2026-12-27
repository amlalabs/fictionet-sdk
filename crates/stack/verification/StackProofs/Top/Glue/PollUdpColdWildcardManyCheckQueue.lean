import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpConfiguredCheck

/-! # One row's queue with tracked wildcards, after a native source check

Given that a native check rewrote each entry's source check in its place, the
tracked wildcards are still the entries at their indexes, with the check the
native run wrote, and the other entries still stand, in order, for the same
ordinary packets. Two tracked wildcards may be equal in every octet: only their
indexes are read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The tracked wildcard after a native source check at `s4`, `s6`: the same
occurrence at the same index, held when the host has a source in its family and
unchecked when it has none, whatever the check was before. -/
def ColdWildcardTracked.rechecked (s4 : U32) (s6 : U128) (t : ColdWildcardTracked) :
    ColdWildcardTracked :=
  { t with phase := if coldWildcardFallbackOk t.occ.family s4 s6 then .syncedHeld else .unchecked }

theorem ColdWildcardTracked.rechecked_check (s4 : U32) (s6 : U128) (t : ColdWildcardTracked) :
    (t.rechecked s4 s6).phase.queuedCheck =
      some (if coldWildcardFallbackOk t.occ.family s4 s6 then .Held else .Unchecked) := by
  unfold ColdWildcardTracked.rechecked
  dsimp only
  split <;> rfl

/-- The phase a check leaves is true of the configuration it was made at. -/
theorem ColdWildcardTracked.rechecked_queuedPhase (c : Cfg) (chosen : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal) (t : ColdWildcardTracked) :
    (t.rechecked c.s4 c.s6).QueuedPhase c chosen err := by
  unfold ColdWildcardTracked.QueuedPhase ColdWildcardTracked.rechecked
  by_cases held : coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true <;> simp [held]

theorem coldWildcardAt_rechecked (s4 : U32) (s6 : U128) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) :
    coldWildcardAt (tracked.map (·.rechecked s4 s6)) i k = coldWildcardAt tracked i k := by
  simp [coldWildcardAt, ColdWildcardTracked.rechecked, Function.comp_def]

/-- Entries related place by place leave related ordinary entries. -/
theorem coldWildcardOrdinaryFrom_forall₂ {r : Meta → Meta → Prop} {es es' : List Meta}
    (related : List.Forall₂ r es es') (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) :
    List.Forall₂ r (coldWildcardOrdinaryFrom tracked i k es)
      (coldWildcardOrdinaryFrom tracked i k es') := by
  induction related generalizing k with
  | nil => exact .nil
  | cons head _ ih =>
    have tail := ih (k + 1)
    unfold coldWildcardOrdinaryFrom at tail ⊢
    simp only [List.zipIdx_cons, List.filter_cons]
    split
    · exact .cons head tail
    · exact tail

section ColdWildcardManyQueueCheck

variable {UM U P Rows Addr : Type}

/-- The entry of one tracked wildcard before and after the check. -/
theorem ColdWildcardManyTxQueue.rechecked_entry {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {q : Queue U P} {pending : List Udp.Host.PendingSend} {es es' : List Meta}
    {met : Slice Meta} {pay : Slice U8} {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists}
    (before : ColdWildcardManyTxQueue mem c ports boots tracked i q pending es met pay)
    (checked : List.Forall₂ (QueueRechecked s4 s6 a) es es')
    {t : ColdWildcardTracked} (mem_ : t ∈ tracked) (slot : t.occ.slot = i) :
    ∃ m m' check check', es[t.pos]? = some m ∧ es'[t.pos]? = some m' ∧
      t.phase.queuedCheck = some check ∧ (t.rechecked s4 s6).phase.queuedCheck = some check' ∧
      ColdWildcardEntryMatch t.occ check pay.val m ∧ ColdWildcardEntryMatch t.occ check' pay.val m' ∧
      m' = { m with entry := .Outbound t.occ.srcPort check' 0#u8 t.occ.hop t.occ.df } := by
  obtain ⟨m, check, hAt, hCheck, hEntry⟩ := before.wildcards t mem_ slot
  obtain ⟨hLt, hGet⟩ := List.getElem?_eq_some_iff.mp hAt
  obtain ⟨hLen, hAll⟩ := List.forall₂_iff_get.mp checked
  have hLt' : t.pos < es'.length := hLen ▸ hLt
  have step : QueueRechecked s4 s6 a m es'[t.pos] := by
    have := hAll t.pos hLt hLt'
    rwa [List.get_eq_getElem, List.get_eq_getElem, hGet] at this
  have old : check = .Unchecked ∨ check = .Held := by
    cases hPhase : t.phase <;> rw [hPhase] at hCheck <;> cases hCheck <;> simp
  have after := (hEntry.recheck old step).1
  refine ⟨m, es'[t.pos], check, _, hAt, List.getElem?_eq_getElem hLt', hCheck,
    t.rechecked_check s4 s6, hEntry, after, ?_⟩
  rw [← after.entryEq]
  exact step.1

/-- A row's queue after the native check at `c'`, which differs from `c` in its
sources and addresses. -/
theorem ColdWildcardManyTxQueue.recheck {mem : memory.Memory UM U P Rows Addr} {c c' : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {q q' : Queue U P} {pending : List Udp.Host.PendingSend} {es es' : List Meta}
    {met met' : Slice Meta} {pay : Slice U8}
    (hOk : CfgOk c') (hBoot : c'.boot = c.boot) (hCap : c'.cap = c.cap)
    (before : ColdWildcardManyTxQueue mem c ports boots tracked i q pending es met pay)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' es' met' pay)
    (checked : List.Forall₂ (QueueRechecked c'.s4 c'.s6 c'.addrs) es es') :
    ColdWildcardManyTxQueue mem c' ports boots (tracked.map (·.rechecked c'.s4 c'.s6)) i q'
      pending es' met' pay := by
  refine ⟨view, hCap ▸ before.cap, fun t' ht' hSlot => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨_, m', _, check', _, hAt', _, hCheck', _, hEntry', _⟩ :=
      before.rechecked_entry checked ht hSlot
    exact ⟨m', check', hAt', hCheck', hEntry'⟩
  · rw [coldWildcardOrdinaryFrom_congr fun j _ _ => coldWildcardAt_rechecked _ _ tracked i j]
    have aligned := coldWildcardOrdinaryFrom_forall₂ checked tracked i 0
    rw [List.forall₂_iff_get]
    refine ⟨aligned.length_eq.symm.trans before.ordinary.length_eq, fun k hNew hPending => ?_⟩
    have hOld := aligned.length_eq ▸ hNew
    exact ((List.forall₂_iff_get.mp before.ordinary).2 k hOld hPending).recheck hOk hBoot
      ((List.forall₂_iff_get.mp aligned).2 k hOld hNew)

end ColdWildcardManyQueueCheck

#print axioms coldWildcardOrdinaryFrom_forall₂
#print axioms ColdWildcardManyTxQueue.rechecked_entry
#print axioms ColdWildcardManyTxQueue.recheck

end StackGlue.Poll

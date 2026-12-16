import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative

/-! # Native `unsent` of one queued cold UDP wildcard among any number

IP refused the SEND of the wildcard `prepare` chose. The wildcard leaves its
row, the wildcards behind it on the row move up one place, and its refusal waits
in the native report slot. The ordinary run and the pull history, which never
held it, stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyUnsent

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsUm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A queued wildcard before and after the first entry of row `i` left: the
entry at its index is now at its new index, with the same fields and octets. -/
def ColdWildcardTracked.KeptBehindHead (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (i : Usize) (t : ColdWildcardTracked) : Prop :=
  ∃ old new es es' met m check, ∃ pay : Slice U8,
    (uRowsUm mem).row before t.occ.slot = ok (some old) ∧
    (uRowsUm mem).row after t.occ.slot = ok (some new) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      old.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx es' met pay ∧
    es[t.pos]? = some m ∧ es'[(t.behindHead i).pos]? = some m ∧
    t.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch t.occ check pay.val m

/-- Frame for a wildcard that left its queue unsent: its refusal is put in the
empty report slot. No wildcard still queued is in phase `.prepared`, which needs
the slot empty. -/
theorem ColdWildcardManyBody.with_refusal {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {occ : ColdWildcardOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked none) (free : s.send_error = none)
    (inside : occ.slot.val < n.val) (live : ∃ sock, (uRowsUm mem).row s.rows occ.slot = ok (some sock))
    (queuedPhase : ∀ t ∈ tracked, t.QueuedPhase c s.chosen (some why)) :
    ColdWildcardManyBody mem c { s with send_error := some why, send_error_at := occ.slot } q ups n
      tagged tracked (some (occ, why)) :=
  { b with
    config := { b.config with send_error := Or.inr (ne_unfit inside) }
    report := ⟨rfl, rfl, by have := b.report; rw [ColdWildcardManyReport, free] at this; exact this,
      inside, live⟩
    queuedPhase := queuedPhase }

/-- Both cases at once: the chosen wildcard `t` is the first entry of its row. -/
private theorem unsent_tracked_head {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {t : ColdWildcardTracked} {check : SourceCheck}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog wcLog' : List ColdWildcardEvent} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ t :: after) refusal wcLog)
    (head : t.pos = 0) (queued : t.phase.queuedCheck = some check)
    (chosen : s.chosen = t.occ.slot) (noError : s.send_error = none)
    (run : udpUnsent mem s now why = ok s') :
    refusal = none ∧ ColdWildcardUnsent mem s s' t.occ why ∧
    (∀ w ∈ before ++ after, w.occ.slot = t.occ.slot → 0 < w.pos) ∧
    (∀ w ∈ before ++ after, w.KeptBehindHead mem s.rows s'.rows t.occ.slot) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map (·.behindHead t.occ.slot))
      (some (t.occ, why)) wcLog' := by
  obtain ⟨q, tagged, st⟩ := rel
  have b := st.body
  have hMem : t ∈ before ++ t :: after := List.mem_append_right _ List.mem_cons_self
  have keep : ∀ w ∈ before ++ after, w ∈ before ++ t :: after := fun w hw =>
    (List.mem_append.mp hw).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have behind := coldWildcard_behind_head b.ordered head
  obtain ⟨sock, m, rest, met, pay, hRow, wait, queue, entry⟩ := b.tracked_head hMem head queued
  have left := coldWildcard_unsent_head_of_run (udpRowsOkOfLawful storage.rows) hRow wait queue.view
    entry chosen run
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  obtain ⟨sock0, tx', m0, rest0, met0, _, pay0, hRow0, hAt, view0, _, view'⟩ := left.row
  obtain rfl := Option.some.inj (Library.ok_inj (hRow0.symm.trans hRow))
  obtain ⟨sameEntries, rfl, rfl⟩ := view_det view0 queue.view
  obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
  have gone : UdpRefuseHead mem s { s with rows := s'.rows } t.occ.slot sock0 rest0 met0 pay0 tx' :=
    ⟨rfl, view', left.count, by rw [← wait]; exact hAt, left.other⟩
  have taken := b.pop_wildcard (b.present t hMem).1 hRow queue
    (coldWildcardAt_iff.mpr ⟨t, hMem, rfl, head⟩) gone noError s.send_error_at
  rw [coldWildcardAfterDrops_head b.ordered head] at taken
  have phases : ∀ err, ∀ w ∈ (before ++ after).map (·.behindHead t.occ.slot),
      w.QueuedPhase (cfgWithLive c₀ q.live) core.num.Usize.MAX err := fun err w hw => by
    have old := taken.queuedPhase w hw
    obtain ⟨w0, h0, rfl⟩ := List.mem_map.mp hw
    have samePhase : (w0.behindHead t.occ.slot).phase = w0.phase := by
      unfold ColdWildcardTracked.behindHead; split <;> rfl
    have prior := b.queuedPhase w0 (keep w0 h0)
    unfold ColdWildcardTracked.QueuedPhase at old prior ⊢
    rw [samePhase] at old ⊢
    cases hP : w0.phase with
    | prepared _ =>
      rw [hP] at prior
      have := behind w0 h0 (prior.2.1.symm.trans chosen)
      omega
    | _ => rw [hP] at old; exact old
  have same_ : ∀ ts : List ColdWildcardTracked, List.Forall₂ ColdWildcardTracked.SameEntry ts ts :=
    fun ts => by
      induction ts with
      | nil => exact .nil
      | cons w ws ih => exact .cons (.refl w) ih
  have inside := (b.present t hMem).1
  have next := (taken.with_selection (turn := s'.turn) (same_ _) (phases _)).with_refusal (occ := t.occ) (why := why)
    rfl inside ⟨_, hAt⟩ (phases _)
  refine ⟨rfl, left, behind, fun w hw => ?_, q, tagged, st.run, st.kept, ?_, ?_, st.slotSound⟩
  · obtain ⟨lt, old, hOld⟩ := b.present w (keep w hw)
    obtain ⟨es, metW, payW, tx⟩ := (b.fifo _ old lt hOld).tx
    obtain ⟨mW, checkW, at_, checked, entryW⟩ := tx.wildcards w (keep w hw) rfl
    by_cases hSlot : w.occ.slot = t.occ.slot
    · obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans (hSlot ▸ hOld)))
      obtain ⟨rfl, rfl, rfl⟩ := view_det queue.view tx.view
      have pos := behind w hw hSlot
      refine ⟨_, _, _, _, _, mW, checkW, _, hOld, by rw [hSlot]; exact hAt, tx.view, view', at_, ?_, checked, entryW⟩
      unfold ColdWildcardTracked.behindHead
      rw [ite_eq_left hSlot]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      rw [hk] at at_ ⊢
      simpa using at_
    · refine ⟨old, old, es, es, metW, mW, checkW, payW, hOld, (left.other _ hSlot).trans hOld, tx.view, tx.view,
        at_, ?_, checked, entryW⟩
      unfold ColdWildcardTracked.behindHead
      rw [ite_eq_right hSlot]; exact at_
  · rw [left.frame]; exact Or.inr (ne_unfit inside)
  · rw [left.frame]; exact next

/-- Native `unsent` of the prepared wildcard, with any number of others queued. -/
theorem coldWildcardMany_unsent_selected_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {pos : Nat}
    {resolvedAddr : addresses.Address}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h
      (before ++ ⟨occ, pos, .prepared resolvedAddr⟩ :: after) refusal wcLog)
    (run : udpUnsent mem s now why = ok s') :
    refusal = none ∧ s.send_error = none ∧ pos = 0 ∧ s.chosen = occ.slot ∧
    resolvedAddr = coldWildcardResolvedAddr occ.family s.source4 s.source6 ∧
    ColdWildcardUnsent mem s s' occ why ∧
    (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
    (∀ t ∈ before ++ after, t.KeptBehindHead mem s.rows s'.rows occ.slot) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map (·.behindHead occ.slot))
      (some (occ, why)) (wcLog ++ [.unsentRefusal occ why]) := by
  obtain ⟨head, chosen, noError, address⟩ : pos = 0 ∧ s.chosen = occ.slot ∧ s.send_error = none ∧
      resolvedAddr = coldWildcardResolvedAddr occ.family s.source4 s.source6 := by
    obtain ⟨q, _, st⟩ := rel
    obtain ⟨hPos, hChosen, hError, _, hAddr⟩ :=
      st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)
    exact ⟨hPos, hChosen, hError, by rw [st.body.config.source4, st.body.config.source6]; exact hAddr⟩
  obtain ⟨none_, left, behind, kept, next⟩ := unsent_tracked_head storage rel head rfl chosen noError run
  exact ⟨none_, noError, head, chosen, address, left, behind, kept, next⟩

/-- Native `prepare` chose the wildcard tracked at index 0 and IP refused its
SEND. The wildcard's source check may have held or not been made: native
`prepare` takes it unchecked when the host has a source in its family. -/
theorem coldWildcardMany_prepare_unsent_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s1 s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now later : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (prepare : udpPrepare mem s now = ok (some header, s1)) (selected : s1.chosen = occ.slot)
    (run : udpUnsent mem s1 later why = ok s') :
    refusal = none ∧ (∃ s0, ColdWildcardPrepared mem n s s0 s1 now occ header) ∧
    ColdWildcardUnsent mem s1 s' occ why ∧
    (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
    (∀ t ∈ before ++ after, t.KeptBehindHead mem s.rows s'.rows occ.slot) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h
      ((before ++ after).map fun t => t.settled.behindHead occ.slot) (some (occ, why))
      (wcLog ++ [.prepareSelectSource occ (coldWildcardResolvedAddr occ.family s.source4 s.source6),
        .unsentRefusal occ why]) := by
  have behind : ∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos := by
    obtain ⟨_, _, st⟩ := rel
    exact coldWildcard_behind_head st.body.ordered rfl
  -- The tracker of the chosen wildcard after `prepare`, checked or not.
  obtain ⟨none_, phase', check, queued, prepared, kept, wcLog₁, rel₁⟩ :
      refusal = none ∧ ∃ phase' check, phase'.queuedCheck = some check ∧
      (∃ s0, ColdWildcardPrepared mem n s s0 s1 now occ header) ∧
      (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after, t.Kept mem s.rows s1.rows) ∧
      ∃ wcLog₁, ColdWildcardManyRel mem c₀ facts₀ n s1 l h
        (before.map (·.settled) ++ ⟨occ, 0, phase'⟩ :: after.map (·.settled)) none wcLog₁ := by
    cases phase with
    | unchecked =>
      obtain ⟨none_, _, _, prepared, kept, _, next⟩ :=
        coldWildcardMany_prepare_unchecked_of_run storage rel prepare selected
      exact ⟨none_, _, _, rfl, prepared, kept, _, next⟩
    | pendingUnsentRefusal _ =>
      obtain ⟨_, _, st⟩ := rel
      exact (st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)).elim
    | _ =>
      obtain ⟨none_, _, prepared, kept, _, next⟩ :=
        coldWildcardMany_prepare_selected_of_run storage rel rfl prepare selected
      exact ⟨none_, _, _, rfl, prepared, kept, _, next⟩
  have noError : s1.send_error = none := by
    obtain ⟨s0, p⟩ := prepared
    have frame := p.select.frame
    unfold UdpPullFrame at frame
    rw [p.state]
    change s0.send_error = none
    rw [frame]; exact p.noError
  obtain ⟨_, left, _, moved, next⟩ := unsent_tracked_head storage rel₁ rfl queued selected noError run
  refine ⟨none_, prepared, left, behind, fun t ht => ?_, ?_⟩
  · have old : t ∈ before ++ ⟨occ, 0, phase⟩ :: after := (List.mem_append.mp ht).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    obtain ⟨sk, sk₁, es, met, pay, m, check, hR, hR₁, sameTx, _, view, at_, checked, entry⟩ := kept t old
    obtain ⟨sk₁', new, es₁, es', met₁, m₁, _, pay₁, hR₁', hNew, view₁, view', at₁, at', _, _⟩ :=
      moved t.settled (by rw [← List.map_append]; exact List.mem_map_of_mem ht)
    obtain rfl := Option.some.inj (Library.ok_inj (hR₁.symm.trans hR₁'))
    obtain ⟨rfl, rfl, rfl⟩ := view_det view view₁
    obtain rfl := Option.some.inj (at_.symm.trans at₁)
    have samePos : (t.settled.behindHead occ.slot).pos = (t.behindHead occ.slot).pos := by
      unfold ColdWildcardTracked.behindHead
      change (if t.occ.slot = occ.slot then _ else _ : ColdWildcardTracked).pos = _
      split <;> rfl
    exact ⟨sk, new, es, es', met, m, check, pay, hR, hNew, sameTx ▸ view, view', at_, samePos ▸ at', checked, entry⟩
  · rw [← List.map_append, List.map_map] at next
    exact next

end ColdWildcardManyUnsent

#print axioms ColdWildcardManyBody.with_refusal
#print axioms coldWildcardMany_unsent_selected_of_run
#print axioms coldWildcardMany_prepare_unsent_of_run

end StackGlue.Poll

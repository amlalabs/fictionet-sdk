import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody

/-! # Native `prepare` of one queued cold UDP wildcard among any number

The run chose the row whose first entry is the tracked wildcard. That wildcard
gets the source native code resolved; every queue, the other wildcards, the
ordinary run and the pull history stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPrepare

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem slot_ne_max {i n : Usize} (lt : i.val < n.val) : i ≠ core.num.Usize.MAX := by
  rintro rfl
  have top : (core.num.Usize.MAX).val = Usize.max := rfl
  scalar_tac

/-- Both cases at once. `phase'` is the phase of the chosen wildcard afterwards. -/
private theorem prepare_tracked_head {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {phase phase' : ColdWildcardPhase} {check : SourceCheck}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog wcLog' : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (queued : phase.queuedCheck = some check) (queued' : phase'.queuedCheck = some check)
    (allowed : ∀ c : Cfg, c.s4 = s.source4 → c.s6 = s.source6 →
      coldWildcardFallbackOk occ.family c.s4 c.s6 = true →
      ColdWildcardTracked.QueuedPhase ⟨occ, 0, phase'⟩ c occ.slot none)
    (run : udpPrepare mem s now = ok (some header, s')) (selected : s'.chosen = occ.slot) :
    refusal = none ∧ coldWildcardFallbackOk occ.family s.source4 s.source6 = true ∧
    (∃ s1, ColdWildcardPrepared mem n s s1 s' now occ header) ∧
    (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after, t.Kept mem s.rows s'.rows) ∧
    (s.chosen = core.num.Usize.MAX ∨ s.chosen = occ.slot → ∀ t ∈ before ++ after, t.settled = t) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h
      (before.map (·.settled) ++ ⟨occ, 0, phase'⟩ :: after.map (·.settled)) none wcLog' := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨q, tagged, st⟩ := rel
  have b := st.body
  have hMem : (⟨occ, 0, phase⟩ : ColdWildcardTracked) ∈ before ++ ⟨occ, 0, phase⟩ :: after :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨sock, m, rest, met, pay, hRow, _, queue, entry⟩ := b.tracked_head hMem rfl queued
  obtain ⟨s1, prepared, unchecked⟩ := coldWildcard_prepare_head_of_run laws b.count (b.present _ hMem).1
    hRow queue.view (ColdWildcardPhase.queuedCheck_cases queued) entry run selected
  have noError := prepared.noError
  have frame := prepared.select.frame
  unfold UdpPullFrame at frame
  have state : s' = { s with
      rows := s1.rows, deferred_at := s1.deferred_at, chosen := occ.slot, turn := s1.turn } := by
    rw [prepared.state]; conv_lhs => rw [frame]
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  have fallback : coldWildcardFallbackOk occ.family (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6 = true := by
    have old := b.queuedPhase _ hMem
    unfold ColdWildcardTracked.QueuedPhase at old
    cases phase with
    | unchecked => rw [← b.config.source4, ← b.config.source6]; exact unchecked (Option.some.inj queued).symm
    | syncedHeld => exact old
    | prepared _ => exact old.2.2.2.1
    | pendingUnsentRefusal _ => exact old.elim
  have keep : ∀ w ∈ before ++ after, w ∈ before ++ ⟨occ, 0, phase⟩ :: after := fun w hw =>
    (List.mem_append.mp hw).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have chose := b.settled.with_deferrals (deferredAt := s1.deferred_at) (turn := s1.turn)
    (chosen := occ.slot) laws prepared.select.count prepared.select.rows
  refine ⟨rfl, by rw [b.config.source4, b.config.source6]; exact fallback, ⟨s1, prepared⟩,
    fun t ht => ?_, fun idle t ht => ?_, q, tagged, st.run, st.kept, ?_, ?_, st.slotSound⟩
  · obtain ⟨lt, old, readOld⟩ := b.present t ht
    obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old lt readOld).tx
    obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards t ht rfl
    obtain ⟨d, readNew⟩ := (prepared.select.rows _ lt).2 old readOld
    exact ⟨old, { old with deferred := d }, es, met, pay, m, check, readOld,
      by rw [prepared.state]; exact readNew, rfl, rfl, tx.view, at_, checked, entry⟩
  · have old := b.queuedPhase t (keep t ht)
    unfold ColdWildcardTracked.QueuedPhase at old
    obtain ⟨o, pos, phase⟩ := t
    unfold ColdWildcardTracked.settled
    cases phase with
    | prepared _ =>
      obtain ⟨hPos, hChosen, _⟩ := old
      rcases idle with hMax | hSame
      · have lt := (b.present _ (keep _ ht)).1
        exact (slot_ne_max lt (hChosen.symm.trans hMax)).elim
      · have := coldWildcard_behind_head b.ordered rfl _ ht (hChosen.symm.trans hSame)
        dsimp only at this hPos; omega
    | _ => rfl
  · rw [state]; exact Or.inl noError
  · rw [state]
    rw [List.map_append, List.map_cons] at chose
    have all : ∀ ts : List ColdWildcardTracked, List.Forall₂ ColdWildcardTracked.SameEntry ts ts :=
      fun ts => by
        induction ts with
        | nil => exact .nil
        | cons t ts ih => exact .cons (.refl t) ih
    have same_ : ColdWildcardTracked.SameEntry (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled
        ⟨occ, 0, phase'⟩ :=
      ⟨rfl, rfl, queued'.trans (queued.symm.trans (ColdWildcardTracked.settled_check ⟨occ, 0, phase⟩).symm)⟩
    refine chose.with_selection (List.rel_append (all _) (.cons same_ (all _))) fun t ht => ?_
    rcases List.mem_append.mp ht with hB | hA
    · exact chose.queuedPhase t (List.mem_append_left _ hB)
    · rcases List.mem_cons.mp hA with rfl | hA
      · change ColdWildcardTracked.QueuedPhase _ _ occ.slot s.send_error
        rw [noError]
        exact allowed _ b.config.source4.symm b.config.source6.symm fallback
      · exact chose.queuedPhase t (List.mem_append_right _ (List.mem_cons_of_mem _ hA))

/-- Native `prepare` chose the row of the wildcard tracked at index 0, whose
source check held. It may have been prepared before and not sent. -/
theorem coldWildcardMany_prepare_selected_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (held : phase.queuedCheck = some .Held)
    (run : udpPrepare mem s now = ok (some header, s')) (selected : s'.chosen = occ.slot) :
    let resolvedAddr := coldWildcardResolvedAddr occ.family s.source4 s.source6
    refusal = none ∧ resolvedAddr ≠ coldWildcardZeroAddr occ.family ∧
    (∃ s1, ColdWildcardPrepared mem n s s1 s' now occ header) ∧
    (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after, t.Kept mem s.rows s'.rows) ∧
    (s.chosen = core.num.Usize.MAX ∨ s.chosen = occ.slot → ∀ t ∈ before ++ after, t.settled = t) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h
      (before.map (·.settled) ++ ⟨occ, 0, .prepared resolvedAddr⟩ :: after.map (·.settled))
      none (wcLog ++ [.prepareSelectSource occ resolvedAddr]) := by
  intro resolvedAddr
  obtain ⟨none_, fallback, prepared, kept, same_, next⟩ := prepare_tracked_head storage
    (phase' := .prepared resolvedAddr) rel held rfl
    (fun c h4 h6 ok_ => ⟨rfl, rfl, rfl, ok_, by dsimp only [resolvedAddr]; rw [h4, h6]⟩) run selected
  exact ⟨none_, coldWildcard_resolved_ne_zero fallback, prepared, kept, same_, next⟩

/-- The same when the wildcard was queued after the last source check. Native
code takes it without one, because the host has a source in its family. Its
queued entry stays unchecked, so its phase does too. -/
theorem coldWildcardMany_prepare_unchecked_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, .unchecked⟩ :: after) refusal wcLog)
    (run : udpPrepare mem s now = ok (some header, s')) (selected : s'.chosen = occ.slot) :
    let resolvedAddr := coldWildcardResolvedAddr occ.family s.source4 s.source6
    refusal = none ∧ resolvedAddr ≠ coldWildcardZeroAddr occ.family ∧
    coldWildcardFallbackOk occ.family s.source4 s.source6 = true ∧
    (∃ s1, ColdWildcardPrepared mem n s s1 s' now occ header) ∧
    (∀ t ∈ before ++ ⟨occ, 0, .unchecked⟩ :: after, t.Kept mem s.rows s'.rows) ∧
    (s.chosen = core.num.Usize.MAX ∨ s.chosen = occ.slot → ∀ t ∈ before ++ after, t.settled = t) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h
      (before.map (·.settled) ++ ⟨occ, 0, .unchecked⟩ :: after.map (·.settled))
      none (wcLog ++ [.prepareSelectSource occ resolvedAddr]) := by
  obtain ⟨none_, fallback, prepared, kept, same_, next⟩ := prepare_tracked_head storage
    (phase' := .unchecked) rel rfl rfl (fun _ _ _ _ => trivial) run selected
  exact ⟨none_, coldWildcard_resolved_ne_zero fallback, fallback, prepared, kept, same_, next⟩

end ColdWildcardManyPrepare

#print axioms coldWildcardMany_prepare_selected_of_run
#print axioms coldWildcardMany_prepare_unchecked_of_run

end StackGlue.Poll

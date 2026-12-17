import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative

/-! # Native `emit` of one queued cold UDP wildcard among any number

The wildcard `prepare` chose leaves its row as the UDP datagram from the source
native code resolved. The wildcards behind it on the row move up one place, and
the ordinary run and the pull history, which never held it, stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyEmit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Both cases at once: the chosen wildcard `t` is the first entry of its row. -/
private theorem emit_tracked_head {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {t : ColdWildcardTracked} {check : SourceCheck}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog wcLog' : List ColdWildcardEvent} {now : U64} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ t :: after) refusal wcLog)
    (head : t.pos = 0) (queued : t.phase.queuedCheck = some check)
    (chosen : s.chosen = t.occ.slot) (noError : s.send_error = none)
    (size : out.length = 8 + t.occ.payload.length) (small : 8 + t.occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', wire)) :
    refusal = none ∧ ColdWildcardEmitted mem s s' t.occ wire ∧
    (∀ w ∈ before ++ after, w.occ.slot = t.occ.slot → 0 < w.pos) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map (·.behindHead t.occ.slot)) none
      wcLog' := by
  obtain ⟨q, tagged, st⟩ := rel
  have b := st.body
  have hMem : t ∈ before ++ t :: after := List.mem_append_right _ List.mem_cons_self
  have behind := coldWildcard_behind_head b.ordered head
  obtain ⟨sock, m, rest, met, pay, hRow, wait, queue, entry⟩ := b.tracked_head hMem head queued
  have emitted := coldWildcard_emit_head_of_run storage.rows hRow wait queue.view
    (ColdWildcardPhase.queuedCheck_cases queued) entry chosen size small run
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  obtain ⟨sock0, tx', m0, rest0, met0, _, pay0, hRow0, hAt, view0, _, view'⟩ := emitted.row
  obtain rfl := Option.some.inj (Library.ok_inj (hRow0.symm.trans hRow))
  obtain ⟨sameEntries, rfl, rfl⟩ := view_det view0 queue.view
  obtain ⟨rfl, rfl⟩ := List.cons.inj sameEntries
  have left : UdpRefuseHead mem s { s with rows := s'.rows } t.occ.slot sock0 rest0 met0 pay0 tx' :=
    ⟨rfl, view', emitted.count, by rw [← wait]; exact hAt, emitted.other⟩
  have taken := b.pop_wildcard (b.present t hMem).1 hRow queue
    (coldWildcardAt_iff.mpr ⟨t, hMem, rfl, head⟩) left noError s.send_error_at
  rw [coldWildcardAfterDrops_head b.ordered head] at taken
  have sameState : ({ s with rows := s'.rows, send_error := none } : Udp UM U P Rows Addr) =
      { s with rows := s'.rows } := by rw [← noError]
  dsimp only at taken
  rw [sameState] at taken
  have phases : ∀ w ∈ (before ++ after).map (·.behindHead t.occ.slot),
      w.QueuedPhase (cfgWithLive c₀ q.live) core.num.Usize.MAX s.send_error := fun w hw => by
    have old := taken.queuedPhase w hw
    obtain ⟨w0, h0, rfl⟩ := List.mem_map.mp hw
    have samePhase : (w0.behindHead t.occ.slot).phase = w0.phase := by
      unfold ColdWildcardTracked.behindHead; split <;> rfl
    have keep : w0 ∈ before ++ t :: after := (List.mem_append.mp h0).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have prior := b.queuedPhase w0 keep
    unfold ColdWildcardTracked.QueuedPhase at old prior ⊢
    rw [samePhase] at old ⊢
    cases hP : w0.phase with
    | prepared _ =>
      rw [hP] at prior
      have := behind w0 h0 (prior.2.1.symm.trans chosen)
      omega
    | _ => rw [hP] at old; exact old
  refine ⟨rfl, emitted, behind, q, tagged, st.run, st.kept, ?_, ?_, st.slotSound⟩
  · rw [emitted.frame]; exact Or.inl noError
  · rw [emitted.frame]
    refine taken.with_selection ?_ phases
    generalize (before ++ after).map (·.behindHead t.occ.slot) = ts
    induction ts with
    | nil => exact .nil
    | cons w ws ih => exact .cons (.refl w) ih

/-- Native `emit` of the prepared wildcard, with any number of others queued. -/
theorem coldWildcardMany_emit_selected_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {pos : Nat}
    {resolvedAddr : addresses.Address}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h
      (before ++ ⟨occ, pos, .prepared resolvedAddr⟩ :: after) refusal wcLog)
    (size : out.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', wire)) :
    refusal = none ∧ pos = 0 ∧ s.chosen = occ.slot ∧
    resolvedAddr = coldWildcardResolvedAddr occ.family s.source4 s.source6 ∧
    ColdWildcardEmitted mem s s' occ wire ∧
    (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map (·.behindHead occ.slot)) none
      (wcLog ++ [.emitReachedSource occ resolvedAddr wire.val]) := by
  obtain ⟨head, chosen, noError, address⟩ : pos = 0 ∧ s.chosen = occ.slot ∧ s.send_error = none ∧
      resolvedAddr = coldWildcardResolvedAddr occ.family s.source4 s.source6 := by
    obtain ⟨q, _, st⟩ := rel
    obtain ⟨hPos, hChosen, hError, _, hAddr⟩ :=
      st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)
    exact ⟨hPos, hChosen, hError, by rw [st.body.config.source4, st.body.config.source6]; exact hAddr⟩
  obtain ⟨none_, emitted, behind, next⟩ := emit_tracked_head storage rel head rfl chosen noError size small run
  exact ⟨none_, head, chosen, address, emitted, behind, next⟩

/-- The same for a wildcard native `prepare` took unchecked. -/
theorem coldWildcardMany_emit_unchecked_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, .unchecked⟩ :: after) refusal wcLog)
    (chosen : s.chosen = occ.slot) (noError : s.send_error = none)
    (size : out.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', wire)) :
    refusal = none ∧ ColdWildcardEmitted mem s s' occ wire ∧
    (∀ t ∈ before ++ after, t.occ.slot = occ.slot → 0 < t.pos) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map (·.behindHead occ.slot)) none
      (wcLog ++ [.emitReachedSource occ (coldWildcardResolvedAddr occ.family s.source4 s.source6) wire.val]) :=
  emit_tracked_head storage rel rfl rfl chosen noError size small run

/-- The last queued wildcard sent: the ordinary retained relation, on the same
run and history. -/
theorem coldWildcardMany_emit_last_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {resolvedAddr : addresses.Address}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h [⟨occ, pos, .prepared resolvedAddr⟩] refusal wcLog)
    (size : out.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem s now out = ok (s', wire)) :
    ColdWildcardEmitted mem s s' occ wire ∧ RetainedUdpBundleRel mem c₀ facts₀ n s' l h :=
  let ⟨_, _, _, _, emitted, _, next⟩ := coldWildcardMany_emit_selected_of_run (before := []) (after := [])
    storage rel size small run
  ⟨emitted, coldWildcardMany_nil_iff.mp next⟩

end ColdWildcardManyEmit

#print axioms coldWildcardMany_emit_selected_of_run
#print axioms coldWildcardMany_emit_unchecked_of_run
#print axioms coldWildcardMany_emit_last_of_run

end StackGlue.Poll

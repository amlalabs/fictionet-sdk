import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody

/-! # Native `prepare` that chose an ordinary send, next to queued cold wildcards

Every queue, every tracked wildcard, the ordinary run and the pull history stay.
A wildcard an earlier `prepare` had chosen goes back to `.syncedHeld`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardOrdinaryPrepare

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private theorem slot_ne_max {i n : Usize} (lt : i.val < n.val) : i ≠ core.num.Usize.MAX := by
  rintro rfl
  have top : (core.num.Usize.MAX).val = Usize.max := rfl
  scalar_tac

theorem coldWildcardMany_prepare_ordinary_state {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog)
    (run : udpPrepare mem s now = ok (some header, s'))
    (ordinary : coldWildcardAt tracked s'.chosen 0 = false) :
    refusal = none ∧ (∃ s1, UdpPreparedHead mem n s s1 s' now header) ∧
    (∀ t ∈ tracked, t.Kept mem s.rows s'.rows) ∧
    (s.chosen = core.num.Usize.MAX ∨ s.chosen = s'.chosen → ∀ t ∈ tracked, t.settled = t) ∧
    ColdWildcardManyTableState mem c₀ facts₀ n s' l h q tagged (tracked.map (·.settled)) none wcLog ∧
    ∃ earlier packet later src addrs out,
      ColdWildcardOrdinarySelected mem c₀ s' q tagged earlier later packet src addrs out header := by
  have laws := udpRowsOkOfLawful storage.rows
  have b := st.body
  obtain ⟨s1, prepared⟩ := udp_prepare_head_of_run laws b.count b.boot.mode b.bootstrapMode
    (fun i sock lt hRow => let ⟨es, met, pay, tx⟩ := (b.fifo i sock lt hRow).tx; ⟨es, met, pay, tx.view⟩) run
  have noError := prepared.noError
  have frame := prepared.select.frame
  unfold UdpPullFrame at frame
  have state : s' = { s with
      rows := s1.rows, deferred_at := s1.deferred_at, chosen := s'.chosen, turn := s1.turn } := by
    conv_lhs => rw [prepared.state, frame]
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  have next : ColdWildcardManyTableState mem c₀ facts₀ n s' l h q tagged (tracked.map (·.settled)) none wcLog := by
    refine ⟨st.run, st.kept, ?_, ?_, st.slotSound⟩
    · rw [state]; exact Or.inl noError
    · rw [state]
      exact b.settled.with_deferrals (deferredAt := s1.deferred_at) (turn := s1.turn)
        (chosen := s'.chosen) laws prepared.select.count prepared.select.rows
  have same_ : ∀ i k, coldWildcardAt (tracked.map (·.settled)) i k = coldWildcardAt tracked i k :=
    coldWildcardAt_map (f := (·.settled)) ColdWildcardTracked.settled_same tracked
  refine ⟨rfl, ⟨s1, prepared⟩, fun t ht => ?_, fun idle t ht => ?_, next,
    (next.ordinary_selected prepared.ready (by rw [same_]; exact ordinary)).2⟩
  · obtain ⟨lt, old, readOld⟩ := b.present t ht
    obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old lt readOld).tx
    obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards t ht rfl
    obtain ⟨d, readNew⟩ := (prepared.select.rows _ lt).2 old readOld
    exact ⟨old, { old with deferred := d }, es, met, pay, m, check, readOld,
      by rw [prepared.state]; exact readNew, rfl, rfl, tx.view, at_, checked, entry⟩
  · have old := b.queuedPhase t ht
    have lt := (b.present t ht).1
    unfold ColdWildcardTracked.QueuedPhase at old
    obtain ⟨o, pos, phase⟩ := t
    unfold ColdWildcardTracked.settled
    cases phase with
    | prepared _ =>
      obtain ⟨hPos, hChosen, _⟩ := old
      rcases idle with hMax | hSame
      · exact (slot_ne_max lt (hChosen.symm.trans hMax)).elim
      · have found := coldWildcardAt_iff.mpr ⟨_, ht, hChosen.symm.trans hSame, hPos⟩
        rw [ordinary] at found; cases found
    | _ => rfl

/-- The same in relation form. -/
theorem coldWildcardMany_prepare_ordinary_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : udpPrepare mem s now = ok (some header, s'))
    (ordinary : coldWildcardAt tracked s'.chosen 0 = false) :
    refusal = none ∧ (∃ s1, UdpPreparedHead mem n s s1 s' now header) ∧
    (∀ t ∈ tracked, t.Kept mem s.rows s'.rows) ∧
    (s.chosen = core.num.Usize.MAX ∨ s.chosen = s'.chosen → ∀ t ∈ tracked, t.settled = t) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h (tracked.map (·.settled)) none wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨none_, prepared, kept, same_, next, _⟩ :=
    coldWildcardMany_prepare_ordinary_state storage st run ordinary
  exact ⟨none_, prepared, kept, same_, q, tagged, next⟩

end ColdWildcardOrdinaryPrepare

#print axioms coldWildcardMany_prepare_ordinary_state
#print axioms coldWildcardMany_prepare_ordinary_of_run

end StackGlue.Poll

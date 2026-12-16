import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative

/-! # Native `deferred` of one queued cold UDP wildcard among any number

The SEND of the wildcard `prepare` chose has to wait. Unlike `unsent`, every
entry stays at its index, no report is made, and the source chosen for it is
forgotten: the next `prepare` chooses again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyDeferred

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsUd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `deferred` of the chosen row, which holds a socket, whatever is tracked. -/
private theorem deferred_tracked {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n i : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog wcLog' : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (inside : i.val < n.val) (live : ∃ sock, (uRowsUd mem).row s.rows i = ok (some sock))
    (chosen : s.chosen = i) (noError : s.send_error = none)
    (run : udpDeferred mem s now = ok s') :
    refusal = none ∧ s'.send_error = none ∧ UdpDeferredRow mem n s s' now i ∧
    (∀ t ∈ tracked, t.Kept mem s.rows s'.rows) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h (tracked.map (·.settled)) none wcLog' := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨q, tagged, st⟩ := rel
  have b := st.body
  have row := udp_deferred_row_of_run laws b.count (by rw [chosen]; exact inside) run
  rw [chosen] at row
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := b.report.1; rw [noError] at this; cases this
  subst noRefusal
  have frame : s' = { s with
      rows := s'.rows, deferred_at := s'.deferred_at, turn := s'.turn, chosen := core.num.Usize.MAX } := by
    by_cases early : now < core.num.U64.MAX
    · have f := (row.marked early).1
      generalize s'.rows = r at f ⊢
      generalize s'.turn = t at f ⊢
      subst f; rfl
    · rw [row.idle early]
  have rows : ∀ j, j.val < n.val → UdpRowKept mem s.rows s'.rows j := fun j _ => by
    by_cases hj : j = i
    · subst hj
      by_cases early : now < core.num.U64.MAX
      · exact ⟨fun hNone => (by obtain ⟨_, hSock⟩ := live; rw [hSock] at hNone; cases Library.ok_inj hNone),
          fun sock hSock => ⟨true, (row.marked early).2.2 sock hSock⟩⟩
      · rw [row.idle early]; exact ⟨id, fun sock hSock => ⟨sock.deferred, hSock⟩⟩
    · refine ⟨fun hNone => (row.other j hj).trans hNone, fun sock hSock => ⟨sock.deferred, (row.other j hj).trans hSock⟩⟩
  have free : s'.send_error = none := by rw [frame]; exact noError
  refine ⟨rfl, free, row, fun t ht => ?_, q, tagged, st.run, st.kept, Or.inl free, ?_, st.slotSound⟩
  · obtain ⟨lt, old, readOld⟩ := b.present t ht
    obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old lt readOld).tx
    obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards t ht rfl
    obtain ⟨d, readNew⟩ := (rows _ lt).2 old readOld
    exact ⟨old, { old with deferred := d }, es, met, pay, m, check, readOld, readNew, rfl, rfl, tx.view,
      at_, checked, entry⟩
  · rw [frame]
    exact b.settled.with_deferrals laws row.count rows

/-- Native `deferred` of the prepared wildcard, with any number of others queued. -/
theorem coldWildcardMany_deferred_selected_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {pos : Nat}
    {resolvedAddr : addresses.Address}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h
      (before ++ ⟨occ, pos, .prepared resolvedAddr⟩ :: after) refusal wcLog)
    (run : udpDeferred mem s now = ok s') :
    refusal = none ∧ pos = 0 ∧ s.chosen = occ.slot ∧ s'.send_error = none ∧
    UdpDeferredRow mem n s s' now occ.slot ∧
    (∀ t ∈ before ++ ⟨occ, pos, .prepared resolvedAddr⟩ :: after, t.Kept mem s.rows s'.rows) ∧
    (∀ t ∈ before ++ after, t.settled = t) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h (before ++ ⟨occ, 0, .syncedHeld⟩ :: after) none wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  have hMem : (⟨occ, pos, .prepared resolvedAddr⟩ : ColdWildcardTracked) ∈
      before ++ ⟨occ, pos, .prepared resolvedAddr⟩ :: after := List.mem_append_right _ List.mem_cons_self
  obtain ⟨head, chosen, noError, _⟩ := st.body.queuedPhase _ hMem
  dsimp only at head chosen
  subst head
  obtain ⟨none_, free, row, kept, next⟩ := deferred_tracked storage ⟨q, tagged, st⟩
    (st.body.present _ hMem).1 (st.body.present _ hMem).2 chosen noError run
  have others : ∀ t ∈ before ++ after, t.settled = t := fun t ht => by
    have old := st.body.queuedPhase t ((List.mem_append.mp ht).elim (List.mem_append_left _)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have behind := coldWildcard_behind_head st.body.ordered rfl t ht
    obtain ⟨o, pos, phase⟩ := t
    unfold ColdWildcardTracked.QueuedPhase at old
    unfold ColdWildcardTracked.settled
    cases phase with
    | prepared _ =>
      have := behind (old.2.1.symm.trans chosen)
      have := old.1
      dsimp only at *; omega
    | _ => rfl
  refine ⟨none_, rfl, chosen, free, row, kept, others, ?_⟩
  have same_ : ∀ ts : List ColdWildcardTracked, (∀ t ∈ ts, t.settled = t) → ts.map (·.settled) = ts :=
    fun ts each => (List.map_congr_left each).trans (List.map_id ts)
  rw [List.map_append, List.map_cons, same_ before fun t ht => others t (List.mem_append_left _ ht),
    same_ after fun t ht => others t (List.mem_append_right _ ht)] at next
  exact next

/-- Native `prepare` chose the wildcard tracked at index 0, checked or not, and
its SEND has to wait. -/
theorem coldWildcardMany_prepare_deferred_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s1 s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now later : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h (before ++ ⟨occ, 0, phase⟩ :: after) refusal wcLog)
    (prepare : udpPrepare mem s now = ok (some header, s1)) (selected : s1.chosen = occ.slot)
    (run : udpDeferred mem s1 later = ok s') :
    refusal = none ∧ s'.send_error = none ∧
    (∃ s0, ColdWildcardPrepared mem n s s0 s1 now occ header) ∧
    UdpDeferredRow mem n s1 s' later occ.slot ∧
    (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after, t.Kept mem s.rows s'.rows) ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h
      ((before ++ ⟨occ, 0, phase⟩ :: after).map (·.settled)) none
      (wcLog ++ [.prepareSelectSource occ (coldWildcardResolvedAddr occ.family s.source4 s.source6)]) := by
  obtain ⟨none_, prepared, kept, wcLog₁, phase', same_, rel₁⟩ :
      refusal = none ∧ (∃ s0, ColdWildcardPrepared mem n s s0 s1 now occ header) ∧
      (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after, t.Kept mem s.rows s1.rows) ∧
      ∃ wcLog₁ phase', (⟨occ, 0, phase'⟩ : ColdWildcardTracked).settled =
          (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled ∧
        ColdWildcardManyRel mem c₀ facts₀ n s1 l h
          (before.map (·.settled) ++ ⟨occ, 0, phase'⟩ :: after.map (·.settled)) none wcLog₁ := by
    cases phase with
    | unchecked =>
      obtain ⟨none_, _, _, prepared, kept, _, next⟩ :=
        coldWildcardMany_prepare_unchecked_of_run storage rel prepare selected
      exact ⟨none_, prepared, kept, _, _, rfl, next⟩
    | pendingUnsentRefusal _ =>
      obtain ⟨_, _, st⟩ := rel
      exact (st.body.queuedPhase _ (List.mem_append_right _ List.mem_cons_self)).elim
    | _ =>
      obtain ⟨none_, _, prepared, kept, _, next⟩ :=
        coldWildcardMany_prepare_selected_of_run storage rel rfl prepare selected
      exact ⟨none_, prepared, kept, _, .prepared (coldWildcardResolvedAddr occ.family s.source4 s.source6), rfl, next⟩
  have noError : s1.send_error = none := by
    obtain ⟨s0, p⟩ := prepared
    have frame := p.select.frame
    unfold UdpPullFrame at frame
    rw [p.state]
    change s0.send_error = none
    rw [frame]; exact p.noError
  have present : occ.slot.val < n.val ∧ ∃ sock, (uRowsUd mem).row s1.rows occ.slot = ok (some sock) := by
    obtain ⟨_, _, st⟩ := rel₁
    exact st.body.present _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨_, free, row, _, next⟩ := deferred_tracked storage rel₁ present.1 present.2 selected noError run
  refine ⟨none_, free, prepared, row, fun t ht => ?_, ?_⟩
  · obtain ⟨sk, sk₁, es, met, pay, m, check, hR, hR₁, sameTx, sameWait, view, at_, checked, entry⟩ := kept t ht
    obtain ⟨d, hR'⟩ : ∃ d, (uRowsUd mem).row s'.rows t.occ.slot = ok (some { sk₁ with deferred := d }) := by
      by_cases hSlot : t.occ.slot = occ.slot
      · by_cases early : later < core.num.U64.MAX
        · exact ⟨true, by rw [hSlot] at hR₁ ⊢; exact (row.marked early).2.2 sk₁ hR₁⟩
        · exact ⟨sk₁.deferred, by rw [row.idle early]; exact hR₁⟩
      · exact ⟨sk₁.deferred, (row.other _ hSlot).trans hR₁⟩
    exact ⟨sk, _, es, met, pay, m, check, hR, hR', sameTx, sameWait, view, at_, checked, entry⟩
  · have twice : ∀ ts : List ColdWildcardTracked, (ts.map (·.settled)).map (·.settled) = ts.map (·.settled) :=
      fun ts => by
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        obtain ⟨o, pos, phase⟩ := t
        cases phase <;> rfl
    rw [List.map_append, List.map_cons, twice, twice, same_] at next
    rw [List.map_append, List.map_cons]
    exact next

end ColdWildcardManyDeferred

#print axioms coldWildcardMany_deferred_selected_of_run
#print axioms coldWildcardMany_prepare_deferred_of_run

end StackGlue.Poll

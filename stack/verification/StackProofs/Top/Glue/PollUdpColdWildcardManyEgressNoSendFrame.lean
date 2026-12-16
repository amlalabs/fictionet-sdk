import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentDeferred
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncOwingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads

/-! # Native UDP `prepare` and `deferred` when no cold wildcard is sent

With nothing to send, or with an ordinary packet first on the chosen row, the
queues, the tracked indices and the ordinary run stay. Only the deferral marks
and the sender selection change. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNoSendFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A `prepare` that answered nothing only forgot the choice after its selection. -/
private theorem prepare_chose_none {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 s' : UdpState}
    {now : U64} {r : Option Usize} (noError : s.send_error = none) (sel : UdpSelectRun mem n s now s1 r)
    (run : udpPrepare mem s now = ok (none, s')) : s' = { s1 with chosen := core.num.Usize.MAX } := by
  have hSelect := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [noError] at run
  rw [hSelect] at run
  simp only [bind_ok, Std.uncurry_apply_pair] at run
  cases r with
  | none => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
  | some i =>
    obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
    | some m =>
      obtain ⟨unspecified, _, run⟩ := Library.bind_ok_inv run
      cases unspecified with
      | true =>
        simp only [↓reduceIte] at run
        unfold Udp.prepare_unspecified at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Prod.mk.inj (Library.ok_inj run)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨b, _, run⟩ := Library.bind_ok_inv run
        cases b with
        | false => exact (Prod.mk.inj (Library.ok_inj run)).2.symm
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Prod.mk.inj (Library.ok_inj run)).1

/-- While a SEND error is owed, `prepare` only forgets the choice. -/
private theorem prepare_of_owed {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (owed : s.send_error ≠ none) (run : udpPrepare mem s now = ok (o, s')) :
    o = none ∧ s' = { s with chosen := core.num.Usize.MAX } := by
  cases hErr : s.send_error with
  | none => exact (owed hErr).elim
  | some _ =>
    simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hErr] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, rfl⟩

/-- With no SEND error owed, no wildcard's refusal is. -/
private theorem no_refusal {mem : memory.Memory UM U P Rows Addr} {s : UdpState} {n : Usize}
    {errors : List StackBoundary.SendRefusal}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (free : s.send_error = none) (report : ColdWildcardManyReport mem s errors n refusal) :
    refusal = none := by
  cases refusal with
  | none => rfl
  | some r => have := report.1; rw [free] at this; cases this

/-- Native `prepare` while a SEND error is owed only forgets the choice. -/
theorem ColdWildcardManyOwingState.prepare_owed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))} {now : U64}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n s l h q tagged tracked refusal)
    (owed : s.send_error ≠ none) (run : udpPrepare mem s now = ok (o, s')) :
    o = none ∧ s' = { s with chosen := core.num.Usize.MAX } ∧ tracked.map (·.settled) = tracked ∧
    ColdWildcardManyOwingState mem c₀ facts₀ n s' l h q tagged tracked refusal := by
  obtain ⟨rfl, rfl⟩ := prepare_of_owed owed run
  have phases := st.phases_of_owed owed
  refine ⟨rfl, rfl, (List.map_congr_left fun t ht => ?_).trans (List.map_id _), st.run, st.kept, st.notUnfit,
    st.body.with_selection (turn := s.turn) ?_ fun t ht => ?_, fun free => (owed free).elim⟩
  · obtain ⟨o, p, phase⟩ := t
    rcases phases _ ht with h | h <;> dsimp only at h <;> subst h <;> rfl
  · induction tracked with
    | nil => exact .nil
    | cons t ts ih => exact List.forall₂_same.mpr fun t _ => .refl t
  · have old := st.body.queuedPhase t ht
    unfold ColdWildcardTracked.QueuedPhase at old ⊢
    rcases phases t ht with h | h <;> rw [h] at old ⊢ <;> exact old

/-- Native `prepare` had nothing to send, from the many-wildcard relation. -/
theorem coldWildcardMany_prepare_none_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNf mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : udpPrepare mem s now = ok (none, s')) :
    ColdWildcardManyRel mem c₀ facts₀ n s' l h (tracked.map (·.settled)) refusal wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  by_cases free : s.send_error = none
  · obtain rfl := no_refusal free st.body.report
    obtain ⟨s1, r, sel⟩ := udp_select_run laws st.body.count now
    obtain rfl := prepare_chose_none free sel run
    refine ⟨q, tagged, st.with_deferrals laws ?_ sel.count sel.rows⟩
    have frame := sel.frame
    unfold UdpPullFrame at frame ⊢
    conv_lhs => rw [frame]
  · obtain ⟨-, rfl, same_, next⟩ := ColdWildcardManyOwingState.prepare_owed
      ⟨st.run, st.kept, st.notUnfit, st.body, fun _ => st.slotSound⟩ free run
    rw [same_]
    exact ⟨q, tagged, next.run, next.kept, next.notUnfit, next.body, st.slotSound⟩

/-- Native `prepare` at `now` took the row `i`, whose first entry is an ordinary packet. -/
structure OrdinaryHeadPrepared (mem : memory.Memory UM U P Rows Addr) (n : Usize)
    (s s' : UdpState) (now : U64) (tracked : List ColdWildcardTracked) (i : Usize)
    (header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) : Prop where
  prepare : udpPrepare mem s now = ok (some header, s')
  chosen : s'.chosen = i
  inside : i.val < n.val
  row : ∃ sock, (uRowsNf mem).row s'.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize
  ordinary : coldWildcardAt tracked i 0 = false
  noError : s.send_error = none ∧ s'.send_error = none

/-- Native `prepare` took a row: its first entry is a tracked wildcard, or an
ordinary packet and the relation holds at the prepared state. -/
theorem coldWildcardMany_prepare_some_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNf mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : udpPrepare mem s now = ok (some header, s')) :
    refusal = none ∧
    ((∃ before after occ phase, tracked = before ++ ⟨occ, 0, phase⟩ :: after ∧ s'.chosen = occ.slot) ∨
      (OrdinaryHeadPrepared mem n s s' now tracked s'.chosen header ∧
        ColdWildcardManyRel mem c₀ facts₀ n s' l h (tracked.map (·.settled)) none wcLog)) := by
  obtain ⟨q, tagged, st⟩ := rel
  have free : s.send_error = none := Classical.byContradiction fun owed => by
    cases (prepare_of_owed owed run).1
  obtain rfl := no_refusal free st.body.report
  obtain ⟨s1, r, sel⟩ := udp_select_run laws st.body.count now
  obtain ⟨i, rfl, rfl⟩ := prepare_chose free sel run
  obtain ⟨inside, live⟩ := sel.chosen i rfl
  have frame := sel.frame
  unfold UdpPullFrame at frame
  refine ⟨rfl, ?_⟩
  by_cases at_ : coldWildcardAt tracked i 0 = true
  · obtain ⟨t, ht, slot, pos⟩ := coldWildcardAt_iff.mp at_
    obtain ⟨before, after, rfl⟩ := List.append_of_mem ht
    obtain ⟨occ, p, phase⟩ := t
    dsimp only at slot pos
    subst pos
    exact .inl ⟨before, after, occ, phase, rfl, slot.symm⟩
  · refine .inr ⟨⟨run, rfl, inside, live, Bool.eq_false_iff.mpr at_, free, by rw [frame]; exact free⟩,
      q, tagged, st.with_deferrals laws ?_ sel.count sel.rows⟩
    unfold UdpPullFrame
    conv_lhs => rw [frame]

/-- Native `deferred` of any chosen row that holds a socket. The pull history
records it as it does for ordinary packets (`RetainedUdpBundleState.deferred`). -/
theorem coldWildcardMany_deferred_ordinary_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNf mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (free : s.send_error = none) (inside : s.chosen.val < n.val)
    (live : ∃ sock, (uRowsNf mem).row s.rows s.chosen = ok (some sock))
    (run : udpDeferred mem s now = ok s') :
    UdpDeferredRow mem n s s' now s.chosen ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l (h ++ [.deferred (callTime now)])
      (tracked.map (·.settled)) none wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain rfl := no_refusal free st.body.report
  have row := udp_deferred_row_of_run laws st.body.count inside run
  have frame : UdpPullFrame s s' := by
    unfold UdpPullFrame
    by_cases early : now < core.num.U64.MAX
    · have f := (row.marked early).1
      generalize s'.rows = r at f ⊢
      generalize s'.turn = t at f ⊢
      subst f; rfl
    · rw [row.idle early]
  have rows : ∀ j, j.val < n.val → UdpRowKept mem s.rows s'.rows j := fun j _ => by
    by_cases hj : j = s.chosen
    · subst hj
      by_cases early : now < core.num.U64.MAX
      · exact ⟨fun hNone => (by obtain ⟨_, hSock⟩ := live; rw [hSock] at hNone; cases Library.ok_inj hNone),
          fun sock hSock => ⟨true, (row.marked early).2.2 sock hSock⟩⟩
      · rw [row.idle early]; exact ⟨id, fun sock hSock => ⟨sock.deferred, hSock⟩⟩
    · exact ⟨fun hNone => (row.other j hj).trans hNone, fun sock hSock => ⟨sock.deferred, (row.other j hj).trans hSock⟩⟩
  have next := st.with_deferrals laws frame row.count rows
  have allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ []) := by
    simpa only [List.append_nil] using st.kept.allowed
  refine ⟨row, q, tagged, next.run, ?_, next.notUnfit, next.body.with_ups fun i => ?_, next.slotSound⟩
  · simpa only [List.append_nil] using
      kept_append_retained_events (step := [.deferred (callTime now)]) (events := []) st.kept allowed rfl rfl .nil .nil
  · rw [projectUdpHistory_append, ups_append]
    change handlePort (ups (projectUdpHistory h) ++ []) _ = _
    rw [List.append_nil]

end ColdWildcardManyNoSendFrame

#print axioms coldWildcardMany_prepare_none_of_run
#print axioms ColdWildcardManyOwingState.prepare_owed
#print axioms coldWildcardMany_prepare_some_of_run
#print axioms coldWildcardMany_deferred_ordinary_of_run

end StackGlue.Poll

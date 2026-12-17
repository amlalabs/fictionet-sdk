import StackProofs.Top.Glue.PollUdpRetainedSizeReport
import StackProofs.Top.Glue.PollUdpRetainedMixedProvenance
import StackProofs.Top.Glue.PollEntrySocketSyncReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section SizeDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "Tagged" => List (Usize × Udp.Host.PendingSend)

/-- The model correspondence needed at a concrete unfit queue front.
Selection and FIFO position follow from the actual front read. -/
def RetainedSizeFrontMatches (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (q : Udp.Host.RunWithResolution) (u : UdpState) (tagged : Tagged) : Prop :=
  ∀ {at_ sock m packet},
    UnfitFrontAt mem u.rows u.size4_max u.size6_max at_ sock m →
    (pendingAtRow at_ tagged).head? = some packet →
    packet.resolution.isFailed = false ∧
      ¬ Udp.Host.SendFits
        (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request

private theorem pending_head_of_unfit_front
    {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {q : Udp.Host.RunWithResolution} {u : UdpState}
    {n at_ : Usize} {sock : Socket U P} {m : Meta} {tagged : Tagged}
    (accepted : RetainedTableAccepted mem c q n u tagged)
    (inside : at_.val < n.val)
    (front : UnfitFrontAt mem u.rows u.size4_max u.size6_max at_ sock m) :
    ∃ packet, (pendingAtRow at_ tagged).head? = some packet := by
  obtain ⟨es, met, pay, view, lengths, _⟩ := accepted at_ sock inside front.row
  cases es with
  | nil =>
    have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using view.len)
    have impossible := front.front
    simp [Queue.front, empty] at impossible
  | cons e tail =>
    cases hNative : pendingAtRow at_ tagged with
    | nil => simp [hNative] at lengths
    | cons packet later => exact ⟨packet, rfl⟩

/-- Build the exact staged packet and preserve the accepted provenance on
the native table written by one unfit head removal. -/
theorem retained_stage_unfit_head
    {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {q : Udp.Host.RunWithResolution} {u next : UdpState}
    {n at_ : Usize} {sock : Socket U P} {m : Meta}
    {tagged : Tagged} {lenLim : U32}
    (accepted : RetainedTableAccepted mem c q n u tagged)
    (frontMatches : RetainedSizeFrontMatches mem c q u tagged)
    (inside : at_.val < n.val)
    (front : UnfitFrontAt mem u.rows u.size4_max u.size6_max at_ sock m)
    (drop : Udp.refuse mem u at_ = ok next) :
    ∃ st : StagedUnfit c q tagged,
      st.rowIdx = at_ ∧ st.refusal = .TooLarge lenLim ∧
      (pendingAtRow st.rowIdx tagged).head? = some st.packet ∧
      RetainedTableAccepted mem c q n next (st.pre ++ st.post) := by
  obtain ⟨packet, head⟩ := pending_head_of_unfit_front accepted inside front
  obtain ⟨pre, post, split, first, _⟩ := pendingAtRow_head_position head
  obtain ⟨notFailed, unfit⟩ := frontMatches front head
  exact ⟨⟨at_, packet, pre, post, split, first, notFailed, unfit, .TooLarge lenLim⟩, rfl, rfl, head,
    accepted.after_refuse rows split first rfl rfl drop⟩

/-- The reported size prefix removes exactly these tagged FIFO heads, in
report order. -/
inductive RetainedSizeReportOrder : Tagged → Tagged → Tagged → Prop where
  | done (tagged : Tagged) : RetainedSizeReportOrder tagged [] tagged
  | report {tagged pre post removed survivors : Tagged}
      (at_ : Usize) (packet : Udp.Host.PendingSend)
      (split : tagged = pre ++ (at_, packet) :: post)
      (first : pendingAtRow at_ pre = [])
      (rest : RetainedSizeReportOrder (pre ++ post) removed survivors) :
      RetainedSizeReportOrder tagged ((at_, packet) :: removed) survivors

/-- Each removed descriptor contributes its pull and refusal in native report
order. Size refusals keep the configuration, ports and bootstrap state. -/
def retainedSizeReportEvents (c₀ : Cfg) (q : RunWithConfig)
    (removed : Tagged) : List RetainedUdpEvent :=
  removed.flatMap fun (_, packet) =>
    let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap packet.request
    [.configured (.pull (.reportPull none)),
      .retainedRefuse f packet.request packet.taken.source packet.taken.ended .doesNotFit]

/-- A native size report has either staged another size error or reached the
boundary before the first failed IPv6 row can be staged. -/
structure RetainedSizeDrainEnd
    (mem : memory.Memory UM U P Rows Addr) (now : U64) (n : Usize)
    (finish : UdpState) (reports : List Ab) (processed : Nat) (survivors : UdpState) : Prop where
  noError : survivors.send_error = none
  residual : ∃ start rest,
    Udp.queue_failed_v6 mem survivors = ok start ∧
    SetSizesDrainTrace mem now n start finish rest ∧
    (start.send_error = none ∨ start.send_error_at ≠ UNFIT) ∧
    reports = List.replicate processed (.Sent (.Refused .DoesNotFit)) ++ rest

private theorem failed_queue_leaves_size_phase
    {mem : memory.Memory UM U P Rows Addr} {u next : UdpState}
    (quiet : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok next) :
    next.send_error = none ∨ next.send_error_at ≠ UNFIT := by
  obtain ⟨old, read, eq, phase⟩ := udp_queue_failed_v6_sources_commute mem quiet
    (show Udp.queue_failed_v6 mem
      { u with source4 := u.source4, source6 := u.source6, addresses := u.addresses } = ok next by
      cases u
      exact run)
  obtain rfl := Library.ok_inj (read.symm.trans run)
  rw [eq] at phase
  exact phase

/-- Replay the size-report prefix of the actual native drain. After the final
size report, retain the exact survivor table before the failed IPv6 queue call
and leave that call's reports in the native residual trace. -/
theorem retained_staged_size_drain_prefix
    {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {now : U64} {n : Usize}
    {u finish : UdpState} {reports : List Ab}
    {q : RunWithConfig} {tagged : Tagged} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (facts : facts₀.sendFacts = sendFactsOf c₀)
    (trace : SetSizesDrainTrace mem now n u finish reports)
    (Ready : UdpState → RunWithConfig → Tagged → Prop)
    (frontModel : ∀ {state model tags}
      (stage : StagedUnfit (cfgWithLive c₀ model.live) model.res tags), Ready state model tags →
      RetainedSizeFrontMatches mem (cfgWithLive c₀ model.live) stage.poppedRun
        { state with send_error := none } (stage.pre ++ stage.post))
    (advance : ∀ {state next model tags}
      (stage : StagedUnfit (cfgWithLive c₀ model.live) model.res tags),
      Ready state model tags →
      DropUnfitOutcome mem { state with send_error := none } next n →
      ∀ (following : StagedUnfit (cfgWithLive c₀ model.live) stage.poppedRun (stage.pre ++ stage.post)),
        (∃ sock m, UnfitFrontAt mem state.rows state.size4_max state.size6_max following.rowIdx sock m ∧
          (pendingAtRow following.rowIdx (stage.pre ++ stage.post)).head? = some following.packet) →
        Ready next { model with res := stage.poppedRun } (stage.pre ++ stage.post))
    (stage : StagedUnfit (cfgWithLive c₀ q.live) q.res tagged)
    (ready : Ready u q tagged)
    (err : u.send_error = some stage.refusal) (unfit : u.send_error_at = UNFIT)
    (accepted : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n u (stage.pre ++ stage.post))
    (pending : q.res.pending = tagged.map Prod.snd) (agrees : q.res.agrees)
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) :
    ∃ state model removed survivors events,
      RetainedSizeReportOrder tagged removed survivors ∧
      events = retainedSizeReportEvents c₀ q removed ∧
      RetainedSizeDrainEnd mem now n finish reports removed.length state ∧
      model.live = q.live ∧ model.res.pending = survivors.map Prod.snd ∧ model.res.agrees ∧
      RetainedTableAccepted mem (cfgWithLive c₀ model.live) model.res n state survivors ∧
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events) model ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events)
        (h ++ pullHistoryOfReports (List.replicate removed.length (.Sent (.Refused .DoesNotFit)))) := by
  induction trace generalizing q tagged l h with
  | done quiet => rw [quiet] at err; cases err
  | ipRefusal _ notUnfit _ _ _ _ => exact (notUnfit unfit).elim
  | @unfit u uMid mid out why reports haveError atUnfit pull drop dropped queue sameNext rest ih =>
    let q' : RunWithConfig := { q with res := stage.poppedRun }
    let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap stage.packet.request
    let refusal := RetainedUdpEvent.retainedRefuse f stage.packet.request stage.packet.taken.source
      stage.packet.taken.ended .doesNotFit
    let events : List RetainedUdpEvent := [.configured (.pull (.reportPull none)), refusal]
    let report : Ab := .Sent (.Refused .DoesNotFit)
    let h' := h ++ pullHistoryOfReports [report]
    obtain ⟨run', kept', pending', _⟩ :=
      retained_history_of_staged_size_report facts stage pending agrees run kept
    have agrees' : q'.res.agrees := rfl
    have accepted' : RetainedTableAccepted mem (cfgWithLive c₀ q'.live) q'.res n
        { u with send_error := none } (stage.pre ++ stage.post) := accepted
    cases dropped with
    | none _ eq =>
      subst uMid
      have phase := failed_queue_leaves_size_phase rfl queue
      exact ⟨{ u with send_error := none }, q', [(stage.rowIdx, stage.packet)],
        stage.pre ++ stage.post, events,
        .report _ _ stage.tagged_eq stage.noEarlier (.done _), rfl,
        ⟨rfl, mid, reports, queue, rest, phase, rfl⟩,
        rfl, pending', agrees', accepted', run', kept'⟩
    | dropped at_ sock m ref lim lim32 inside earlierFit front nativeRefuse limEq lenEq nextEq =>
      obtain ⟨following, selectedRow, selectedRefusal, selectedPacket, acceptedNext⟩ :=
        retained_stage_unfit_head rows (lenLim := lim32) accepted' (frontModel stage ready)
          inside front nativeRefuse
      have support := advance stage ready
        (.dropped at_ sock m ref lim lim32 inside earlierFit front nativeRefuse limEq lenEq nextEq)
        following ⟨sock, m, by rw [selectedRow]; exact front, selectedPacket⟩
      have hSame : mid = uMid := sameNext (by rw [nextEq]; simp)
      subst mid
      have errNext : uMid.send_error = some following.refusal := by rw [nextEq, selectedRefusal]
      have unfitNext : uMid.send_error_at = UNFIT := by rw [nextEq]
      have acceptedAfter : RetainedTableAccepted mem (cfgWithLive c₀ q'.live) q'.res n
          uMid (following.pre ++ following.post) := by
        rw [nextEq]
        exact acceptedNext
      obtain ⟨state, model, removed, survivors, tailEvents, order, tailEventsEq, suffix, live,
        pendingFinal, agreesFinal, acceptedFinal, runFinal, keptFinal⟩ :=
        ih following support errNext unfitNext acceptedAfter pending' agrees' run' kept'
      obtain ⟨quiet, start, restReports, fromQueue, residual, phase, reportOrder⟩ := suffix
      refine ⟨state, model, (stage.rowIdx, stage.packet) :: removed, survivors,
        events ++ tailEvents, .report _ _ stage.tagged_eq stage.noEarlier order, ?_,
        ⟨quiet, start, restReports, fromQueue, residual, phase, ?_⟩,
        live, pendingFinal, agreesFinal, acceptedFinal, ?_, ?_⟩
      · rw [tailEventsEq]
        rfl
      · rw [List.length_cons, List.replicate_succ, List.cons_append, reportOrder]
      · simpa only [List.append_assoc] using runFinal
      · simpa only [List.length_cons, List.replicate_succ, pullHistoryOfReports, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.append_assoc] using keptFinal

end SizeDrain

#print axioms retained_stage_unfit_head
#print axioms retained_staged_size_drain_prefix

end StackGlue.Poll

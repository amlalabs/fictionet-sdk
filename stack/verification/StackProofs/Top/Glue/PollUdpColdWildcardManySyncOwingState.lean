import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeReady

/-! # The source install and the first drain while a SEND error is owed

`ColdWildcardManyOwingState` may hold failed heads while the `send_error` slot
is taken. Writing the new sources reads no slot clause. The drain at the old
limits then takes the owed error and each failed head in turn, and leaves the
slot empty with no failed head queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncOwingState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- While a SEND error is owed, no tracked wildcard is prepared. -/
theorem ColdWildcardManyOwingState.phases_of_owed
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (owed : u.send_error ≠ none) :
    ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
  intro t ht
  have old := st.body.queuedPhase t ht
  unfold ColdWildcardTracked.QueuedPhase at old
  cases phase : t.phase with
  | unchecked => exact .inl rfl
  | syncedHeld => exact .inr rfl
  | prepared _ => rw [phase] at old; exact (owed old.2.2.1).elim
  | pendingUnsentRefusal _ => rw [phase] at old; exact old.elim

/-- `set_sources` from the owing state. The `send_error` slot may be taken, and
then nothing is said of the failed heads. -/
theorem ColdWildcardManyOwingState.set_sources_pending
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (targetOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    ColdWildcardManyPendingSync mem c₀ facts₀ n
      { u with source4 := v4, source6 := v6, addresses := addrs }
      l h q tagged tracked refusal v4 v6 targetAddrs := by
  exact ⟨st.run, st.kept,
    ⟨v4, v6, addrs, u.source4, u.source6, u.addresses, targetAddrs, rfl, rfl, rfl, reads, targetOk⟩,
    rfl, rfl, rfl, .normal st.notUnfit st.body⟩

/-- The new sources and then the drain at the old limits. `pre` are the entries
that left, in native order. The slot invariant holds again at the end, and at the
sources from before the call the state is the many-wildcard relation. -/
theorem ColdWildcardManyOwingState.sources_drain
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u drained : UdpState} {now : U64} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (phases : u.send_error = none → ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (targetOk : CfgOk { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs })
    (drain : UdpSendErrorDrain mem now
      { u with source4 := v4, source6 := v6, addresses := addrs } drained) :
    ∃ es q' tagged' tracked' pre,
      let reports := coldWildcardOwed u refusal ++ pre.map fun d => (d.report, d.occ)
      UdpSendErrorDrainReports mem now { u with source4 := v4, source6 := v6, addresses := addrs }
        drained (reports.map Prod.fst) ∧
      ColdWildcardDrops mem u.size4_max u.size6_max u.rows tracked pre drained.rows tracked' ∧
      drained = { u with
        source4 := v4, source6 := v6, addresses := addrs
        rows := drained.rows, send_error := none, send_error_at := drained.send_error_at } ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n drained (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports reports)) q' tagged' tracked' none
        v4 v6 targetAddrs ∧
      q'.res.ReportSlotSound ∧ q'.live = q.live ∧
      ((∀ r ∈ reports, r.2.isSome) → es = [] ∧ q' = q ∧ tagged' = tagged) ∧
      (∀ wcLog, ∃ old4 old6 oldAddrs, ColdWildcardManyRel mem c₀ facts₀ n
        { drained with source4 := old4, source6 := old6, addresses := oldAddrs } (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports reports)) tracked' none wcLog) := by
  have held : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := by
    by_cases free : u.send_error = none
    · exact phases free
    · exact st.phases_of_owed free
  obtain ⟨es, q', tagged', tracked', pre, reports, gone, frame, pending, sound, live, quiet⟩ :=
    (st.set_sources_pending reads targetOk).drain_send_errors_ordered hRows hSendFacts held
      st.slotSound drain
  exact ⟨es, q', tagged', tracked', pre, reports, gone, frame, pending, sound, live, quiet,
    fun wcLog => (pending.check_ready (by rw [frame]) sound wcLog).1⟩

end ColdWildcardManySyncOwingState

#print axioms ColdWildcardManyOwingState.phases_of_owed
#print axioms ColdWildcardManyOwingState.set_sources_pending
#print axioms ColdWildcardManyOwingState.sources_drain

end StackGlue.Poll

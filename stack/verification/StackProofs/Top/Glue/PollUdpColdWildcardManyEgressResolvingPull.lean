import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # `Udp.pull` with a SEND error owed while cold wildcards wait

The pull hands the owed report up. Then a wildcard or an ordinary packet whose
lookup failed while the slot was taken may take the slot. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Native `pull` with a SEND error owed. It hands that up, then one failed
first entry, a wildcard included, may take the slot. -/
theorem ColdWildcardManyResolvingState.pull_send_error {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {why : Nr} {tick : U64} {p : layer.Pulled Ab} (wcLog : List ColdWildcardEvent)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (owed : u.send_error = some why)
    (run : (udpLayerTakes mem).pull u tick = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧ u.send_error_at ≠ UNFIT ∧
    ∃ l₁ h₁ q₁ wcLog₁,
      ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p refusal l₁ h₁ q₁ wcLog₁ ∧
      ColdWildcardResolvingRefill mem c₀ facts₀ n u u' l₁ h₁ q₁ tagged tracked lookups := by
  have atRow : u.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [owed]; simp)
  have phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := fun t ht => by
    have old := st.body.queuedPhase t ht
    unfold ColdWildcardTracked.QueuedPhase at old
    cases hP : t.phase with
    | unchecked => exact .inl rfl
    | syncedHeld => exact .inr rfl
    | prepared _ => rw [hP] at old; rw [owed] at old; cases old.2.2.1
    | pendingUnsentRefusal _ => rw [hP] at old; exact old.elim
  obtain ⟨ready, cleared, stP⟩ := st.ready rows
  have b := stP.body
  -- The emptied slot, on the table and without its lookups.
  have emptied : UdpLookupsCleared mem lookups { u with send_error := none } { ready with send_error := none } :=
    ⟨by conv_lhs => rw [cleared.frame], cleared.count, cleared.row, cleared.waits⟩
  change (udpLayerTakes mem).pull u tick = _ at run
  have run := (pull_ip_refusal_effect mem u tick owed atRow).symm.trans run
  obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  refine ⟨rfl, atRow, ?_⟩
  cases refusal with
  | some w =>
    obtain ⟨occ, why'⟩ := w
    obtain ⟨err, slot, noErrors, inside, _⟩ := st.body.report
    obtain rfl := Option.some.inj (err.symm.trans owed)
    have taken := b.with_report_taken phases q.res.udp.host.sent
    rw [← noErrors] at taken
    exact ⟨_, _, _, _, .wildcard occ slot inside noErrors,
      (taken.of_ready rows emptied st.body.lookupHead).refill rows phases st.run st.kept failed⟩
  | none =>
    have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
      have := st.body.report; rw [ColdWildcardManyReport, owed] at this; exact this
    have sentPos : 0 < q.res.udp.host.sent := by
      have := st.body.sentBound; rw [errors, List.length_singleton] at this; omega
    let report : Ab := .IpResult (some u.send_error_at) (.Refused why)
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
        (.deliverError (ipSendRefusalOf why)) (coldWildcardDelivered q).res.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], errors, rfl⟩, step := ⟨sentPos, rfl, rfl⟩, sending := rfl,
          ephemeral_binds := rfl }
    have ran₁ : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)]) (coldWildcardDelivered q) :=
      Rfc.Runs.snoc st.run ⟨rfl, b.agrees, b.agrees, trivial, delivered, rfl⟩
    have reads : udpPullReading.up (.record report)
        (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
    have kept₁ : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)]) (h ++ pulled (.Up report)) :=
      kept_append_retained_events st.kept ⟨_, ran₁⟩ rfl rfl (.cons reads .nil) .nil
    have handles : ∀ i, handlePort (ups (projectUdpHistory (h ++ pulled (.Up report)))) i =
        handlePort (ups (projectUdpHistory h)) i := fun i => by
      have : ups (projectUdpHistory (h ++ pulled (.Up report))) =
          ups (projectUdpHistory h) ++ [.record report] := by
        simp only [projectUdpHistory_append, ups_append]; rfl
      rw [this, handlePort_append]
    have taken := (b.with_report_taken phases (q.res.udp.host.sent - 1)).with_ups handles
    exact ⟨_, _, _, _, .ordinary errors (coldWildcardOwedOrigin_of_run st.run (by rw [errors]; simp)),
      (taken.of_ready rows emptied st.body.lookupHead).refill rows phases ran₁ kept₁ failed⟩

end ResolvingPull

#print axioms ColdWildcardManyResolvingState.pull_send_error

end StackGlue.Poll

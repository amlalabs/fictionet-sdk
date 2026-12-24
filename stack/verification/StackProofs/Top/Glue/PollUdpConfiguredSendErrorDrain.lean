import StackProofs.Top.Glue.PollUdpConfiguredStable
import StackProofs.Top.Glue.PollEntryUdpSizeReplay

/-! # Pulling until no SEND error is owed, in the forms with sizes and with settings

`report_failed_v6` pulls UDP after a lookup failed until it owes no SEND error
(`UdpSendErrorDrain`). Each pull hands up the error owed, and nothing else. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section SendErrorDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsSe (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- While an error is owed a drain hands up at least one report, and each says what IP refused. -/
theorem UdpSendErrorDrainReports.each {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u final : UdpState} {reports : List Ab} (drained : UdpSendErrorDrainReports mem now u final reports) :
    (u.send_error ≠ none → reports ≠ []) ∧
      ∀ r ∈ reports, ∃ hd why, r = .IpResult (some hd) (.Refused why) := by
  induction drained with
  | done free => exact ⟨fun owed => (owed free).elim, by simp⟩
  | ipRefusal _ _ _ ih => exact ⟨fun _ => List.cons_ne_nil _ _, List.forall_mem_cons.mpr ⟨⟨_, _, rfl⟩, ih.2⟩⟩

/-- Pulling until no SEND error is owed keeps the relation with the settings. The reports are
the errors owed, in order, and no send joins the queue. -/
theorem udp_send_error_drain_preserves_configured_rel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsSe mem)) (st : UdpConfiguredStable mem c₀ facts₀ n u l h q tagged)
    (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      UdpConfiguredStable mem c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.live = q.live ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → reports ≠ []) ∧
      (∀ r ∈ reports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) ∧
      ∀ sent ∈ q'.res.udp.sending, sent ∈ q.res.udp.sending := by
  obtain ⟨es, q', tagged', reports, recorded, after, free, live, still, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).drain_send_errors_ordered hRows drain
  refine ⟨_, q', tagged', reports,
    st.went_plain after (went.imp_right fun told e inside => (told e inside).plain), free, live, ?_,
    recorded.each.1, recorded.each.2, RetainedUdpEvent.went_reports went⟩
  intro none_
  obtain ⟨kept, rfl, rest⟩ := still none_
  exact ⟨kept, rfl, rest⟩

/-- The same drain keeps the relation with the sizes. -/
theorem udp_send_error_drain_preserves_size_rel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u final : UdpState} {now : U64} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsSe mem)) (rel : UdpSizeStateRel mem c₀ facts₀ n u l h q tagged)
    (drain : UdpSendErrorDrain mem now u final) :
    ∃ es q' tagged' reports,
      UdpSizeStateRel mem c₀ facts₀ n final (l ++ es) (h ++ pullHistoryOfReports reports) q' tagged' ∧
      final.send_error = none ∧ q'.appliedSizes = q.appliedSizes ∧
      (u.send_error = none → final = u ∧ es = [] ∧ q' = q ∧ tagged' = tagged ∧ reports = []) ∧
      (u.send_error ≠ none → q'.res.ReportSlotSound) ∧ (u.send_error ≠ none → reports ≠ []) ∧
      ∀ r ∈ reports, ∃ hd why, r = .IpResult (some hd) (.Refused why) := by
  induction drain generalizing l h q tagged with
  | done free =>
    exact ⟨[], q, tagged, [], by simpa [pullHistoryOfReports] using rel, free, rfl,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun owed => (owed free).elim, fun owed => (owed free).elim, by simp⟩
  | @step _ mid _ _ _ owed pull _ ih =>
    obtain ⟨rfl, es, q₁, tagged₁, rel₁, sizes₁, _, sound₁⟩ :=
      rel.pull_ip_refusal_step (udpRowsOkOfLawful hRows) owed pull
    obtain ⟨es', q', tagged', reports, rel', free, sizes, idle, sound, _, each⟩ := ih rel₁
    refine ⟨es ++ es', q', tagged', _ :: reports,
      by simpa only [pullHistoryOfReports, List.flatMap_cons, List.append_assoc] using rel',
      free, sizes.trans sizes₁, fun none_ => absurd none_ (by simp [owed]), fun _ => ?_,
      fun _ => List.cons_ne_nil _ _, List.forall_mem_cons.mpr ⟨⟨_, _, rfl⟩, each⟩⟩
    cases left : mid.send_error with
    | none => rw [(idle left).2.2.1]; exact sound₁ left
    | some _ => exact sound (by rw [left]; simp)

end SendErrorDrain

#print axioms udp_send_error_drain_preserves_configured_rel
#print axioms udp_send_error_drain_preserves_size_rel

end StackGlue.Poll

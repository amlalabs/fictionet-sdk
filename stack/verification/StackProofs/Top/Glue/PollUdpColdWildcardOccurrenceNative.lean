import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceAccept
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressEmit
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsent
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwed

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open fictionet_interface_datagrams (SendRefusal)

open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

theorem coldWildcardOccurrence_source_owned
    {mem : memory.Memory UM U P Rows Addr} {cfg : Cfg} {before : UdpState}
    (model : SimConfig mem cfg before.source4 before.source6 before.size4_max before.size6_max
      before.addresses before.send_error before.send_error_at)
    (occ : ColdWildcardOccurrence)
    (fallback : coldWildcardFallbackOk occ.family before.source4 before.source6 = true) :
    Udp.own mem before (coldWildcardResolvedAddr occ.family before.source4 before.source6) = ok true := by
  rw [UdpEffect.own_eq mem before model.addresses, model.source4, model.source6]
  rw [model.source4, model.source6] at fallback
  cases family : occ.family with
  | v4 =>
      simp only [coldWildcardFallbackOk, family, Bool.and_eq_true] at fallback
      have nz : cfg.s4 ≠ 0#u32 := of_decide_eq_true fallback.1
      have nzNat : cfg.s4.val ≠ 0 := by scalar_tac
      simp [coldWildcardResolvedAddr, UdpEffect.holdsOf, nzNat, fallback.2]
  | v6 =>
      simp only [coldWildcardFallbackOk, family, Bool.and_eq_true] at fallback
      have nz : cfg.s6 ≠ 0#u128 := of_decide_eq_true fallback.1
      have nzNat : cfg.s6.val ≠ 0 := by scalar_tac
      simp [coldWildcardResolvedAddr, UdpEffect.holdsOf, AddressOctets.u128_from_to,
        nzNat, fallback.2]

theorem coldWildcardOccurrence_preparedSource_owned
    {mem : memory.Memory UM U P Rows Addr}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem} {wcLog : List ColdWildcardEvent}
    {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {source : addresses.Address}
    {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .prepared source⟩ :: newer) owed wcLog) :
    Udp.own mem before source = ok true := by
  obtain ⟨q, tagged, body⟩ := queued
  obtain ⟨_, _, _, fallback, sourceEq⟩ :=
    body.body.queuedPhase ⟨occ, 0, .prepared source⟩ (List.mem_append_right _ List.mem_cons_self)
  rw [sourceEq, ← body.body.config.source4, ← body.body.config.source6]
  exact coldWildcardOccurrence_source_owned body.body.config occ (by
    rw [body.body.config.source4, body.body.config.source6]
    exact fallback)

/-- Consume the identity attached to the selected queue head, using the
actual emitted octets and the reached held-source check. -/
theorem coldWildcardOccurrence_emit_prepared_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {id : Nat} {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {source : addresses.Address} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    {now : U64} {grant wire : Slice U8}
    (past : ColdWildcardOccurrenceRun history ledger)
    (identity : ledger[id]? = some ⟨occ, .queued 0 (.prepared source)⟩)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .prepared source⟩ :: newer) owed
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (size : grant.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (native : udpEmit mem before now grant = ok (after, wire)) :
    let action := ColdWildcardOccurrenceAction.move id
      (some (.emitReachedSource occ source wire.val)) true
    ColdWildcardEmitted mem before after occ wire ∧
      ColdWildcardOccurrenceRun (history ++ [action])
        (ledger.set id ⟨occ, .sent source wire.val⟩) ∧
      ColdWildcardManyRel mem cfg facts n after ordinary pulls
        ((older ++ newer).map (·.behindHead occ.slot)) none
        ((history ++ [action]).filterMap ColdWildcardOccurrenceAction.erase) := by
  have held : coldWildcardFallbackOk occ.family before.source4 before.source6 = true := by
    obtain ⟨q, tagged, body⟩ := queued
    obtain ⟨_, _, _, holds, _⟩ :=
      body.body.queuedPhase ⟨occ, 0, .prepared source⟩ (List.mem_append_right _ List.mem_cons_self)
    rw [body.body.config.source4, body.body.config.source6]
    exact holds
  obtain ⟨_, _, _, address, emitted, _, next⟩ :=
    coldWildcardMany_emit_selected_of_run storage queued size small native
  refine ⟨emitted, ?_, ?_⟩
  · rw [address] at identity ⊢
    exact .step past (.move identity (.emit (.prepared _) before.source4 before.source6 wire.val held emitted.payload))
  · simpa [List.filterMap_append, ColdWildcardOccurrenceAction.erase] using next

/-- An actual prepared send that IP refuses leaves exactly this identity owed. -/
theorem coldWildcardOccurrence_owe_prepared_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {id : Nat} {older newer : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {source : addresses.Address} {owed : Option (ColdWildcardOccurrence × SendRefusal)}
    {now : U64} {reason : SendRefusal}
    (past : ColdWildcardOccurrenceRun history ledger)
    (identity : ledger[id]? = some ⟨occ, .queued 0 (.prepared source)⟩)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls
      (older ++ ⟨occ, 0, .prepared source⟩ :: newer) owed
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : udpUnsent mem before now reason = ok after) :
    let action := ColdWildcardOccurrenceAction.move id (some (.unsentRefusal occ reason)) false
    ColdWildcardOccurrenceRun (history ++ [action])
      (ledger.set id ⟨occ, .owes reason⟩) ∧
      ColdWildcardManyRel mem cfg facts n after ordinary pulls
        ((older ++ newer).map (·.behindHead occ.slot)) (some (occ, reason))
        ((history ++ [action]).filterMap ColdWildcardOccurrenceAction.erase) := by
  obtain ⟨_, _, _, _, _, _, _, _, next⟩ :=
    coldWildcardMany_unsent_selected_of_run storage queued native
  refine ⟨.step past (.move identity (.owed _ _ _)), ?_⟩
  simpa [List.filterMap_append, ColdWildcardOccurrenceAction.erase] using next

/-- Only the actual native pull of the owed row/reason can resolve this
occurrence with a matched IP refusal report. -/
theorem coldWildcardOccurrence_report_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {before after : UdpState}
    {ordinary : List RetainedUdpEvent} {pulls : List UdpPullHistoryItem}
    {history : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    {id : Nat} {tracked : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {now : U64} {reason : SendRefusal} {answer : layer.Pulled Ab}
    (past : ColdWildcardOccurrenceRun history ledger)
    (identity : ledger[id]? = some ⟨occ, .owes reason⟩)
    (queued : ColdWildcardManyRel mem cfg facts n before ordinary pulls tracked (some (occ, reason))
      (history.filterMap ColdWildcardOccurrenceAction.erase))
    (native : (UdpTakes mem).pull before now = ok (answer, after)) :
    let report : Ab := .IpResult (some occ.slot) (.Refused reason)
    answer = .Up report ∧
      ColdWildcardOccurrenceRun
        (history ++ [.move id (some (.drainUnsentRefusal occ reason report)) true])
        (ledger.set id ⟨occ, .refused reason report⟩) := by
  have openReport : before.send_error = some reason ∧ before.send_error_at = occ.slot := by
    obtain ⟨q, tagged, body⟩ := queued
    exact ⟨body.body.report.1, body.body.report.2.1⟩
  obtain ⟨answer, _, _, _⟩ :=
    coldWildcardMany_pull_send_error_of_run storage queued openReport.1 native
  rw [openReport.2] at answer
  exact ⟨answer, .step past (.move identity (.report _))⟩

#print axioms coldWildcardOccurrence_preparedSource_owned
#print axioms coldWildcardOccurrence_emit_prepared_of_run
#print axioms coldWildcardOccurrence_owe_prepared_of_run
#print axioms coldWildcardOccurrence_report_of_run

end StackGlue.Poll

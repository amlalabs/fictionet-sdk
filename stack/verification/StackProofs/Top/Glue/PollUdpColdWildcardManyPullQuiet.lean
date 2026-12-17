import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads

/-! # `Udp.pull` with any number of queued cold wildcards and no SEND error owed

`coldWildcardMany_pull_no_send_error_of_run` reads the returned state off the
native call, as one of the outcomes of `ColdWildcardManyPullOutcome`. With
nothing tracked it is a step of the ordinary relation
(`coldWildcardMany_pull_untracked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullQuiet

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- With no SEND error owed, `Udp.pull` returns, with one of the outcomes. -/
theorem coldWildcardManyTable_pull_no_send_error
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked none wcLog)
    (noError : u.send_error = none) (now : U64) :
    ∃ p u', (UdpTakes mem).pull u now = ok (p, u') ∧
      ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged
        (tracked.map (·.settled)) wcLog now p := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
  have st1 := st.with_deferrals laws select.frame select.count select.rows
  have noError1 : s1.send_error = none := by rw [select.frame]; exact noError
  cases r with
  | none => exact ⟨_, s1, udp_pull_of_no_sender noError select, .noSender rfl select st1⟩
  | some i =>
    obtain ⟨inside, sock, row, queued⟩ := select.chosen i rfl
    obtain ⟨es, met, pay, queue⟩ := (st1.body.fifo i sock inside row).tx
    cases es with
    | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
    | cons m rest =>
      have first : Udp.first mem s1 i = ok (some m) :=
        (first_effect mem _ _ _).mpr (.socket row (front_view _ _ _ _ queue.view))
      obtain ⟨b, check, refused⟩ : ∃ b, udpHeadSendable mem s1 m = ok b ∧
          (b = false → ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') ∧
            ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged
              (tracked.map (·.settled)) wcLog now p) := by
        by_cases top : coldWildcardAt (tracked.map (·.settled)) i 0 = true
        · exact st1.pull_tracked_head hM laws noError1 select row queue first top
        · exact st1.pull_ordinary_head hM laws hSendFacts noError1 select inside row queued queue first
            (Bool.eq_false_iff.mpr top)
      have run := udp_pull_of_head noError select first check
      cases b with
      | true => exact ⟨_, s1, run, .readyHead i m rfl select first check st1⟩
      | false =>
        obtain ⟨p, u', native, outcome⟩ := refused rfl
        exact ⟨p, u', run.trans native, outcome⟩

/-- The result of an actual `Udp.pull` with no SEND error owed, at one state of
the many-wildcard table. -/
theorem coldWildcardManyTable_pull_no_send_error_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog)
    (noError : u.send_error = none)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    refusal = none ∧ ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged
      (tracked.map (·.settled)) wcLog now p := by
  obtain rfl : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have owed := st.body.report.1; rw [noError] at owed; cases owed
  obtain ⟨p1, u1, native, outcome⟩ :=
    coldWildcardManyTable_pull_no_send_error storage hSendFacts st noError now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.symm.trans run))
  exact ⟨rfl, outcome⟩

/-- The result of an actual `Udp.pull` with no SEND error owed, with any number
of wildcards queued. -/
theorem coldWildcardMany_pull_no_send_error_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h tracked refusal wcLog)
    (noError : u.send_error = none)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    refusal = none ∧ ∃ q tagged,
      ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked none wcLog ∧
      ColdWildcardManyPullOutcome mem c₀ facts₀ n u u' l h q tagged
        (tracked.map (·.settled)) wcLog now p := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨rfl, outcome⟩ := coldWildcardManyTable_pull_no_send_error_of_run storage hSendFacts st noError run
  exact ⟨rfl, q, tagged, st, outcome⟩

/-- Nothing tracked: the ordinary relation before and after. A refusal reported
is an event of the ordinary run. -/
theorem coldWildcardMany_pull_untracked
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {now : U64} {p : layer.Pulled Ab}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n u l h) (noError : u.send_error = none)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    (p = .Nothing ∧ RetainedUdpBundleRel mem c₀ facts₀ n u' l h) ∨
    ∃ q packet why,
      ((p = .Up (.Sent (.Refused .DoesNotFit)) ∧ why = .doesNotFit) ∨
        (p = .Up (.Sent (.Refused .SourceNotLocal)) ∧ why = .sourceNotLocal)) ∧
      RetainedUdpBundleRel mem c₀ facts₀ n u' (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why])
        (h ++ pulled p) := by
  obtain ⟨_, q, tagged, _, outcome⟩ := coldWildcardMany_pull_no_send_error_of_run storage hSendFacts
    ((coldWildcardMany_nil_iff (wcLog := [])).mpr rel) noError run
  cases outcome with
  | noSender answer _ state => exact .inl ⟨answer, coldWildcardMany_nil_iff.mp ⟨q, tagged, state⟩⟩
  | readyHead _ _ answer _ _ _ state => exact .inl ⟨answer, coldWildcardMany_nil_iff.mp ⟨q, tagged, state⟩⟩
  | waiting t _ _ _ queued => cases queued
  | ordinaryRefused _ _ earlier later packet why q' answer _ _ _ _ _ _ _ state =>
    exact .inr ⟨q, packet, why, answer, coldWildcardMany_nil_iff.mp ⟨q', _, state⟩⟩
  | wildcardRefused _ _ before _ _ _ split => cases before <;> cases split

end ColdWildcardManyPullQuiet

#print axioms coldWildcardManyTable_pull_no_send_error
#print axioms coldWildcardManyTable_pull_no_send_error_of_run
#print axioms coldWildcardMany_pull_no_send_error_of_run
#print axioms coldWildcardMany_pull_untracked

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOrdinary
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked

/-! # `Udp.pull` while a cold wildcard is queued and no SEND error is owed

`coldWildcardAdmission_pull_no_send_error_of_run` reads the returned state off
the native call: the wildcard is still queued, or native code refused it and the
ordinary relation holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullQuiet

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- An outcome from the state the sender selection left is one from the state before it. -/
theorem ColdWildcardPullQuietOutcome.after_select {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    (frame : UdpPullFrame u s1) (rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows s1.rows i)
    (o : ColdWildcardPullQuietOutcome mem c₀ facts₀ n s1 u' l h q tagged occ pos phase wcLog now p) :
    ColdWildcardPullQuietOutcome mem c₀ facts₀ n u u' l h q tagged occ pos phase wcLog now p := by
  have e4 : s1.source4 = u.source4 := by rw [frame]
  have e6 : s1.source6 = u.source6 := by rw [frame]
  have z4 : s1.size4_max = u.size4_max := by rw [frame]
  have z6 : s1.size6_max = u.size6_max := by rw [frame]
  cases o with
  | quiet answer f r state =>
    exact .quiet answer (frame.trans f) (fun i hi => (rows i hi).trans (r i hi)) state
  | waiting answer f head unchecked noSource chosen deferral r state =>
    rw [e4, e6] at noSource
    exact .waiting answer (frame.trans f) head unchecked noSource chosen deferral
      (fun i hi => (rows i hi).trans (r i hi)) state
  | ordinaryRefused i earlier later packet why q' answer f inside split first behind live host r state =>
    exact .ordinaryRefused i earlier later packet why q' answer (frame.trans f) inside split first behind
      live host (fun j hj hne => (rows j hj).trans (r j hj hne)) state
  | wildcardRefused answer f head unfit r state =>
    rw [z4, z6] at unfit
    exact .wildcardRefused answer (frame.trans f) head unfit
      (fun j hj hne => (rows j hj).trans (r j hj hne)) state

/-- With no SEND error owed, `Udp.pull` returns, with one of the four outcomes. -/
theorem coldWildcardAdmission_pull_no_send_error
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent}
    (st : ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (noError : u.send_error = none) (now : U64) :
    ∃ p u', (UdpTakes mem).pull u now = ok (p, u') ∧
      ColdWildcardPullQuietOutcome mem c₀ facts₀ n u u' l h q tagged occ pos phase wcLog now p := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  obtain ⟨s1, r, sel⟩ := udp_select_run laws st.body.count now
  have st1 := st.with_deferrals laws hPhase sel.frame sel.count sel.rows
  have noError1 : s1.send_error = none := by rw [sel.frame]; exact noError
  have quiet : ColdWildcardPullQuietOutcome mem c₀ facts₀ n u s1 l h q tagged occ pos phase wcLog now .Nothing :=
    .quiet rfl sel.frame sel.rows st1
  cases r with
  | none => exact ⟨_, s1, udp_pull_of_no_sender noError sel, quiet⟩
  | some i =>
    obtain ⟨inside, sock, row, queued⟩ := sel.chosen i rfl
    obtain ⟨m, b, first, check, refused⟩ : ∃ m b, Udp.first mem s1 i = ok (some m) ∧
        udpHeadSendable mem s1 m = ok b ∧
        (b = false → ∃ p u', Udp.unsendable mem s1 i now = ok (p, u') ∧
          ColdWildcardPullQuietOutcome mem c₀ facts₀ n s1 u' l h q tagged occ pos phase wcLog now p) := by
      by_cases tracked : i = occ.slot ∧ pos = 0
      · obtain ⟨rfl, rfl⟩ := tracked
        exact st1.pull_tracked_head hM laws hPhase noError1 row now
      · have ordinary : i ≠ occ.slot ∨ 0 < pos :=
          (Classical.not_and_iff_not_or_not.mp tracked).imp id Nat.pos_of_ne_zero
        exact st1.pull_ordinary_head hM laws hSendFacts hPhase noError1 inside row queued ordinary now
    have run := udp_pull_of_head noError sel first check
    cases b with
    | true => exact ⟨_, s1, run, quiet⟩
    | false =>
      obtain ⟨p, u', native, outcome⟩ := refused rfl
      exact ⟨p, u', run.trans native, outcome.after_select sel.frame sel.rows⟩

/-- The result of an actual `Udp.pull` with no SEND error owed, while one cold
wildcard is queued, unchecked or checked, at any row and place. -/
theorem coldWildcardAdmission_pull_no_send_error_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : Udp UM U P Rows Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    (st : ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ pos phase wcLog)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (noError : u.send_error = none)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    ColdWildcardPullQuietOutcome mem c₀ facts₀ n u u' l h q tagged occ pos phase wcLog now p := by
  obtain ⟨p1, u1, native, outcome⟩ :=
    coldWildcardAdmission_pull_no_send_error storage hSendFacts st hPhase noError now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.symm.trans run))
  exact outcome

end ColdWildcardPullQuiet

#print axioms ColdWildcardPullQuietOutcome.after_select
#print axioms coldWildcardAdmission_pull_no_send_error
#print axioms coldWildcardAdmission_pull_no_send_error_of_run

end StackGlue.Poll

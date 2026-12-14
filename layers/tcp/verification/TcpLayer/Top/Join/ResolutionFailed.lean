import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.RowsInvPlus.Steps

/-! A failure notice without a matching TCP waiter keeps the same row
observations and records the notice in the joined history. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem failed_without_waiter_plus
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv}
    (now token : U64)
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s log h)
    (noWaiter : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i =
      ok (some row) → row.incarnation.wait_v6 ≠ token) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next log (h ++ [.failed token.val]) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := related.witness
  obtain ⟨count, countRead, _⟩ := rows.1.count_ok
  obtain ⟨next, failed, frame, nextCount, owes, read⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now token countRead
  have owesIff : next.reports_owed = true ↔ s.reports_owed = true := owes.trans ⟨by
    rintro (prior | ⟨i, _, row, present, waited, _⟩)
    · exact prior
    · exact (noWaiter i row present waited).elim,
    Or.inl⟩
  have sameOwes : next.reports_owed = s.reports_owed := by
    cases nextOwes : next.reports_owed <;> cases priorOwes : s.reports_owed <;>
      simp [nextOwes, priorOwes] at owesIff ⊢
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem next s := by
    refine ⟨?_, nextCount.trans countRead.symm, fun i => ?_⟩
    · rw [frame, sameOwes]
    · obtain ⟨row, _, rowRead, _⟩ := laws.rows.1 s.rows i
      rw [read, rowRead, bind_ok]
      cases row with
      | none => rfl
      | some row => simp only [Option.map_some, ite_eq_right (noWaiter i row rowRead)]
  obtain ⟨rel, rows', notBefore', due'⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
      observed related.toRel reads rows notBefore due
  have prior := rel.kept
  exact ⟨next, failed,
    { related with
      kept := ⟨prior.allowed,
        by simpa [tookBelow_append, tookBelow, tcpReading] using prior.below,
        by simpa [tookAbove_append, tookAbove] using prior.above,
        by simpa using prior.up,
        by simpa using prior.down⟩
      clock_inv := rel.clock_inv
      host_queue := rel.host_queue
      witness := ⟨cs, reads, rows', notBefore', due'⟩ }⟩

#print axioms failed_without_waiter_plus

end TcpLayerTopJoin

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
  obtain ⟨next, failed, frame, nextCount, read⟩ :=
    TcpEffect.failed_v6_no_waiter mem laws.rows s now token countRead noWaiter
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem next s :=
    ⟨by rw [frame], nextCount.trans countRead.symm, read⟩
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

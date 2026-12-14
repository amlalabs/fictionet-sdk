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

private abbrev connRows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- A callback raises the report flag only if it was already set or a row
matching the delivered token has reports enabled. Every such row has its
native waiter cleared and its report replaced in the same callback. -/
theorem failed_with_waiters
    {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)}
    (now token : U64) (queue : HostQueueInv mem laws s log)
    {count : Usize} (countRead : (connRows (mem := mem)).count s.rows = ok count) :
    ∃ next, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      next = { s with rows := next.rows, reports_owed := next.reports_owed } ∧
      (next.reports_owed = true ↔ s.reports_owed = true ∨
        ∃ i row, SlotSome mem s i row ∧ row.incarnation.wait_v6 = token ∧
          row.settings.reports = .On) ∧
      ∀ i row, SlotSome mem s i row →
        SlotSome mem next i (if row.incarnation.wait_v6 = token
          then TcpEffect.failedResolutionRow row else row) := by
  obtain ⟨next, run, frame, nextCount, owed, reads⟩ :=
    TcpEffect.failed_v6_effect mem laws.rows s now token countRead
  refine ⟨next, run, frame, owed.trans ⟨?_, ?_⟩, ?_⟩
  · rintro (prior | ⟨i, inside, row, present, waiting, marked⟩)
    · exact Or.inl prior
    · have slot : SlotSome mem s i row := ⟨count, countRead, inside, present⟩
      cases flag : s.reports_owed with
      | true => exact Or.inl rfl
      | false =>
        cases setting : row.settings.reports with
        | Off =>
          have empty := queue.reports_owed_sound flag i row slot
          simp [TcpEffect.failedResolutionRow, setting, empty] at marked
        | On => exact Or.inr ⟨i, row, slot, waiting, setting⟩
  · rintro (prior | ⟨i, row, ⟨n, counted, inside, present⟩, waiting, setting⟩)
    · exact Or.inl prior
    · have size := Library.ok_inj (countRead.symm.trans counted)
      subst n
      exact Or.inr ⟨i, inside, row, present, waiting, by
        simp [TcpEffect.failedResolutionRow, setting]⟩
  · rintro i row ⟨n, counted, inside, present⟩
    have size := Library.ok_inj (countRead.symm.trans counted)
    subst n
    refine ⟨count, nextCount, inside, ?_⟩
    rw [reads, present, bind_ok, Option.map_some]

#print axioms failed_with_waiters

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

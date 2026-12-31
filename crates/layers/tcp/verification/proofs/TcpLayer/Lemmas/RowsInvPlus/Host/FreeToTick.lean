import TcpLayer.Lemmas.Dispatch.FreeKept
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Tick.Reset.Made
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # When a host is free to answer a segment

A tick makes a row owe a reset only when its keep-alive gives up, and that reset is for the pair of the row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersTickReset (GivesUp tick_reset)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}

/-- A tick at which a row owes a reset for the pair of `ends`: it owed that before, or the keep-alive of its connection of
that pair gives up. -/
theorem tick_owes (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row next : conn.Conn Bf Rn}
    {ends : conn.Ends} (slot : SlotSome mem s i row)
    (run : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now next)
    (owes : TcpEffect.resetEnds next.reset = some ends) : TcpEffect.resetEnds row.reset = some ends ∨
      row.ends = ends ∧ TcpEffect.KeepAliveEligible row.state ∧ GivesUp row now := by
  obtain ⟨_, _, rows, notBefore, due⟩ := H.witness
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot
  dsimp only [TcpLayerTickRowForTake.TickRun] at run
  rw [TcpLayerTopTimersTickHost.output_tick_bumped] at run
  by_cases reached : (row.incarnation.timers.wake.val ≤ now.val ∧ row.incarnation.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
  · rw [ite_eq_left reached] at run
    have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (reached.imp_right .inr)
    rcases tick_reset (TcpLayerTopTimersTickCloseRow.tick_premises inv four) run with ⟨up, ⟨eligible, named⟩, -⟩ | ⟨-, same⟩
    · exact .inr ⟨Option.some.inj (named.symm.trans owes), eligible, up⟩
    · exact .inl (same ▸ owes)
  · rw [ite_eq_right reached] at run
    subst run
    exact .inl owes

/-- `b` finds the host free where, if it opens a connection, no row owes a reset for its pair or gives up the keep-alive of a
connection of its pair. -/
theorem freeToTick (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (shut : OrphansShut mem s)
    (gone : ∀ {ends}, AsksFor b ends ∨ ConfirmsFor mem s now b ends → ∀ {i row}, SlotSome mem s i row →
      TcpEffect.resetEnds row.reset ≠ some ends ∧
        (row.ends = ends → TcpEffect.KeepAliveEligible row.state → ¬ GivesUp row now)) : FreeToTick mem s now b := by
  refine ⟨⟨shut, fun _ asks _ _ slot => (gone (.inl asks) slot).1⟩, fun _ opens _ _ _ slot how owes => ?_⟩
  have ⟨none_, once⟩ := gone opens slot
  rcases how with rfl | run
  · exact none_ owes
  · exact (tick_owes H slot run owes).elim none_ fun ⟨named, eligible, up⟩ => once named eligible up

end TcpLayerTopInv

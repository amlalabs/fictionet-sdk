import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.MaybeClearDeferred

/-! # Clearing deferred output reads a table only through its rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree RowsLawful)

set_option autoImplicit false

namespace TcpTop

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem clear_deferred_loop_rows (law : RowsLawful rowOps)
    {count index : Usize} {rows written : C}
    (run : TcpEffect.ClearDeferredLoopRun tcp count index rows written) :
    ∀ {other}, RowsAgree rowOps rows other →
      ∃ out, TcpEffect.ClearDeferredLoopRun tcp count index other out ∧
        RowsAgree rowOps written out := by
  induction run with
  | done past =>
    intro other same
    exact ⟨other, .done past, same⟩
  | step below read added _ ih =>
    intro other same
    cases read with
    | @read value put borrowed =>
      obtain ⟨slot, putLeft, putOther, readLeft, readOther, back⟩ := same.borrow law _
      cases Library.ok_inj (borrowed.symm.trans readLeft)
      have agree : RowsAgree rowOps (put (value.map TcpEffect.clearDeferredRow))
          (putOther (value.map TcpEffect.clearDeferredRow)) := by
        cases value with
        | none => exact back
        | some row => exact back (TcpEffect.clearDeferredRow row)
      obtain ⟨out, rest, sameOut⟩ := ih agree
      exact ⟨out, .step below (.read readOther) added rest, sameOut⟩

private theorem clear_deferred_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    (run : Tcp.clear_deferred tcp host = ok next) :
    ∃ written, Tcp.clear_deferred tcp { host with rows := other } =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  simp only [TcpEffect.Tcp.clear_deferred_eq, lift, Std.bind_ok] at run ⊢
  by_cases marked : ((host.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
  · rw [ite_eq_left marked] at run ⊢
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, scanned, run⟩ := Library.bind_ok_inv run
    obtain ⟨out, loop, sameOut⟩ := clear_deferred_loop_rows law
      ((TcpEffect.clear_deferred_loop_effect tcp count 0#usize _ _).1 scanned) same
    have scanOther := (TcpEffect.clear_deferred_loop_effect tcp count 0#usize _ _).2 loop
    cases Library.ok_inj run
    exact ⟨out, by simp only [← same.count, counted, scanOther, Std.bind_ok], sameOut⟩
  · rw [ite_eq_right marked] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

/-- The native unblocking call clears the same deferrals in row-agreeing tables. -/
theorem unblocked_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked tcp host = ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      tcp { host with rows := other } = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run ⊢
  by_cases blocked : (host.deferred_mask != 0#u8) = true
  · rw [ite_eq_left blocked] at run ⊢
    exact clear_deferred_rows law same run
  · rw [ite_eq_right blocked] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

/-- Clearing deferred output at a new tick preserves row agreement. -/
theorem maybe_clear_deferred_rows (law : RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    (run : Tcp.maybe_clear_deferred tcp host now = ok next) :
    ∃ written, Tcp.maybe_clear_deferred tcp { host with rows := other } now =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at run ⊢
  by_cases advanced : (host.deferred_at != now) = true
  · rw [ite_eq_left advanced] at run ⊢
    exact clear_deferred_rows law same run
  · rw [ite_eq_right advanced] at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩

end TcpTop

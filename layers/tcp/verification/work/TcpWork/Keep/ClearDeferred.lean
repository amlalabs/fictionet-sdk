import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import TcpWork.Keep.Rows

/-! # Clearing the deferral marks keeps the table

`Tcp.clear_deferred_loop` clears each row's deferral mark and marks it as
owing a segment (`TcpEffect.clear_deferred_loop_effect`); `Tcp.clear_deferred`
and `Tcp.maybe_clear_deferred` run it: each row keeps what a plan reads, the
count stays. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.clear_deferred_loop.keep {t : Rw} {count «at» : Std.Usize} {t' : Rw} {c : Nat}
    (h : (Tcp.clear_deferred_loop mem t count «at»).run = ok (t', c)) : TableKeeps mem t t' := by
  have h' := (Tcp.clear_deferred_loop.erase mem t count «at» t').mpr ⟨c, h⟩
  have run := (TcpEffect.clear_deferred_loop_effect mem count «at» t t').mp h'
  clear h h'
  induction run with
  | done => exact TableKeeps.refl _
  | step _ st _ _ ih =>
    refine TableKeeps.trans ?_ ih
    cases st with
    | @read slot back read =>
      cases slot with
      | none => exact TableKeeps.back_none hRows read
      | some row =>
        refine TableKeeps.back hRows read ?_
        unfold TcpEffect.clearDeferredRow
        split
        · exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl
        · exact Shrinks.refl row

include hRows in
theorem Tcp.clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.clear_deferred mem self).run = ok (out, c)) : TableKeeps mem self.rows out.rows := by
  unfold Tcp.clear_deferred at h
  run_walk h
  all_goals keep_pure h
  all_goals keep_saturate
  all_goals table_chain hRows

include hRows in
theorem Tcp.maybe_clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64} {c : Nat}
    (h : (Tcp.maybe_clear_deferred mem self now).run = ok (out, c)) :
    TableKeeps mem self.rows out.rows := by
  unfold Tcp.maybe_clear_deferred at h
  run_walk h
  all_goals keep_pure h
  all_goals keep_saturate
  all_goals table_chain hRows

end fictionet_layer_tcp.Counted

import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import TcpWork.Explore.Rows
import FictionetLayerTcpCounted.Tcp_maybe_clear_deferred

/-! # What `Tcp.clear_deferred_loop` keeps of the table

It clears each row's deferral mark and marks it as owing a segment
(`TcpEffect.clear_deferred_loop_effect`): each row keeps what a plan reads,
the count stays. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem keeps_clear_deferred_loop {t : Rw} {count «at» : Std.Usize} {t' : Rw}
    (h : _root_.fictionet_layer_tcp.Tcp.clear_deferred_loop mem t count «at» = ok t') :
    TableKeeps mem t t' := by
  have run := (TcpEffect.clear_deferred_loop_effect mem count «at» t t').mp h
  clear h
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
theorem Tcp.clear_deferred_loop.keeps {t : Rw} {count «at» : Std.Usize} {t' : Rw} {c : Nat}
    (h : (Tcp.clear_deferred_loop mem t count «at»).run = ok (t', c)) : TableKeeps mem t t' :=
  keeps_clear_deferred_loop hRows ((Tcp.clear_deferred_loop.erase mem t count «at» t').mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

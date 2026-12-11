import Library
import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpLayer.Effect.Tcp.ClearDeferredLoop
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.MaybeClearDeferred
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
theorem keeps_clear_deferred {self out : Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.clear_deferred mem self = ok out) :
    TableKeeps mem self.rows out.rows := by
  rw [TcpEffect.Tcp.clear_deferred_eq] at h
  simp only [Std.lift, bind_ok] at h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, ht, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h
    exact keeps_clear_deferred_loop hRows ht
  · obtain rfl := Library.ok_inj h
    exact TableKeeps.refl _

include hRows in
theorem keeps_maybe_clear_deferred {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.Tcp.maybe_clear_deferred mem self now = ok out) :
    TableKeeps mem self.rows out.rows := by
  rw [TcpEffect.Tcp.maybe_clear_deferred_eq] at h
  split at h
  · exact keeps_clear_deferred hRows h
  · obtain rfl := Library.ok_inj h
    exact TableKeeps.refl _

include hRows in
theorem Tcp.clear_deferred_loop.keep {t : Rw} {count «at» : Std.Usize} {t' : Rw} {c : Nat}
    (h : (Tcp.clear_deferred_loop mem t count «at»).run = ok (t', c)) : TableKeeps mem t t' :=
  keeps_clear_deferred_loop hRows ((Tcp.clear_deferred_loop.erase mem t count «at» t').mpr ⟨c, h⟩)

include hRows in
theorem Tcp.clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.clear_deferred mem self).run = ok (out, c)) : TableKeeps mem self.rows out.rows :=
  keeps_clear_deferred hRows ((Tcp.clear_deferred.erase mem self out).mpr ⟨c, h⟩)

include hRows in
theorem Tcp.maybe_clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64} {c : Nat}
    (h : (Tcp.maybe_clear_deferred mem self now).run = ok (out, c)) :
    TableKeeps mem self.rows out.rows :=
  keeps_maybe_clear_deferred hRows ((Tcp.maybe_clear_deferred.erase mem self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

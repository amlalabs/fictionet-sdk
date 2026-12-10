import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpWork.Keep.Rows

/-! # Clearing the deferral marks keeps the table

`Tcp.clear_deferred_loop` clears each row's deferral mark and marks it as
owing a segment; `Tcp.clear_deferred` and `Tcp.maybe_clear_deferred` run it:
each row keeps what a plan reads, the count stays. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type _} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
private theorem Tcp.clear_deferred_loop.keep_from (count : Std.Usize) (k : Nat) :
    ∀ (t : Rw) («at» : Std.Usize) (t' : Rw) (c : Nat), count.val - «at».val = k →
      (Tcp.clear_deferred_loop mem t count «at»).run = ok (t', c) → TableKeeps mem t t' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t «at» t' c hk h
  rw [Tcp.clear_deferred_loop] at h
  run_walk h
  all_goals (first
    | (obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
       exact TableKeeps.refl _)
    | skip)
  all_goals keep_arith
  all_goals refine TableKeeps.trans ?_ (ih _ ?_ _ _ _ _ rfl h)
  all_goals (try scalar_tac)
  all_goals keep_walk_all
  all_goals (try simp only [Prod.mk.injEq] at *)
  all_goals (try subst_vars)
  all_goals table_chain hRows
  all_goals (try simp only [Shrinks, openSpan] at *)
  all_goals omega

include hRows in
theorem Tcp.clear_deferred_loop.keep {t : Rw} {count «at» : Std.Usize} {t' : Rw} {c : Nat}
    (h : (Tcp.clear_deferred_loop mem t count «at»).run = ok (t', c)) : TableKeeps mem t t' :=
  Tcp.clear_deferred_loop.keep_from hRows count _ t «at» t' c rfl h

include hRows in
theorem Tcp.clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.clear_deferred mem self).run = ok (out, c)) : TableKeeps mem self.rows out.rows := by
  unfold Tcp.clear_deferred at h
  run_walk h
  all_goals obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  all_goals keep_saturate
  all_goals first | exact TableKeeps.refl _ | assumption

include hRows in
theorem Tcp.maybe_clear_deferred.keep {self out : Tcp M Bf Rn Rw Ow} {now : Std.U64} {c : Nat}
    (h : (Tcp.maybe_clear_deferred mem self now).run = ok (out, c)) :
    TableKeeps mem self.rows out.rows := by
  unfold Tcp.maybe_clear_deferred at h
  run_walk h
  all_goals (first | obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h | skip)
  all_goals keep_saturate
  all_goals first | exact TableKeeps.refl _ | assumption

end fictionet_layer_tcp.Counted

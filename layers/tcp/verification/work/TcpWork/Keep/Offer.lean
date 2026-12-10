import FictionetLayerTcpCounted.tick_if_not_deferred
import TcpWork.Keep.TickIfNotDeferred
import TcpWork.Keep.PlanRow
import TcpWork.Keep.OfferReset

/-! # An offer keeps what the table's plans read

`Tcp.offer_after_tick` and `Tcp.offer` tick the row at `at` (unless
deferred), plan it (`plan_row`, twice after a restart) or move its owed reset
(`Tcp.offer_reset`), and write it back: the row written shrinks from the row
read, and no other row changes. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.offer_after_tick.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {now eff : Std.U64} {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer_after_tick mem self «at» now eff).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows := by
  unfold Tcp.offer_after_tick at h
  run_walk h
  all_goals keep_pure h
  all_goals keep_saturate
  all_goals keep_states
  all_goals keep_clear_runs
  all_goals (try subst_vars)
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega

include hRows in
theorem Tcp.offer.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer mem self «at» now).run = ok (p, c)) : TableKeeps mem self.rows p.2.rows := by
  unfold Tcp.offer at h
  run_walk h
  all_goals keep_pure h
  all_goals keep_saturate
  all_goals keep_states
  all_goals keep_clear_runs
  all_goals (try subst_vars)
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega

end fictionet_layer_tcp.Counted

import FictionetLayerTcpCounted.tick_if_not_deferred
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.Offer
import TcpWork.Keep.TickIfNotDeferred
import TcpWork.Keep.PlanRow
import TcpWork.Keep.OfferReset

/-! # An offer keeps what the table's plans read

`Tcp.offer_after_tick` and `Tcp.offer` (`TcpEffect.Tcp.offer_after_tick_eq`,
`TcpEffect.Tcp.offer_eq`) tick the row at `at` (unless deferred), plan it
(`plan_row`, twice after a restart) or move its owed reset
(`Tcp.offer_reset`), and write it back: the row written shrinks from the row
read, and no other row changes. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem keeps_offer_after_tick {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {now eff : Std.U64} {p : Option Std.Usize × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.offer_after_tick mem self «at» now eff = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpEffect.Tcp.offer_after_tick_eq] at h
  shrink_walk h [shrinks_tick_if_not_deferred, shrinks_plan_row, keeps_offer_reset hRows]
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega

include hRows in
theorem keeps_offer {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.offer mem self «at» now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpEffect.Tcp.offer_eq] at h
  shrink_walk h [keeps_offer_after_tick hRows, shrinks_plan_row, keeps_offer_reset hRows]
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega

include hRows in
theorem Tcp.offer_after_tick.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize}
    {now eff : Std.U64} {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer_after_tick mem self «at» now eff).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_offer_after_tick hRows ((Tcp.offer_after_tick.erase mem self «at» now eff p).mpr ⟨c, h⟩)

include hRows in
theorem Tcp.offer.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer mem self «at» now).run = ok (p, c)) : TableKeeps mem self.rows p.2.rows :=
  keeps_offer hRows ((Tcp.offer.erase mem self «at» now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

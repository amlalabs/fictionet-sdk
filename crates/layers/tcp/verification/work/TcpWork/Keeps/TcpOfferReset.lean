import FictionetLayerTcpCounted.Tcp_offer_reset
import TcpLayer.Effect.Tcp.OfferReset
import TcpWork.Explore.ShrinkWalk
import TcpWork.Explore.Rows
import TcpWork.Keeps.TcpStepClock
import TcpWork.Keeps.TcpOweWithTs

/-! # What `Tcp.offer_reset` keeps of the table

It (`TcpEffect.Tcp.offer_reset_eq`) moves a row's owed reset onto the owed
ring and writes the row back, owing nothing more of it: the table keeps what
a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem keeps_offer_reset {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.offer_reset mem self «at» now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpEffect.Tcp.offer_reset_eq] at h
  shrink_walk h [keeps_step_clock, keeps_owe_with_ts]
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega

include hRows in
theorem Tcp.offer_reset.keeps {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer_reset mem self «at» now).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_offer_reset hRows ((Tcp.offer_reset.erase mem self «at» now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted

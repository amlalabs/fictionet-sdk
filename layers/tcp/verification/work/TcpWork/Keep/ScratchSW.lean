import TcpWork.Keep.PlanRow
import TcpWork.Keep.OfferReset

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

set_option warningAsError false in
include hRows in
theorem scratch_offer_reset {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.offer_reset mem self «at» now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpEffect.Tcp.offer_reset_eq] at h
  shrink_walk_dbg h [keeps_step_clock, keeps_owe_with_ts]
  all_goals sorry

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

set_option warningAsError false in
theorem scratch_plan_row {row : conn.Conn B E} {key : Array Std.U8 32#usize}
    {built : output.Built} {now : Std.U64} {p : Std.U8 × conn.Conn B E × output.Built}
    (h : _root_.fictionet_layer_tcp.plan_row i1 i2 i3 i4 row key built now = ok p) :
    Shrinks row p.2.1 := by
  rw [TcpEffect.plan_row_eq] at h
  shrink_walk_dbg h [shrinks_seat_syn_iss, shrinks_restart_after_idle,
    shrinks_retransmission_allowed, shrinks_hold]
  all_goals sorry

end fictionet_layer_tcp.Counted

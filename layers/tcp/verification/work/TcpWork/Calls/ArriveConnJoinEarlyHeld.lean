import TcpWork.Explore.Tactic
import TcpWork.Calls.AssembleRunsReached
import TcpWork.Keeps.ConnConnRefreshColdMask

/-! # Work of `arrive.Conn.join_early_held`

The held runs the receive edge now reaches are joined (`Runs.reached`, two
steps a run of the table of early runs), the receive ring extended, and a
FIN held at the new edge taken. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

noncomputable def arrive.Conn.join_early_held.K (NE _NS _NF _L : Nat) : Nat :=
  1 + (4 + NE * 2) + ring.Ring.extend.cost + conn.Conn.refresh_cold_mask.cost +
    arrive.Conn.arrive_fin.cost

theorem arrive.Conn.join_early_held.work {B E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (NE NS NF L : Nat) (hE : self.early.len.val ≤ NE) :
    Bounded (arrive.Conn.join_early_held i1 i2 i3 i4 self) (arrive.Conn.join_early_held.K NE NS NF L) := by
  apply Counted.Bounded.of_run
  intro out c h
  have hparams : Params NE NS NF L := trivial
  have hbase : Base self := trivial
  unfold arrive.Conn.join_early_held.K
  unfold arrive.Conn.join_early_held at h
  explore_work h

end fictionet_layer_tcp.Counted

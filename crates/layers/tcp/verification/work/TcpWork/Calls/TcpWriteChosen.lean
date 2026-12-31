import TcpWork.Calls.TcpWriteReset
import TcpWork.Calls.OutputConnWrite
import TcpWork.Calls.OutputConnSent
import TcpWork.Calls.RowsRead
import TcpWork.Hosts.StepClockRows
import FictionetLayerTcp.Groups.Tcp_write_chosen
import FictionetLayerTcpCounted.Tcp_write_chosen

/-! # Work of `Tcp.write_chosen`

The segment `prepare` chose written into `out`: an owed reset
(`write_reset`), or the chosen row's segment written (`output.Conn.write`)
and its row updated (`output.Conn.sent`). The row's flight table (`F`
groups), scoreboard (`R` runs) and early runs (`E`), and the owed ring's
`O` places, bound what those walk. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.write_chosen.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (self : Tcp M Buffer Runs Rows Owed) {F R E O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hE : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.early.len.val ≤ E)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (out : Slice Std.U8) :
    Bounded (Tcp.write_chosen mem self now out)
      (20000 + Tcp.step_clock.cost + 6 * O + ring.Ring.run_at.cost +
        44 * F + 5 * R + 8 * E + 100 * out.length) := by
  unfold Counted.Bounded
  intro r c h
  unfold Tcp.write_chosen at h
  obtain ⟨_, c0, c1, h0, h1, e1⟩ := Counted.run_bind_inv_explicit h
  clear h
  dsimp only at h1
  have k0 := Counted.Bounded.tick.run_le h0
  obtain ⟨x, c2, c3, h2, h3, e3⟩ := Counted.run_bind_inv_explicit h1
  clear h1
  have k2 := (Tcp.step_clock.bounded mem self now).run_le h2
  obtain ⟨now1, self1⟩ := x
  have rows := Tcp.step_clock_rows mem self now now1 self1 c2 h2
  have flight : ∀ i conn back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      self1.rows i = ok (some conn, back) → conn.flight.len.val ≤ F := fun i conn _ hm =>
    hF i conn (rows ▸ rows_row_of_row_mut law hm)
  have sacked : ∀ i conn back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      self1.rows i = ok (some conn, back) → conn.sacked.len.val ≤ R := fun i conn _ hm =>
    hR i conn (rows ▸ rows_row_of_row_mut law hm)
  have early : ∀ i conn back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      self1.rows i = ok (some conn, back) → conn.early.len.val ≤ E := fun i conn _ hm =>
    hE i conn (rows ▸ rows_row_of_row_mut law hm)
  have places : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self1.owed = ok (places, back) →
      places.length ≤ O := Tcp.step_clock_owed mem self now now1 self1 c2 h2 ▸ hO
  clear hF hR hO hE
  dsimp only at h3
  have k3 : c3 ≤ 19900 + 6 * O + ring.Ring.run_at.cost + 44 * F + 5 * R + 8 * E +
      100 * out.length := Counted.Bounded.run_le (by bound_done_split) h3
  omega

end fictionet_layer_tcp.Counted

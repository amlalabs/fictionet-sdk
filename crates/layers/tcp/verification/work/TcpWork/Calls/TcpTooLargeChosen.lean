import TcpWork.Calls.TcpUnsentChosen
import TcpWork.Calls.IcmpConnPathMtu
import TcpWork.RunTree
import FictionetLayerTcpCounted.Tcp_too_large_chosen

/-! # Work of `Tcp.too_large_chosen`

The segment `prepare` chose, refused as too large for the path: the chosen
row's segment size lowered to the path's (`icmp.Conn.limit_segment`, which keeps
its tables) and the clock stepped if that shrank it, or else the segment
handled as unsent (`Tcp.unsent_chosen`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The rows after a row is written back through `row_mut` with a row whose
flight table and scoreboard are no larger keep the bounds of the rows before. -/
theorem rows_written_le {M Buffer Runs Rows Owed : Type}
    {mem : memory.Memory M Buffer Runs Rows Owed}
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {table : Rows} {at_ : Std.Usize} {row : conn.Conn Buffer Runs}
    {back : Option (conn.Conn Buffer Runs) → Rows}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table at_ =
      ok (some row, back))
    (written : conn.Conn Buffer Runs) (size : conn.Conn Buffer Runs → Nat) {K : Nat}
    (bound : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i =
      ok (some conn) → size conn ≤ K)
    (kept : size written ≤ size row) :
    ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some written)) i =
      ok (some conn) → size conn ≤ K := by
  intro i conn hrow
  rw [((law.2.1 table at_ row back read written).2 i)] at hrow
  by_cases hi : i = at_
  · simp only [hi, ↓reduceIte, ok.injEq, Option.some.injEq] at hrow
    subst hrow
    exact Nat.le_trans kept (bound at_ row (rows_row_of_row_mut law read))
  · simp only [hi, ↓reduceIte] at hrow
    exact bound i conn hrow

theorem Tcp.too_large_chosen.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (self : Tcp M Buffer Runs Rows Owed) {F R O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (limit : icmp.Limit) :
    Bounded (Tcp.too_large_chosen mem self now limit)
      (9002 + Tcp.step_clock.cost + 6 * O + output.Conn.refused_after_sent.cost +
        icmp.Conn.limit_segment.cost + 42 * F + 5 * R) := by
  unfold Counted.Bounded
  intro r c h
  unfold Tcp.too_large_chosen at h
  obtain ⟨_, c0, c1, h0, h1, e1⟩ := Counted.run_bind_inv_explicit h
  clear h
  dsimp only at h1
  have k0 := Counted.Bounded.tick.run_le h0
  have unsent := Tcp.unsent_chosen.work mem law
  split at h1
  · have := (unsent self hF hR hO now).run_le h1
    omega
  · have := (unsent self hF hR hO now).run_le h1
    omega
  · rename_i row _
    obtain ⟨x, c2, c3, h2, h3, e3⟩ := Counted.run_bind_inv_explicit h1
    clear h1
    have k2 := (Counted.Bounded.storage _).run_le h2
    have read := Counted.run_storage_ok h2
    obtain ⟨o, back⟩ := x
    cases o with
    | none =>
      have kept := law.2.2.2 self.rows row back read
      have := (unsent { self with rows := back none } (by simpa only [kept] using hF)
        (by simpa only [kept] using hR) hO now).run_le h3
      omega
    | some conn =>
      obtain ⟨conn1, c4, c5, h4, h5, e5⟩ := Counted.run_bind_inv_explicit h3
      clear h3
      have k4 := (icmp.Conn.limit_segment.bounded _ _ _ _ conn limit 0#u16 0#u16).run_le h4
      obtain ⟨flight, sacked⟩ := icmp.Conn.limit_segment_tables _ _ _ _ conn limit 0#u16 0#u16 h4
      rcases Counted.run_ite_inv h5 with ⟨-, h6⟩ | ⟨-, h6⟩
      · obtain ⟨x, c6, c7, h7, h8, e8⟩ := Counted.run_bind_inv_explicit h6
        clear h6
        have k7 := (Tcp.step_clock.bounded mem _ now).run_le h7
        obtain ⟨_, _⟩ := x
        dsimp only at h8
        have := (Counted.run_pure_value_ok h8).2
        omega
      · have hF' := rows_written_le law read conn1 (fun x => x.flight.len.val) hF flight.le
        have hR' := rows_written_le law read conn1 (fun x => x.sacked.len.val) hR sacked.le
        have := (unsent { self with rows := back (some conn1) } hF' hR' hO now).run_le h6
        omega

end fictionet_layer_tcp.Counted

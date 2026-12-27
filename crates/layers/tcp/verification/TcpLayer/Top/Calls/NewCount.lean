import Library
import StorageLaws
import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Tcp.New

/-! # Row count and population of a host from `Tcp::new`

When `Tcp::new` gives a host, the row arena answered its count, holds at least
`config.connections` places (`new_rows_count`), and every place below that count
holds a row (`tcp_new_arenas_populated`), with no `Counts` premise. Under lawful
row storage, the host's own row table keeps that same count (`new_rows_count_kept`)
and holds a row at every place below it (`tcp_new_rows_populated`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- When `Tcp::new` gives a host, the row arena answered its count and holds at least
`config.connections` places. -/
theorem new_rows_count {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨-, -, ⟨n, counted, enough⟩, -⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  exact ⟨n, counted, enough⟩

private theorem reset_rows_loop_count {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (law : Machines.Storage.RowsLawful rowsI) {count start : Usize} {rows out : R}
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count start rows out) :
    rowsI.count out = rowsI.count rows := by
  induction fold with
  | done => rfl
  | step _ st _ _ ih =>
    cases st with
    | empty read => exact ih.trans (congrArg rowsI.count (law.2.2.2 _ _ _ read))
    | present read _ => exact ih.trans (law.2.1 _ _ _ _ read _).1

/-- Under lawful row storage, the host `Tcp::new` gives keeps the row arena's count, which is at
least `config.connections`. -/
theorem new_rows_count_kept {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨-, -, ⟨n, counted, enough⟩, -, -, ⟨_, reset, rfl⟩⟩ :=
    (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  cases TcpEffect.reset_rows_effect.mp reset with
  | reset _ fold =>
    exact ⟨n, counted, (reset_rows_loop_count rows fold).trans counted, enough⟩

/-- Every place below the row count in the given arenas holds a row when `Tcp::new` succeeds. -/
theorem tcp_new_arenas_populated {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {n : Usize}
    (made : Tcp.new mem config arenas key = ok (some host))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n) :
    ∀ i : Usize, i.val < n.val →
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some row) := by
  obtain ⟨-, -, -, -, buffers, -⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  match TcpEffect.buffers_fit_effect.mp buffers with
  | .checked (count_read := read) (scan := scan) =>
    rw [counted] at read
    obtain rfl := Library.ok_inj read
    cases scan with
    | hit _ _ _ stop => cases stop
    | none all =>
      intro i below
      match all i (Nat.zero_le _) below with
      | .fitting (read := present) .. => exact ⟨_, present⟩

private theorem reset_rows_loop_before {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (law : Machines.Storage.RowsLawful rowsI) {count start : Usize} {rows out : R}
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count start rows out) :
    ∀ i : Usize, i.val < start.val → rowsI.row out i = rowsI.row rows i := by
  induction fold with
  | done => intro _ _; rfl
  | @step index next rows middle result below st inc _ ih =>
    have nextVal : next.val = index.val + 1 := by simpa using Library.add_val inc
    intro i before
    have ne : i ≠ index := fun e => by subst i; omega
    rw [ih i (by omega)]
    cases st with
    | empty read => rw [law.2.2.2 _ _ _ read]
    | present read _ => rw [(law.2.1 _ _ _ _ read _).2 i, ite_eq_right ne]

private theorem reset_rows_loop_populated {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (law : Machines.Storage.RowsLawful rowsI) {count start : Usize} {rows out : R}
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count start rows out) :
    ∀ i : Usize, start.val ≤ i.val → i.val < count.val →
      (∃ r, rowsI.row rows i = ok (some r)) →
      ∃ r', rowsI.row out i = ok (some r') := by
  induction fold with
  | done past =>
    intro i ge lt _
    exact absurd lt (by omega)
  | @step index next rows middle result below st inc rest ih =>
    have nextVal : next.val = index.val + 1 := by simpa using Library.add_val inc
    intro i ge lt ⟨r, present⟩
    cases st with
    | empty read =>
      by_cases eq : i = index
      · subst i
        obtain ⟨_, _, rowRead, mutRead⟩ := law.1 rows index
        rw [read] at mutRead
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj mutRead
        rw [rowRead] at present
        cases Library.ok_inj present
      · have ne : i.val ≠ index.val := fun h => eq (UScalar.eq_of_val_eq h)
        rw [law.2.2.2 _ _ _ read] at ih
        exact ih i (by omega) lt ⟨r, present⟩
    | @present _ _ cleared read _ =>
      obtain ⟨_, readWrite⟩ := law.2.1 _ _ _ _ read cleared
      by_cases eq : i = index
      · subst i
        refine ⟨cleared, ?_⟩
        rw [reset_rows_loop_before law rest index (by omega), readWrite index, ite_eq_left rfl]
      · have ne : i.val ≠ index.val := fun h => eq (UScalar.eq_of_val_eq h)
        exact ih i (by omega) lt ⟨r, by rw [readWrite i, ite_eq_right eq]; exact present⟩

/-- Under lawful row storage, every place below the row count of a host returned by `Tcp::new`
holds a row. -/
theorem tcp_new_rows_populated {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {host : Tcp M Bf Rn Rw Ow} {n : Usize}
    (made : Tcp.new mem config arenas key = ok (some host))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok n) :
    ∀ i : Usize, i.val < n.val →
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) := by
  obtain ⟨m, countedArena, countedHost, -⟩ := new_rows_count_kept rows made
  obtain rfl := Library.ok_inj (countedHost.symm.trans counted)
  have arenaPop := tcp_new_arenas_populated made countedArena
  obtain ⟨-, -, -, -, -, ⟨table, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  cases TcpEffect.reset_rows_effect.mp reset with
  | reset countRead fold =>
    rw [countedArena] at countRead
    obtain rfl := Library.ok_inj countRead
    intro i below
    exact reset_rows_loop_populated rows fold i (Nat.zero_le _) below (arenaPop i below)

#print axioms tcp_new_arenas_populated
#print axioms tcp_new_rows_populated

end TcpTop

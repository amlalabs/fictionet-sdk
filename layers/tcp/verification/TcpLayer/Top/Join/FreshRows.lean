import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Top.Join.ListenEmpty
import TcpLayer.Top.Join.NamesStart

/-! # The rows of a new host have generation 0 and are CLOSED, and every place has one -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- `Tcp::new` leaves every row with generation 0, and the cookie key and the device's MTU change no row. -/
theorem fresh_rows_unnumbered {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {fresh host : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey mem fresh host cookieKey) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem host i row) : row.generation = 0#u64 := by
  obtain ⟨_, _, _, read⟩ := slot
  exact (RowsUntagged.on_cookie_key (TcpLayerTop.RowsUntagged.of_new rows start) installed i row read).2.1

private theorem installed_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {cookieKey : Option TcpCookieKey} {fresh host : Tcp M Bf Rn Rw Ow}
    (installed : TcpLayerTopStart.InstallsCookieKey mem fresh host cookieKey) : host.rows = fresh.rows := by
  cases cookieKey with
  | none => exact congrArg Tcp.rows (show host = fresh from installed)
  | some key =>
    change Tcp.set_cookie_key mem fresh { seed := key } = ok host at installed
    rw [TcpEffect.set_cookie_key_eq] at installed
    obtain rfl := Library.ok_inj installed
    rfl

/-- `Tcp::new` leaves every row CLOSED, so none is in LISTEN with something to send. -/
theorem fresh_rows_listen {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {fresh host : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey mem fresh host cookieKey) : ListensEmpty mem host := by
  intro i row slot listening
  obtain ⟨_, _, _, present⟩ := slot
  rw [installed_rows installed] at present
  obtain ⟨original, _, reset⟩ := TcpLayerTop.new_rows rows start present
  exact nomatch (TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ original row reset).1.symm.trans listening

/-- The reset of the rows takes none out of its place. -/
private theorem reset_rows_seats {B E R : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (rows : Machines.Storage.RowsLawful rowsI) {count start : Usize} {table last : R}
    (fold : TcpEffect.ResetRowsLoopRun bR bM eR eM rowsI count start table last) {i : Usize} {row : conn.Conn B E}
    (read : rowsI.row table i = ok (some row)) : ∃ row, rowsI.row last i = ok (some row) := by
  obtain ⟨_, write, _, empty⟩ := rows
  induction fold generalizing row with
  | done => exact ⟨row, read⟩
  | @step index _ _ _ _ _ step _ _ ih =>
    cases step with
    | empty select => exact ih ((congrArg (rowsI.row · i) (empty _ _ _ select)).trans read)
    | present select _ =>
      have others := fun row => (write _ _ _ _ select row).2 i
      by_cases same : i = index
      · exact ih ((others _).trans (ite_eq_left same))
      · exact ih ((others _).trans ((ite_eq_right same).trans read))

/-- `Tcp::new` refuses a table with an empty place, and takes no row out. -/
theorem fresh_rows_seated {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {fresh host : Tcp M Bf Rn Rw Ow}
    (start : Tcp.new mem config arenas key = ok (some fresh))
    (installed : TcpLayerTopStart.InstallsCookieKey mem fresh host cookieKey) {places i : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok places)
    (below : i.val < places.val) : ∃ row, SlotSome mem host i row := by
  have same := installed_rows installed
  rw [same] at counted
  simp only [SlotSome, same]
  obtain ⟨-, -, -, -, fits, ⟨table, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp start
  match TcpEffect.buffers_fit_effect.mp fits, TcpEffect.reset_rows_effect.mp reset with
  | .checked (count_read := read) (scan := scan) .., .reset (fold := fold) .. =>
    obtain rfl := Library.ok_inj ((TcpLayerTopStart.reset_rows_spec rows read reset).1.symm.trans counted)
    cases scan with
    | hit _ _ _ stop => cases stop
    | none all =>
      cases all i (Nat.zero_le _) below with
      | fitting held _ => exact (reset_rows_seats rows fold held).imp fun _ there => ⟨_, counted, below, there⟩

end TcpLayerTopJoin

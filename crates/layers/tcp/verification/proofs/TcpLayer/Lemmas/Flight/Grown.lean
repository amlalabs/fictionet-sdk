import TcpLayer.Effect.Flight.Room
import TcpLayer.Effect.Tcp.GrowSent
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Flight.MoveTo
import TcpLayer.Top.Limits

/-! # `Tcp::grow_sent` changes only where a row's sent packets are

The host and every row stay as they are, but for the memory that holds the sent packets of one row.
The memory may refuse at any request: then nothing changes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Storage
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `after` is the host `before` with the table of sent packets of some rows changed as `R` says. -/
structure Grown (mem : memory.Memory M Bf Rn Rw Ow) (R : flight.Flight Rn → flight.Flight Rn → Prop)
    (before after : Tcp M Bf Rn Rw Ow) : Prop where
  rest : after = { before with rows := after.rows }
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows
  row : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i ∨
    ∃ row flight, R row.flight flight ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some row) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
        ok (some { row with flight })

/-- A run of `Flight::move_to`. -/
def MovedTo (mem : memory.Memory M Bf Rn Rw Ow) (before after : flight.Flight Rn) : Prop :=
  ∃ larger, flight.Flight.move_to mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst before larger = ok after

private theorem Grown.of_agree {R : flight.Flight Rn → flight.Flight Rn → Prop}
    {s : Tcp M Bf Rn Rw Ow} {rows : Rw}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    Grown mem R s { s with rows } :=
  ⟨rfl, same.count, fun i => .inl (same.row i)⟩

/-- Every row's table is as one that was made: `len` at most `capacity`, which its memory has. -/
abbrev TablesWf (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    FlightCapWf (runsLaw laws) row.flight

/-- What `Tcp::move_sent` leaves, from a run. -/
theorem move_sent_grown (laws : TcpStorageLaws mem) {s after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (run : Tcp.move_sent mem s at_ = ok after) : Grown mem (MovedTo mem) s after := by
  rw [Tcp.move_sent_eq] at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => obtain rfl := Library.ok_inj run; exact .of_agree (.refl _ _)
  | some row =>
    obtain ⟨bytes, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨most, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨size, _, run⟩ := Library.bind_ok_inv run
    cases size with
    | none => obtain rfl := Library.ok_inj run; exact .of_agree (.refl _ _)
    | some runs =>
      obtain ⟨answer, rows, ask, same⟩ := laws.more s.rows runs
      simp only [ask, bind_ok, uncurry_apply_pair] at run
      cases answer with
      | none => obtain rfl := Library.ok_inj run; exact .of_agree same
      | some larger =>
        obtain ⟨⟨slot, put⟩, edit, run⟩ := Library.bind_ok_inv run
        cases slot with
        | none =>
          obtain rfl := Library.ok_inj run
          simp only [laws.keep_vacant_row rows at_ put edit]
          exact .of_agree same
        | some old =>
          obtain ⟨flight, move, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          obtain ⟨value, back, read, edit'⟩ := laws.read_row_mut rows at_
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (edit'.symm.trans edit))
          obtain ⟨count, others⟩ := laws.write_row_mut rows at_ old back edit { old with flight }
          refine ⟨rfl, count.trans same.count, fun i => ?_⟩
          by_cases here : i = at_
          · refine .inr ⟨old, flight, ⟨larger, move⟩, ?_, ?_⟩
            · rw [here, ← same.row at_, read]
            · simpa [here] using others at_
          · exact .inl (by simpa [here, same.row i] using others i)

/-- What `Tcp::grow_sent` leaves, from a run. -/
theorem grow_sent_grown (laws : TcpStorageLaws mem) {s after : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok after) : Grown mem (MovedTo mem) s after := by
  rcases Tcp.grow_sent_cases mem run with rfl | ⟨_, _, run⟩
  · exact .of_agree (.refl _ _)
  · exact move_sent_grown laws run

/-- On well-formed tables a move keeps the packets. -/
theorem Grown.moved (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    (grown : Grown mem (MovedTo mem) before after) (tables : TablesWf laws before) :
    Grown mem (Moved (runsLaw laws)) before after := by
  refine ⟨grown.rest, grown.count, fun i => (grown.row i).imp_right ?_⟩
  rintro ⟨row, flight, ⟨larger, move⟩, old, new⟩
  obtain ⟨_, move', moved⟩ := flight_move_to_total (tables i row old) larger
  obtain rfl := Library.ok_inj (move'.symm.trans move)
  exact ⟨row, _, moved, old, new⟩

/-- `Tcp::move_sent` answers, whatever the memory does. -/
private theorem move_sent_total (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} (table : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some row) → FlightCapWf (runsLaw laws) row.flight) : ∃ after, Tcp.move_sent mem s at_ = ok after := by
  rw [Tcp.move_sent_eq]
  obtain ⟨found, _, read, _⟩ := laws.read_row_mut s.rows at_
  rw [read, bind_ok]
  cases found with
  | none => exact ⟨_, rfl⟩
  | some row =>
    obtain ⟨octets, _, view, _⟩ := laws.buf row.send_buffer.storage
    obtain ⟨most, size, _⟩ := TcpTop.flight_runs_for_val octets.len
    obtain ⟨runs, more, _⟩ := flight_more_runs_total mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row.flight most
    simp only [ring.Ring.capacity, view, size, more, bind_ok]
    cases runs with
    | none => exact ⟨_, rfl⟩
    | some runs =>
      obtain ⟨answer, rows, ask, same⟩ := laws.more s.rows runs
      simp only [ask, bind_ok, uncurry_apply_pair]
      cases answer with
      | none => exact ⟨_, rfl⟩
      | some larger =>
        obtain ⟨slot, put, readNow, edit⟩ := laws.read_row_mut rows at_
        obtain rfl := Library.ok_inj ((readNow.symm.trans (same.row at_)).trans read)
        obtain ⟨flight, move, _⟩ := flight_move_to_total (table row read) larger
        simp only [edit, bind_ok, uncurry_apply_pair, move]
        exact ⟨_, rfl⟩

/-- `Tcp::grow_sent` answers, whatever the memory does, where the chosen row's table is as one that was made. -/
theorem grow_sent_total (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {chosen : Prepared} (table : ∀ i row, chosen = .Row i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
        FlightCapWf (runsLaw laws) row.flight) :
    ∃ after, Tcp.grow_sent mem s chosen = ok after := by
  rw [Tcp.grow_sent_eq]
  split
  · cases chosen with
    | Nothing | Reset => exact ⟨_, rfl⟩
    | Row at_ =>
      obtain ⟨found, _, read, _⟩ := laws.read_row_mut s.rows at_
      simp only [read, bind_ok]
      cases found with
      | none => exact ⟨_, rfl⟩
      | some row =>
        simp only [flight_is_short_eq (table at_ row rfl read).len_le_cap, bind_ok]
        split
        · exact move_sent_total laws fun row => table at_ row rfl
        · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end TcpLayerFlight

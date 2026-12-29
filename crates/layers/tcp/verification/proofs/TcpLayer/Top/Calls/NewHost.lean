import TcpLayer.Lemmas.Reads.NewTotal
import TcpLayer.Effect.Conn.TimersNone

/-! # The host `Tcp::new` gives

`new_host`: when the arenas fit the configuration, `Tcp::new` gives a host. Its table has as many
places as the one it was given, every connection in it is closed with nothing owed and no timer
set, and the host has no reset, report, offer or lesson waiting, and no text without its time. `new_refuses`: when they do not
fit, it answers `None`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- The host `s` that `Tcp::new` gives for the rows `before`. -/
structure NewHost (mem : memory.Memory M Bf Rn Rw Ow) (before : Rw) (s : Tcp M Bf Rn Rw Ow) :
    Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before
  rows : ∀ i row,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR ∧
        row.reset = .None
  owed_len : s.owed_len = 0#usize
  deferred_mask : s.deferred_mask = 0#u8
  prepared : s.prepared = .Nothing
  reports_owed : s.reports_owed = false
  too_big : s.too_big = none
  text_untimed : s.text_untimed = false

theorem new_host {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (counts : Counts mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    (fits : Fits mem config arenas) (key : Std.Array U8 32#usize) :
    ∃ s, Tcp.new mem config arenas key = ok (some s) ∧ NewHost mem arenas.rows s := by
  obtain ⟨o, made, some_iff⟩ := new_answers laws counts config arenas key
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (some_iff.mpr fits)
  refine ⟨s, made, ?_⟩
  obtain ⟨-, -, ⟨n, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ :=
    (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  obtain ⟨after, cleared⟩ := TcpLayerTopStart.reset_rows_spec laws.rows counted reset
  refine
    { count := after.trans counted.symm
      rows := fun i row present => ?_
      owed_len := rfl, deferred_mask := rfl, prepared := rfl, reports_owed := rfl, too_big := rfl
      text_untimed := rfl }
  by_cases inside : i.val < n.val
  swap
  · cases Library.ok_inj (present.symm.trans (laws.rows.2.2.1 table n i after (by omega)))
  obtain ⟨_, _, clear⟩ := cleared i inside row present
  obtain ⟨state, owes, _, _, _, timers, reset, _⟩ :=
    TcpLayerTopStart.reset_closed_in_place_spec _ _ _ _ _ _ clear
  have timers : row.incarnation.timers = conn.Timers.NONE := timers
  exact ⟨state, owes, by rw [timers, conn.Timers.NONE_eq], reset⟩

/-- `Tcp::new` answers `None` when the arenas do not fit the configuration. -/
theorem new_refuses {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (counts : Counts mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    (unfit : ¬ Fits mem config arenas) (key : Std.Array U8 32#usize) :
    Tcp.new mem config arenas key = ok none := by
  obtain ⟨o, made, some_iff⟩ := new_answers laws counts config arenas key
  cases o with
  | none => exact made
  | some _ => exact absurd (some_iff.mp rfl) unfit

end TcpTop

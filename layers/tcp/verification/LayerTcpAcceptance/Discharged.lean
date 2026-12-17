import CoreProofs.Lemmas.StorageSliceVec
import TcpLayer.Acceptance.SliceFixtures
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.MaxHalf
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Memory.RowFits
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Assemble.RunsCapacity
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Lemmas.Scoreboard
import LayerTcpAcceptance.Calls

/-! # Examples: the release theorem

The hosts the checks in `LayerTcpAcceptanceDischarged` give
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`.

* `borrowMem`, `borrowConfig`, `borrowArenas`: the TCP layer on borrowed
  `&mut [T]` storage, as `net`'s `BorrowTcp` instantiates it
  (`net/src/iface/arenas.rs`), with the limits of `net`'s crate example (one
  connection, 4096-octet buffers, 4 runs, 4 early runs, 4 resets) and one row
  on its own buffers and run tables. `borrow_starts`: `Tcp::new` accepts them.
* `topConfig`, `topArenas`: the layer on the examples' storage with no
  connection, whose constructor answers `topHost` (`top_new`), the host the
  whole-layer checks in `LayerTcpAcceptanceTop` start from. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## The layer on borrowed storage -/

/-- The TCP layer's memory on borrowed `&mut [T]` storage: `net`'s
`BorrowTcp<'a>`. -/
def borrowMem :
    memory.Memory Unit (Slice U8) (Slice assemble.Run)
      (Slice (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_BufferSliceU8Inst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_RunsSliceRunInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_RunsSliceRunInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)
  fictionet_corelayerPlacesSelf_RowsConnInst :=
    fictionet_core.layer.Places.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _))
  coreconvertAsRefSelf_OwedSliceOwedInst :=
    core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice _)
  coreconvertAsMutSelf_OwedSliceOwedInst :=
    core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice _)

theorem borrow_buf_lawful :
    Machines.Storage.SliceLawful borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
      borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst :=
  Machines.Storage.sliceLawful_mutSlice _

theorem borrow_runs_lawful :
    Machines.Storage.SliceLawful borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst :=
  Machines.Storage.sliceLawful_mutSlice _

theorem borrow_rows_lawful :
    Machines.Storage.RowsLawful borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst :=
  Machines.Storage.rowsLawful_mutSlice _

theorem borrow_owed_lawful :
    Machines.Storage.SliceLawful borrowMem.coreconvertAsRefSelf_OwedSliceOwedInst
      borrowMem.coreconvertAsMutSelf_OwedSliceOwedInst :=
  Machines.Storage.sliceLawful_mutSlice _

/-- The limits of `net`'s crate example: one connection, 4096-octet buffers,
4 runs, 4 early runs, 4 resets. -/
def borrowConfig : memory.Config :=
  { connections := 1#usize
    receive_bytes := 4096#usize
    send_bytes := 4096#usize
    runs := 4#usize
    early_runs := 4#usize
    resets := 4#usize }

/-- A buffer of 4096 octets. -/
def buffer4096 : Slice U8 :=
  Slice.from (List.replicate 4096 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem buffer4096_len : Slice.len buffer4096 = 4096#usize := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val, Slice.length, buffer4096, Slice.from_val, List.length_replicate]
  rfl

/-- The arena's one row: on its own 4096-octet receive and send buffers and
4-place run tables. Its other fields are any; `Tcp::new` resets the row to
CLOSED (`memory::reset_rows`). -/
def borrowRow : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { row with
    recv_buffer := { storage := buffer4096, start := 0#usize, len := 0#usize }
    send_buffer := { storage := buffer4096, start := 0#usize, len := 0#usize }
    early := noRuns
    sacked := noRuns }

/-- Four places for owed resets. -/
def owed4 : Slice Owed :=
  Slice.from (List.replicate 4 NO_RESET) (by rw [List.length_replicate]; scalar_tac)

def borrowArenas :
    memory.Arenas Unit (Slice U8) (Slice assemble.Run)
      (Slice (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { rows := Slice.from [borrowRow] (by simp; scalar_tac), owed := owed4 }

def borrowKey : Std.Array U8 32#usize := Std.Array.repeat 32#usize 0#u8

theorem one_add : (0#usize : Usize) + 1#usize = ok 1#usize := by
  obtain ⟨r, hr, hrv⟩ := TcpLayerScoreboard.ok_of_spec
    (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have : r = 1#usize := UScalar.eq_of_val_eq (by simpa using hrv)
  exact hr.trans (congrArg ok this)

theorem noRuns_capacity :
    assemble.Runs.capacity borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst noRuns = ok 4#usize := by
  have len : Slice.len noRuns.rows = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    rw [Slice.length, noRuns, runRows, Slice.from_val, List.length_replicate]
    rfl
  rw [TcpEffect.runs_capacity_eq,
    show borrowMem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref noRuns.rows = ok noRuns.rows from rfl,
    bind_ok, len]

theorem borrowRow_fits :
    memory.row_fits borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
      borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst borrowRow
      (TcpEffect.layoutOf borrowConfig) = ok true := by
  have view : borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref buffer4096 = ok buffer4096 := rfl
  have cap : ∀ r : ring.Ring (Slice U8), r.storage = buffer4096 →
      ring.Ring.capacity borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
        borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst r = ok 4096#usize := by
    intro r hr
    rw [TcpEffect.capacity_eq (s := buffer4096) (by rw [hr]; exact view), buffer4096_len]
  refine (TcpEffect.row_fits_effect _ _ _ _ _ _ _).mpr
    (.runs (rx := 4096#usize) (tx := 4096#usize) (scale := TcpEffect.shiftForValue 4096#usize)
      (early := 4#usize) (sacked := 4#usize)
      (capacities := { recv_read := cap _ rfl, send_read := cap _ rfl })
      (bounds := ?_)
      (shifts := { actual_read := TcpEffect.shift_for_eq _, requested_read := TcpEffect.shift_for_eq _ })
      (early_read := noRuns_capacity) (sacked_read := noRuns_capacity) (result := by decide))
  have hmax : 4096 ≤ TcpEffect.maxHalf.val := by rw [TcpEffect.maxHalf_val]; scalar_tac
  exact { recv_min := le_refl _, recv_max := hmax, send_min := le_refl _, send_max := hmax }

theorem borrowRow_resets :
    ∃ cleared, conn.Conn.reset_closed_in_place borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
      borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst borrowRow = ok cleared := by
  have iw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 :=
    (TcpEffect.Congestion.initial_window_effect _ _).mpr
      (.small (by rw [conn.DEFAULT_MSS_V4_val]; decide) (by rw [conn.DEFAULT_MSS_V4_val]; rfl))
  have rtt : ∃ t, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok t := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := rtt
  rw [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq,
    TcpEffect.Congestion.new_of_iw iw, bind_ok, ht, bind_ok, bind_ok]
  simp only [TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq, bind_ok]
  exact ⟨_, rfl⟩

/-- `Tcp::new` accepts the borrowed storage, its limits and its arenas. -/
theorem borrow_starts :
    ∃ s, Tcp.new borrowMem borrowConfig borrowArenas borrowKey = ok (some s) := by
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, bind_ok, TcpEffect.layout_eq, bind_ok]
  have hmax : 4096 ≤ TcpEffect.maxHalf.val := by rw [TcpEffect.maxHalf_val]; scalar_tac
  have big : ((borrowConfig.receive_bytes > TcpEffect.maxHalf) ||
      (borrowConfig.send_bytes > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : TcpEffect.maxHalf.val < 4096 := h; omega,
      fun h => by have : TcpEffect.maxHalf.val < 4096 := h; omega⟩
  simp only [big, Bool.false_eq_true, ↓reduceIte]
  have rowsOne : Slice.len borrowArenas.rows = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    change [borrowRow].length = (1#usize).val
    rfl
  have count : borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      borrowArenas.rows = ok 1#usize := by
    have read : borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        borrowArenas.rows =
          ((core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice
            (conn.Conn (Slice U8) (Slice assemble.Run)))).as_ref borrowArenas.rows >>=
            fun s => ok (Slice.len s)) := rfl
    rw [read, show (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice
      (conn.Conn (Slice U8) (Slice assemble.Run)))).as_ref borrowArenas.rows =
        ok borrowArenas.rows from rfl, bind_tc_ok, rowsOne]
  rw [count, bind_ok]
  have enough : ¬ ((1#usize : Usize) < (TcpEffect.layoutOf borrowConfig).rows) := by decide
  simp only [enough, ↓reduceIte]
  have owedLen : Slice.len owed4 = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    rw [Slice.length, owed4, Slice.from_val, List.length_replicate]
    rfl
  rw [show borrowMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref borrowArenas.owed =
    ok owed4 from rfl, bind_ok, owedLen]
  have owedOk : (((4#usize < (TcpEffect.layoutOf borrowConfig).owed) || (4#usize = 0#usize)) ||
      (4#usize > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by decide, by decide⟩, fun h => by have : TcpEffect.maxHalf.val < 4 := h; omega⟩
  simp only [owedOk, Bool.false_eq_true, ↓reduceIte]
  have row0 : borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      borrowArenas.rows 0#usize = ok (some borrowRow) := by
    have read : borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        borrowArenas.rows 0#usize =
          ((core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice
            (conn.Conn (Slice U8) (Slice assemble.Run)))).as_ref borrowArenas.rows >>=
            fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s 0#usize) := rfl
    rw [read, show (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice
      (conn.Conn (Slice U8) (Slice assemble.Run)))).as_ref borrowArenas.rows =
        ok borrowArenas.rows from rfl, bind_tc_ok]
    show ok borrowArenas.rows[0#usize]? = ok (some borrowRow)
    rfl
  have fits : memory.buffers_fit borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
      borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst
      borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst borrowArenas.rows
      (TcpEffect.layoutOf borrowConfig) = ok true := by
    refine TcpEffect.buffers_fit_effect.mpr (.checked (count_read := count) (scan := .none (all := ?_)))
    intro i _ below
    have atZero : i = 0#usize := UScalar.eq_of_val_eq (by
      have bound : (1#usize).val = 1 := by decide
      omega)
    subst i
    exact .fitting (read := row0) (fits := borrowRow_fits)
  rw [fits]
  obtain ⟨o, back, -, rowMut⟩ := borrow_rows_lawful.1 borrowArenas.rows 0#usize
  have same : o = some borrowRow := by
    obtain ⟨o', back', read', rowMut'⟩ := borrow_rows_lawful.1 borrowArenas.rows 0#usize
    rw [rowMut] at rowMut'
    have e1 : o = o' := (Prod.mk.inj (Library.ok_inj rowMut')).1
    rw [e1]
    exact Option.some.inj (congrArg some (Library.ok_inj (read'.symm.trans row0)))
  subst same
  obtain ⟨cleared, reset⟩ := borrowRow_resets
  have resets : memory.reset_rows borrowMem.coreconvertAsRefSelf_BufferSliceU8Inst
      borrowMem.coreconvertAsMutSelf_BufferSliceU8Inst borrowMem.coreconvertAsRefSelf_RunsSliceRunInst
      borrowMem.coreconvertAsMutSelf_RunsSliceRunInst
      borrowMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst borrowArenas.rows =
        ok (back (some cleared)) :=
    TcpEffect.reset_rows_effect.mpr (.reset (count_read := count)
      (fold := .step (below := by decide) (st := .present (read := rowMut) (reset := reset))
        (inc := one_add) (rest := .done (past := by decide))))
  simp only [↓reduceIte, bind_ok, resets]
  exact ⟨_, rfl⟩

/-- The host `Tcp::new` answers on the borrowed storage. -/
noncomputable def borrowHost :
    Tcp Unit (Slice U8) (Slice assemble.Run)
      (Slice (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  Classical.choose borrow_starts

theorem borrow_new : Tcp.new borrowMem borrowConfig borrowArenas borrowKey = ok (some borrowHost) :=
  Classical.choose_spec borrow_starts

/-! ## The examples' host as the constructor's answer -/

/-- No connection, one owed-reset place. -/
def topConfig : memory.Config :=
  { connections := 0#usize
    receive_bytes := 0#usize
    send_bytes := 0#usize
    runs := 0#usize
    early_runs := 0#usize
    resets := 1#usize }

def topArenas : memory.Arenas Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { rows := (), owed := sl1 owedRst }

theorem runs_lawful : Machines.Storage.SliceLawful asRefRuns asMutRuns :=
  fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩

theorem owed_lawful : Machines.Storage.SliceLawful asRefOwed asMutOwed :=
  fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩

/-- `Tcp::new` on no connection answers `topHost`. -/
theorem top_new :
    Tcp.new topMem topConfig topArenas (Std.Array.repeat 32#usize 0#u8) = ok (some topHost) := by
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, bind_ok, TcpEffect.layout_eq, bind_ok]
  have big : ((topConfig.receive_bytes > TcpEffect.maxHalf) ||
      (topConfig.send_bytes > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : TcpEffect.maxHalf.val < 0 := h; omega,
      fun h => by have : TcpEffect.maxHalf.val < 0 := h; omega⟩
  simp only [big, Bool.false_eq_true, ↓reduceIte]
  rw [show topMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count topArenas.rows =
    ok 0#usize from rfl, bind_ok]
  have enough : ¬ ((0#usize : Usize) < (TcpEffect.layoutOf topConfig).rows) := by decide
  simp only [enough, ↓reduceIte]
  have owedLen : Slice.len (sl1 owedRst) = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.length, sl1_val]
    rfl
  rw [show topMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref topArenas.owed =
    ok (sl1 owedRst) from rfl, bind_ok, owedLen]
  have owedOk : (((1#usize < (TcpEffect.layoutOf topConfig).owed) || (1#usize = 0#usize)) ||
      (1#usize > TcpEffect.maxHalf)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by decide, by decide⟩, fun h => by
      have : TcpEffect.maxHalf.val < 1 := h
      rw [TcpEffect.maxHalf_val] at this; scalar_tac⟩
  simp only [owedOk, Bool.false_eq_true, ↓reduceIte]
  have fits : memory.buffers_fit topMem.coreconvertAsRefSelf_BufferSliceU8Inst
      topMem.coreconvertAsMutSelf_BufferSliceU8Inst topMem.coreconvertAsRefSelf_RunsSliceRunInst
      topMem.coreconvertAsMutSelf_RunsSliceRunInst
      topMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst topArenas.rows
      (TcpEffect.layoutOf topConfig) = ok true :=
    TcpEffect.buffers_fit_effect.mpr (.checked (count_read := rfl)
      (scan := .none (all := fun i _ below => absurd below (by
        have : (0#usize : Usize).val = 0 := rfl
        omega))))
  have resets : memory.reset_rows topMem.coreconvertAsRefSelf_BufferSliceU8Inst
      topMem.coreconvertAsMutSelf_BufferSliceU8Inst topMem.coreconvertAsRefSelf_RunsSliceRunInst
      topMem.coreconvertAsMutSelf_RunsSliceRunInst
      topMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst topArenas.rows = ok () :=
    TcpEffect.reset_rows_effect.mpr (.reset (count_read := rfl) (fold := .done (past := by decide)))
  rw [fits]
  simp only [↓reduceIte, bind_ok, resets]
  rfl

end TcpLayerAcceptance

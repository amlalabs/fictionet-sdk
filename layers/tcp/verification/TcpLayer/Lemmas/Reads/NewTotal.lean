import TcpLayer.Top.Calls.Fits
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.RowFits
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Assemble.RunsCapacity
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Settle.SettleKeeps

/-! # `Tcp::new` always answers

`new_answers`: on lawful storage whose row table says how many places it has (`Counts`), `Tcp::new`
returns, with a host exactly when the arenas fit the configuration (`Fits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (tcpShiftFor)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

variable {mem : memory.Memory M Bf Rn Rw Ow}

/-- `memory::row_fits` answers whether the row fits (`RowFits`). -/
theorem row_fits_answers (laws : TcpLayerTopInv.TcpStorageLaws mem) (config : memory.Config)
    (row : conn.Conn Bf Rn) :
    ∃ b, memory.row_fits mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpEffect.layoutOf config) = ok b ∧
      (b = true ↔ RowFits mem config row) := by
  obtain ⟨rx, _, rxRead, _⟩ := laws.buf row.recv_buffer.storage
  obtain ⟨tx, _, txRead, _⟩ := laws.buf row.send_buffer.storage
  obtain ⟨early, _, earlyRead, _⟩ := laws.runs row.early.rows
  obtain ⟨sacked, _, sackedRead, _⟩ := laws.runs row.sacked.rows
  have capacities : TcpEffect.RowFitsCapacities mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst row (Slice.len rx) (Slice.len tx) :=
    { recv_read := TcpEffect.capacity_eq rxRead, send_read := TcpEffect.capacity_eq txRead }
  have half := TcpEffect.maxHalf_val
  have scale (n : Usize) : (TcpEffect.shiftForValue n).val = tcpShiftFor n.val :=
    TcpLayerTopStart.output_shift_for_spec n _ (TcpEffect.shift_for_eq n)
  have rxLen : (Slice.len rx).val = rx.length := Slice.len_val rx
  have txLen : (Slice.len tx).val = tx.length := Slice.len_val tx
  by_cases bounds : TcpEffect.RowFitsBounds (TcpEffect.layoutOf config) (Slice.len rx)
      (Slice.len tx)
  swap
  · refine ⟨false, (TcpEffect.row_fits_effect ..).mpr (.buffers capacities bounds), nofun,
      fun fits => (bounds ?_).elim⟩
    obtain ⟨recvMin, recvMax, _⟩ := fits.receive rx rxRead
    obtain ⟨sendMin, sendMax⟩ := fits.send tx txRead
    exact
      { recv_min := show config.receive_bytes.val ≤ _ by omega
        recv_max := show (Slice.len rx).val ≤ TcpEffect.maxHalf.val by omega
        send_min := show config.send_bytes.val ≤ _ by omega
        send_max := show (Slice.len tx).val ≤ TcpEffect.maxHalf.val by omega }
  by_cases same : TcpEffect.shiftForValue (Slice.len rx) =
      TcpEffect.shiftForValue config.receive_bytes
  swap
  · refine ⟨false, (TcpEffect.row_fits_effect ..).mpr (.scale capacities bounds
      { actual_read := TcpEffect.shift_for_eq _, requested_read := TcpEffect.shift_for_eq _ } same),
      nofun, fun fits => (same (UScalar.eq_of_val_eq ?_)).elim⟩
    rw [scale, scale, rxLen]
    exact (fits.receive rx rxRead).2.2
  refine ⟨_, (TcpEffect.row_fits_effect ..).mpr (.runs capacities bounds
    { actual_read := TcpEffect.shift_for_eq _
      requested_read := (TcpEffect.shift_for_eq _).trans (congrArg ok same.symm) }
    (by rw [TcpEffect.runs_capacity_eq, earlyRead, bind_ok])
    (by rw [TcpEffect.runs_capacity_eq, sackedRead, bind_ok]) rfl), ?_⟩
  have recvMin : config.receive_bytes.val ≤ (Slice.len rx).val := bounds.recv_min
  have recvMax : (Slice.len rx).val ≤ TcpEffect.maxHalf.val := bounds.recv_max
  have sendMin : config.send_bytes.val ≤ (Slice.len tx).val := bounds.send_min
  have sendMax : (Slice.len tx).val ≤ TcpEffect.maxHalf.val := bounds.send_max
  have runs : ((Slice.len early ≥ (TcpEffect.layoutOf config).early &&
      Slice.len sacked ≥ (TcpEffect.layoutOf config).runs) = true) ↔
      config.early_runs.val ≤ early.length ∧ config.runs.val ≤ sacked.length := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← Slice.len_val early,
      ← Slice.len_val sacked]
    exact Iff.rfl
  refine runs.trans ⟨fun ⟨earlyMin, sackedMin⟩ => ?_, fun fits =>
    ⟨fits.early early earlyRead, fits.sacked sacked sackedRead⟩⟩
  refine
    { receive := fun b read => ?_, send := fun b read => ?_
      early := fun r read => ?_, sacked := fun r read => ?_ }
  · obtain rfl := Library.ok_inj (rxRead.symm.trans read)
    exact ⟨by omega, by omega, by rw [← rxLen, ← scale, ← scale, same]⟩
  · obtain rfl := Library.ok_inj (txRead.symm.trans read)
    exact ⟨by omega, by omega⟩
  · obtain rfl := Library.ok_inj (earlyRead.symm.trans read)
    exact earlyMin
  · obtain rfl := Library.ok_inj (sackedRead.symm.trans read)
    exact sackedMin

theorem buffers_fit_answers (laws : TcpLayerTopInv.TcpStorageLaws mem) (counts : Counts mem)
    (config : memory.Config) (rows : Rw) :
    ∃ b, memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows
        (TcpEffect.layoutOf config) = ok b ∧
      (b = true ↔ ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok n →
        ∀ i : Usize, i.val < n.val → ∀ row,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) →
          RowFits mem config row) := by
  obtain ⟨n, counted⟩ := counts rows
  obtain ⟨b, scan⟩ := Loop.LoopFirst.exists_of_step (n := n) (start := 0#usize) (dflt := true)
    (Skip := TcpEffect.BuffersFitSkip mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows
        (TcpEffect.layoutOf config))
    (Hit := TcpEffect.BuffersFitStop mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows
        (TcpEffect.layoutOf config)) (by
      intro j _ _
      obtain ⟨o, _, read, _⟩ := laws.rows.1 rows j
      cases o with
      | none => exact .inl (.empty read)
      | some row =>
        obtain ⟨fits, checked, _⟩ := row_fits_answers laws config row
        cases fits with
        | true => exact .inl (.fitting read checked)
        | false => exact .inr ⟨false, .refused read checked⟩)
  refine ⟨b, TcpEffect.buffers_fit_effect.mpr (.checked counted scan), ?_⟩
  cases scan with
  | hit from_ below before at_ =>
    cases at_ with
    | refused read fails =>
      refine ⟨nofun, fun all => ?_⟩
      obtain ⟨_, checked, fitting⟩ := row_fits_answers laws config _
      obtain rfl := Library.ok_inj (checked.symm.trans fails)
      exact fitting.mpr (all n counted _ below _ read)
  | none all =>
    refine ⟨fun _ m counted' i below row read => ?_, fun _ => rfl⟩
    rw [counted] at counted'
    obtain rfl := Library.ok_inj counted'
    match all i (Nat.zero_le _) below with
    | .empty read' => rw [read] at read'; cases Library.ok_inj read'
    | .fitting read' fits =>
      rw [read] at read'
      obtain rfl := Option.some.inj (Library.ok_inj read')
      obtain ⟨_, checked, fitting⟩ := row_fits_answers laws config row
      exact fitting.mp (Library.ok_inj (checked.symm.trans fits))

theorem reset_rows_answers (laws : TcpLayerTopInv.TcpStorageLaws mem) (counts : Counts mem)
    (rows : Rw) :
    ∃ out, memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows = ok out := by
  obtain ⟨n, counted⟩ := counts rows
  obtain ⟨out, fold, -⟩ := Loop.LoopFold.exists_of_invariant (n := n) (i := 0#usize) (s := rows)
    (Step := TcpEffect.ResetRowsStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (fun _ _ => True) (fun _ => True) trivial (by
      intro j _ table _ _ _
      obtain ⟨o, back, _, read⟩ := laws.rows.1 table j
      cases o with
      | none => exact ⟨_, .empty read, trivial⟩
      | some row =>
        obtain ⟨cleared, reset⟩ := TcpLayerSettle.reset_closed_in_place_total (mem := mem) row
        exact ⟨_, .present read reset, trivial⟩) (fun _ _ _ _ => trivial)
  exact ⟨out, TcpEffect.reset_rows_effect.mpr (.reset counted fold)⟩

/-- **`Tcp::new` always answers, with a host exactly when the arenas fit.** -/
theorem new_answers (laws : TcpLayerTopInv.TcpStorageLaws mem) (counts : Counts mem)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Std.Array U8 32#usize) :
    ∃ o, Tcp.new mem config arenas key = ok o ∧ (o.isSome = true ↔ Fits mem config arenas) := by
  obtain ⟨n, counted⟩ := counts arenas.rows
  obtain ⟨owed, _, owedRead, _⟩ := laws.owed arenas.owed
  obtain ⟨b, checked, fits⟩ := buffers_fit_answers laws counts config arenas.rows
  obtain ⟨table, reset⟩ := reset_rows_answers laws counts arenas.rows
  have half := TcpEffect.maxHalf_val
  have length : (Slice.len owed).val = owed.length := by simp
  rw [TcpEffect.Tcp.new_eq, TcpEffect.max_half_eq, bind_ok]
  split
  · rename_i large
    refine ⟨none, rfl, nofun, fun good => ?_⟩
    have := good.receive_bytes
    have := good.send_bytes
    simp only [Bool.or_eq_true, decide_eq_true_eq] at large
    scalar_tac
  rename_i small
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at small
  rw [TcpEffect.layout_eq, bind_ok, counted, bind_ok]
  split
  · rename_i few
    refine ⟨none, rfl, nofun, fun good => ?_⟩
    have := good.places n counted
    have few : n.val < config.connections.val := few
    omega
  rename_i enough
  have enough : ¬ n.val < config.connections.val := enough
  rw [owedRead, bind_ok]
  dsimp only
  split
  · rename_i bad
    refine ⟨none, rfl, nofun, fun good => ?_⟩
    obtain ⟨least, some_, most⟩ := good.owed owed owedRead
    simp only [Bool.or_eq_true, decide_eq_true_eq, TcpEffect.layoutOf] at bad
    scalar_tac
  rename_i placed
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, TcpEffect.layoutOf] at placed
  rw [checked, bind_ok]
  cases b with
  | false =>
    refine ⟨none, by simp only [Bool.false_eq_true, ↓reduceIte], nofun, fun good => ?_⟩
    exact absurd (fits.mpr good.rows) (by decide)
  | true =>
    simp only [↓reduceIte, reset, bind_ok]
    refine ⟨some _, rfl, fun _ => ⟨?_, ?_, ?_, ?_, fits.mp rfl⟩, fun _ => rfl⟩
    · scalar_tac
    · scalar_tac
    · intro m counted'
      rw [counted] at counted'
      obtain rfl := Library.ok_inj counted'
      omega
    · intro o read
      rw [owedRead] at read
      obtain rfl := Library.ok_inj read
      scalar_tac

end TcpTop

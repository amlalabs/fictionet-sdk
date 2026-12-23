import TcpLayer.Top.Calls.Fits
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.RowFits
import TcpLayer.Effect.Tcp.New
import TcpLayer.Effect.Assemble.RunsCapacity
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Settle.SettleKeeps

/-! # `Tcp::new` always answers

`new_answers`: on lawful storage whose row table says how many places it has (`Counts`), `Tcp::new`
returns, with a host exactly when the arenas fit the configuration (`Fits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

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
  refine ⟨_, (TcpEffect.row_fits_effect ..).mpr (.read (TcpEffect.capacity_eq rxRead)
    (TcpEffect.capacity_eq txRead) (by rw [TcpEffect.runs_capacity_eq, earlyRead, bind_ok])
    (by rw [TcpEffect.runs_capacity_eq, sackedRead, bind_ok]) decide_eq_true_iff), ?_⟩
  have length {T : Type} (b : Slice T) (n : Usize) : Slice.len b = n ↔ b.length = n.val := by
    rw [← Slice.len_val b]
    exact ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have least {T : Type} (b : Slice T) (n : Usize) : n ≤ Slice.len b ↔ n.val ≤ b.length := by
    rw [← Slice.len_val b]
    exact Iff.rfl
  rw [decide_eq_true_iff, length, length, least, least]
  refine ⟨fun ⟨receive, send, earlyLeast, sackedLeast⟩ => ?_, fun fits =>
    ⟨fits.receive rx rxRead, fits.send tx txRead, fits.early early earlyRead,
      fits.sacked sacked sackedRead⟩⟩
  exact
    { receive := fun b read => Library.ok_inj (rxRead.symm.trans read) ▸ receive
      send := fun b read => Library.ok_inj (txRead.symm.trans read) ▸ send
      early := fun r read => Library.ok_inj (earlyRead.symm.trans read) ▸ earlyLeast
      sacked := fun r read => Library.ok_inj (sackedRead.symm.trans read) ▸ sackedLeast }

theorem buffers_fit_answers (laws : TcpLayerTopInv.TcpStorageLaws mem) (config : memory.Config) {rows : Rw} {n : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok n) :
    ∃ b, memory.buffers_fit mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows
        (TcpEffect.layoutOf config) = ok b ∧
      (b = true ↔
        (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok n →
          ∀ i : Usize, i.val < n.val →
            ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row)) ∧
        ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok n →
          ∀ i : Usize, i.val < n.val → ∀ row,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) →
            RowFits mem config row) := by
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
      | none => exact .inr ⟨false, .empty read⟩
      | some row =>
        obtain ⟨fits, checked, _⟩ := row_fits_answers laws config row
        cases fits with
        | true => exact .inl (.fitting read checked)
        | false => exact .inr ⟨false, .refused read checked⟩)
  refine ⟨b, TcpEffect.buffers_fit_effect.mpr (.checked counted scan), ?_⟩
  cases scan with
  | hit from_ below before at_ =>
    cases at_ with
    | empty read =>
      refine ⟨nofun, fun ⟨pop, _⟩ => ?_⟩
      obtain ⟨_, present⟩ := pop n counted _ below
      rw [read] at present
      cases Library.ok_inj present
    | refused read fails =>
      refine ⟨nofun, fun ⟨_, all⟩ => ?_⟩
      obtain ⟨_, checked, fitting⟩ := row_fits_answers laws config _
      obtain rfl := Library.ok_inj (checked.symm.trans fails)
      exact fitting.mpr (all n counted _ below _ read)
  | none all =>
    refine ⟨fun _ => ⟨fun m counted' i below => ?_, fun m counted' i below row read => ?_⟩,
      fun _ => rfl⟩
    · rw [counted] at counted'
      obtain rfl := Library.ok_inj counted'
      match all i (Nat.zero_le _) below with
      | .fitting read' _ => exact ⟨_, read'⟩
    · rw [counted] at counted'
      obtain rfl := Library.ok_inj counted'
      match all i (Nat.zero_le _) below with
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
  obtain ⟨b, checked, fits⟩ := buffers_fit_answers laws config counted
  obtain ⟨table, reset⟩ := reset_rows_answers laws counts arenas.rows
  obtain ⟨o, made⟩ := TcpEffect.Tcp.new_returns key counted owedRead checked reset
  have half := TcpEffect.maxHalf_val
  have length : (Slice.len owed).val = owed.length := by simp
  refine ⟨o, made, fun is => ?_, fun good => ?_⟩
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨receive, send, ⟨m, counted', enough⟩, ⟨read, owedRead', least, some_, most⟩, buffers, -⟩ :=
      (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
    obtain rfl := Library.ok_inj (checked.symm.trans buffers)
    rw [counted] at counted'
    obtain rfl := Library.ok_inj counted'
    rw [owedRead] at owedRead'
    obtain rfl := Library.ok_inj owedRead'
    have enough : config.connections.val ≤ n.val := enough
    have least : config.resets.val ≤ (Slice.len owed).val := least
    obtain ⟨pop, all⟩ := fits.mp rfl
    refine ⟨?_, ?_, ?_, ?_, pop, all⟩
    · scalar_tac
    · scalar_tac
    · intro m counted'
      rw [counted] at counted'
      obtain rfl := Library.ok_inj counted'
      exact enough
    · intro o read
      rw [owedRead] at read
      obtain rfl := Library.ok_inj read
      scalar_tac
  · have := good.receive_bytes
    have := good.send_bytes
    have places := good.places n counted
    obtain ⟨least, some_, most⟩ := good.owed owed owedRead
    obtain rfl : b = true := fits.mpr ⟨good.populated, good.rows⟩
    have host := (TcpEffect.Tcp.new_some mem config arenas key _).mpr
      { receive_le := show config.receive_bytes.val ≤ TcpEffect.maxHalf.val by scalar_tac
        send_le := show config.send_bytes.val ≤ TcpEffect.maxHalf.val by scalar_tac
        rows_enough := ⟨n, counted, places⟩
        owed_enough := ⟨owed, owedRead, show config.resets.val ≤ (Slice.len owed).val by omega,
          by scalar_tac, show (Slice.len owed).val ≤ TcpEffect.maxHalf.val by omega⟩
        buffers := checked, rows := ⟨table, reset, rfl⟩ }
    obtain rfl := Library.ok_inj (made.symm.trans host)
    rfl

end TcpTop

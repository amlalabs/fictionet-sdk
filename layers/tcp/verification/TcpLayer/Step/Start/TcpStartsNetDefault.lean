import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Memory.BuffersFit
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Memory.MaxHalf
import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Effect.Tcp.New

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStart

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

section NetDefaultWitness

/-! ## Check B2 closed witness: `tcp_starts_net_default` -/

/-- Concrete 1-row TCP memory dictionary matching `net`'s default 8192-byte
socket buffers, 8-run tables, and 4 owed-reset slots. -/
def defaultBufSlice : Slice U8 :=
  Slice.from (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac)

def defaultRunSlice : Slice assemble.Run :=
  Slice.from (List.replicate 8 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)

def defaultOwedSlice : Slice Owed :=
  Slice.from (List.replicate 4 NO_RESET) (by rw [List.length_replicate]; scalar_tac)

def defaultRowsInst :
    fictionet_core.layer.Rows (Option (conn.Conn (Slice U8) (Slice assemble.Run)))
      (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 1#usize
  row := fun r i => ok (if i = 0#usize then r else none)
  row_mut := fun r i => ok (if i = 0#usize then r else none, fun o => if i = 0#usize then o else r)

def defaultMem :
    memory.Memory Unit (Slice U8) (Slice assemble.Run)
      (Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_BufferSliceU8Inst := ⟨fun x => ok (x, fun y => y)⟩
  coreconvertAsRefSelf_RunsSliceRunInst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_RunsSliceRunInst := ⟨fun x => ok (x, fun y => y)⟩
  fictionet_corelayerPlacesSelf_RowsConnInst :=
    { RowsInst := defaultRowsInst
      place := fun r i x =>
        ok (if i = 0#usize ∧ r.isNone = true then (.Ok (), some x) else (.Err x, r))
      take := fun r i => ok (if i = 0#usize then (r, none) else (none, r)) }
  coreconvertAsRefSelf_OwedSliceOwedInst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_OwedSliceOwedInst := ⟨fun x => ok (x, fun y => y)⟩

/-- `net`'s real default TCP configuration (1 connection, 8192-byte RX/TX
buffers, 8 runs per table, 4 owed-reset places). -/
def defaultConfig : memory.Config :=
  { connections := 1#usize
    receive_bytes := 8192#usize
    send_bytes := 8192#usize
    runs := 8#usize
    early_runs := 8#usize
    resets := 4#usize }

def defaultKey : Std.Array U8 32#usize :=
  Std.Array.repeat 32#usize 0#u8

/-- Default `Arenas` on `defaultMem`. -/
def defaultArenasEmpty :
    memory.Arenas Unit (Slice U8) (Slice assemble.Run)
      (Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { rows := none, owed := defaultOwedSlice }

/-- Check B2 witness: `Tcp.new` accepts `defaultConfig` on a closed
configuration with zero free variables, proved on the foundations. -/
theorem tcp_starts_net_default :
    ∃ s, Tcp.new defaultMem defaultConfig defaultArenasEmpty defaultKey = ok (some s) := by
  simp only [TcpEffect.Tcp.new_eq, defaultConfig, defaultArenasEmpty, defaultMem]
  have hmh : ∃ m : Usize, memory.MAX_HALF = ok m ∧ 8192 ≤ m.val := by
    refine ⟨TcpEffect.maxHalf, TcpEffect.max_half_eq, ?_⟩
    rw [TcpEffect.maxHalf_val]
    scalar_tac
  obtain ⟨m, hm, hmge⟩ := hmh
  rw [hm, bind_ok]
  have h8192 : (8192#usize).val = 8192 := by decide
  have h4 : (4#usize).val = 4 := by decide
  have hcond1 : ((8192#usize > m) || (8192#usize > m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : m.val < (8192#usize).val := h; omega,
           fun h => by have : m.val < (8192#usize).val := h; omega⟩
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
  have hlay : ∃ lay, memory.layout
      { connections := 1#usize, receive_bytes := 8192#usize, send_bytes := 8192#usize, runs := 8#usize,
        early_runs := 8#usize, resets := 4#usize } = ok lay ∧
      lay.rows = 1#usize ∧ lay.owed = 4#usize := by
    exact ⟨_, TcpEffect.layout_eq _, rfl, rfl⟩
  obtain ⟨lay, hlay, hlay_rows, hlay_owed⟩ := hlay
  rw [hlay, bind_ok, hlay_rows, hlay_owed]
  have hcnt : defaultRowsInst.count none = ok 1#usize := rfl
  rw [hcnt, bind_ok]
  have hcnt_ok : ¬ ((1#usize : Usize) < 1#usize) := by decide
  simp only [hcnt_ok, ↓reduceIte, bind_ok]
  have holen : Slice.len defaultOwedSlice = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    simp [defaultOwedSlice, Slice.length]
  have howed_ok : (((4#usize < 4#usize) || (4#usize = 0#usize)) || (4#usize > m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by decide, by decide⟩, fun h => by have : m.val < (4#usize).val := h; omega⟩
  simp only [holen, howed_ok, Bool.false_eq_true, ↓reduceIte]
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := TcpLayerScoreboard.ok_of_spec
      (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simpa using hrv)
    exact hr.trans (congrArg ok this)
  have hbf : memory.buffers_fit
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      defaultRowsInst none lay = ok true := by
    refine TcpEffect.buffers_fit_effect.mpr
      (.checked (count_read := rfl) (scan := .none (all := ?_)))
    intro i _ below
    have atZero : i = 0#usize := UScalar.eq_of_val_eq (by
      have bound : (1#usize).val = 1 := by decide
      omega)
    subst i
    exact .empty (read := rfl)
  have hrr : memory.reset_rows
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      defaultRowsInst none = ok none := by
    refine TcpEffect.reset_rows_effect.mpr (.reset (count_read := rfl) (fold := ?_))
    have read : defaultRowsInst.row_mut none 0#usize = ok (none, fun o => o) := by
      simp [defaultRowsInst]
    exact .step (below := by decide) (st := .empty (read := read)) (inc := h01)
      (rest := .done (past := by decide))
  rw [hbf, bind_ok]
  simp only [↓reduceIte, hrr, bind_ok]
  exact ⟨_, rfl⟩

end NetDefaultWitness

#print axioms tcp_starts_net_default

end TcpLayerTopStart

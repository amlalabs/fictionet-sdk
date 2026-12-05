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
    resets := 4#usize }

def defaultKey : Std.Array U8 32#usize :=
  Std.Array.repeat 32#usize 0#u8

/-- Default `Arenas` on `defaultMem`. -/
def defaultArenasEmpty :
    memory.Arenas Unit (Slice U8) (Slice assemble.Run)
      (Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { rows := none, owed := defaultOwedSlice }

private theorem sat_mul_usize_exists (a b : Usize) :
    ∃ p, memory.sat_mul_usize a b = ok p := by
  unfold memory.sat_mul_usize
  by_cases hz : ((a = 0#usize) || (b = 0#usize)) = true
  · exact ⟨0#usize, by simp [hz]⟩
  · simp only [hz, ↓reduceIte]
    have hbpos : 0 < b.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
      have : b.val ≠ 0 := fun h0 => hz.2 (UScalar.eq_of_val_eq (by simpa using h0))
      omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := b) (by omega)
    rw [hq, bind_ok]
    by_cases hgt : a > q
    · exact ⟨core.num.Usize.MAX, by simp [hgt]⟩
    · have hle : a.val * b.val ≤ UScalar.max .Usize := by
        have haq : a.val ≤ q.val := by have : ¬ (q.val < a.val) := hgt; omega
        have hqb : q.val * b.val ≤ core.num.Usize.MAX.val := by
          rw [hqv]; exact Nat.div_mul_le_self _ _
        have hab : a.val * b.val ≤ q.val * b.val := Nat.mul_le_mul_right b.val haq
        have hmax : core.num.Usize.MAX.val = UScalar.max .Usize := by scalar_tac
        omega
      obtain ⟨p, hp, _⟩ := TcpLayerScoreboard.ok_of_spec (UScalar.mul_spec (x := a) (y := b) hle)
      exact ⟨p, by simp [hgt, hp]⟩

/-- Check B2 witness: `Tcp.new` accepts `defaultConfig` on a closed
configuration with zero free variables, proved on the foundations. -/
theorem tcp_starts_net_default :
    ∃ s, Tcp.new defaultMem defaultConfig defaultArenasEmpty defaultKey = ok (some s) := by
  unfold Tcp.new defaultConfig defaultArenasEmpty defaultMem
  have hmh : ∃ m : Usize, memory.MAX_HALF = ok m ∧ 8192 ≤ m.val := by
    unfold memory.MAX_HALF
    obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide)
    refine ⟨m, hm, ?_⟩
    have hmax : 8192 * 2 ≤ (core.num.Usize.MAX : Usize).val := by
      simp [core.num.Usize.MAX]; scalar_tac
    have h2 : (2#usize).val = 2 := by decide
    rw [h2] at hmv
    omega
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
      { connections := 1#usize, receive_bytes := 8192#usize, send_bytes := 8192#usize, runs := 8#usize, resets := 4#usize } = ok lay ∧
      lay.rows = 1#usize ∧ lay.owed = 4#usize := by
    unfold memory.layout
    obtain ⟨p1, hp1⟩ := sat_mul_usize_exists 1#usize (core.num.Usize.saturating_add 8192#usize 8192#usize)
    obtain ⟨p2, hp2⟩ := sat_mul_usize_exists 1#usize 2#usize
    obtain ⟨p3, hp3⟩ := sat_mul_usize_exists p2 8#usize
    refine ⟨{ rows := 1#usize, receive_bytes := 8192#usize, send_bytes := 8192#usize,
              runs := 8#usize, owed := 4#usize, buffer_bytes := p1, run_places := p3 }, ?_, rfl, rfl⟩
    simp only [lift, bind_ok, hp1, hp2, hp3]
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
    unfold memory.buffers_fit memory.buffers_fit_loop
    have hc : defaultRowsInst.count none = ok 1#usize := rfl
    have hr : defaultRowsInst.row none 0#usize = ok none := rfl
    rw [hc, bind_ok]
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte, hr, bind_ok, h01]
    unfold memory.buffers_fit_loop
    simp [show ¬ (1#usize < 1#usize) by decide]
  have hrr : memory.reset_rows
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      defaultRowsInst none = ok none := by
    unfold memory.reset_rows memory.reset_rows_loop
    have hc : defaultRowsInst.count none = ok 1#usize := rfl
    have hrm : defaultRowsInst.row_mut none 0#usize = ok (none, fun o => o) := by
      simp [defaultRowsInst]
    rw [hc, bind_ok]
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte, hrm, bind_ok, h01]
    unfold memory.reset_rows_loop
    simp [show ¬ (1#usize < 1#usize) by decide]
  rw [hbf, bind_ok]
  simp only [↓reduceIte, hrr, bind_ok]
  exact ⟨_, rfl⟩

end NetDefaultWitness

#print axioms tcp_starts_net_default

end TcpLayerTopStart

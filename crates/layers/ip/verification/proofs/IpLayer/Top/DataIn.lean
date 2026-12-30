import FictionetLayerIp
import CodecMeaning
import IpLayer.Effect.Constants
import IpLayer.Effect.MemoryLayout

/-! # `memory::data_in`, the one place proofs read it

`data_in arena SLOTS` is the data room of one of the `SLOTS` reassembly slots
an arena of `arena` octets is cut into, beside the room of one slot for a packet that
stays inside the host. A slot holds a 128-octet head and nine
octets for each eight of data; the room is at most `reasm::DATA_MAX`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- The data octets one of the four reassembly slots of an arena of `arena` octets holds beside a packet
that stays inside the host. -/
def dataIn (arena : Nat) : Nat := min ((arena / 5 - 128) / 9 * 8) 65536

theorem dataIn_le (arena : Nat) : dataIn arena ≤ 65536 := Nat.min_le_right _ _

theorem dataIn_whole (arena : Nat) : dataIn arena % 8 = 0 := by unfold dataIn; omega

/-- `data_in` always answers, and answers `dataIn`. -/
theorem data_in_val (arena : Usize) :
    ∃ data, memory.data_in arena reasm.SLOTS = ok data ∧ data.val = dataIn arena.val := by
  obtain ⟨slot, slotRun, slotVal⟩ := Library.ok_of_spec (Usize.div_spec (x := arena) (y := 5#usize) (by decide))
  replace slotVal : slot.val = arena.val / 5 := slotVal
  have places : core.num.Usize.saturating_add 4#usize 1#usize = 5#usize :=
    UScalar.eq_of_val_eq (by rw [places_val]; scalar_tac)
  unfold memory.data_in dataIn
  rw [reasm_SLOTS_eq, reasm_HEAD_eq, reasm_DATA_MAX_eq]
  simp only [show ¬ ((4#usize : Usize) = 0#usize) by decide, ↓reduceIte, lift, places, slotRun, Std.bind_ok]
  by_cases small : slot ≤ 128#usize
  · have small' : slot.val ≤ 128 := small
    exact ⟨0#usize, by simp only [small, ↓reduceIte], by rw [← slotVal]; simp; omega⟩
  · have big : 128 < slot.val := by have : ¬ slot.val ≤ 128 := small; omega
    obtain ⟨past, pastRun, pastVal⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := slot) (y := 128#usize) (by scalar_tac))
    obtain ⟨blocks, blocksRun, blocksVal⟩ := Library.ok_of_spec
      (Usize.div_spec (x := past) (y := 9#usize) (by decide))
    replace pastVal : past.val = slot.val - 128 := pastVal.1
    replace blocksVal : blocks.val = past.val / 9 := blocksVal
    obtain ⟨data, dataRun, dataVal⟩ := Library.ok_of_spec (Usize.mul_spec (x := blocks) (y := 8#usize)
      (by have := slot.hBounds; scalar_tac))
    replace dataVal : data.val = blocks.val * 8 := dataVal
    simp only [small, ↓reduceIte, pastRun, blocksRun, dataRun, Std.bind_ok]
    rw [← slotVal, ← pastVal, ← blocksVal, ← dataVal]
    by_cases over : data > 65536#usize
    · have over' : 65536 < data.val := over
      obtain ⟨q, qRun, qVal⟩ := Library.ok_of_spec (Usize.div_spec (x := 65536#usize) (y := 8#usize) (by decide))
      replace qVal : q.val = 8192 := by rw [qVal]; rfl
      obtain ⟨m, mRun, mVal⟩ := Library.ok_of_spec (Usize.mul_spec (x := q) (y := 8#usize) (by scalar_tac))
      replace mVal : m.val = q.val * 8 := mVal
      exact ⟨m, by simp only [over, ↓reduceIte, qRun, Std.bind_ok, mRun], by omega⟩
    · have over' : ¬ 65536 < data.val := over
      exact ⟨data, by simp only [over, ↓reduceIte], by omega⟩

end IpEffect

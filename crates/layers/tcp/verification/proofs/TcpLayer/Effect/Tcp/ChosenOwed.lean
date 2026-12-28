import FictionetLayerTcp.Groups.Tcp_chosen_owed
import TcpLayer.Effect.Tcp.Constants

/-! # `Tcp::chosen_owed`, the one place proofs read it

The place in the queue, from the first, of the first owed reply that was not
deferred. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type _}

/-- What `Tcp::chosen_owed` answers: the first reply when none was deferred,
else the one after the last deferred. -/
def chosenOwed (s : Tcp M Bf Rn Rw Ow) : Usize :=
  if s.deferred_mask &&& DEFERRED_OWED = 0#u8 then 0#usize
  else core.num.Usize.saturating_add s.owed_behind 1#usize

theorem Tcp.chosen_owed_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    fictionet_layer_tcp.Tcp.chosen_owed mem s = ok (chosenOwed s) := by
  simp only [fictionet_layer_tcp.Tcp.chosen_owed, lift, bind_ok, chosenOwed]
  split <;> rfl

theorem chosenOwed_first {s : Tcp M Bf Rn Rw Ow} (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) :
    chosenOwed s = 0#usize := ite_eq_left clear

/-- After a deferral the chosen place is the one behind the last deferred. -/
theorem chosenOwed_behind {s : Tcp M Bf Rn Rw Ow}
    (set_ : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8) (room : s.owed_behind.val < Usize.max) :
    (chosenOwed s).val = s.owed_behind.val + 1 := by
  rw [chosenOwed, ite_eq_right set_, core.num.Usize.saturating_add_val_eq,
    UScalar.max_USize_eq]
  scalar_tac

theorem chosenOwed_pos {s : Tcp M Bf Rn Rw Ow}
    (set_ : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8) : 0 < (chosenOwed s).val := by
  rw [chosenOwed, ite_eq_right set_, core.num.Usize.saturating_add_val_eq,
    UScalar.max_USize_eq]
  scalar_tac

/-- A reply was deferred when a later one than the first is chosen. -/
theorem owed_bit_of_chosen {s : Tcp M Bf Rn Rw Ow} (later : 0 < (chosenOwed s).val) :
    s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8 := fun clear => by
  rw [chosenOwed_first clear] at later
  exact Nat.lt_irrefl _ later

/-- An empty queue has no reply to choose. -/
theorem no_chosen_of_empty {s : Tcp M Bf Rn Rw Ow} (empty : s.owed_len = 0#usize) :
    ¬ chosenOwed s < s.owed_len := by rw [empty]; exact Nat.not_lt_zero _

/-- With nothing deferred only an empty queue has no reply to choose. -/
theorem owed_none_of_free {s : Tcp M Bf Rn Rw Ow} (free : s.deferred_mask = 0#u8)
    (none_ : s.owed_len.val ≤ (chosenOwed s).val) : s.owed_len = 0#usize := by
  rw [chosenOwed_first (by rw [free]; simp)] at none_
  exact UScalar.eq_of_val_eq (Nat.le_zero.mp none_)

theorem chosenOwed_congr {s s' : Tcp M Bf Rn Rw Ow}
    (mask : s'.deferred_mask &&& DEFERRED_OWED = s.deferred_mask &&& DEFERRED_OWED)
    (behind : s'.owed_behind = s.owed_behind) : chosenOwed s' = chosenOwed s := by
  rw [chosenOwed, chosenOwed, mask, behind]

/-- Marking rows deferred keeps the queue's bit. -/
theorem owed_bit_rows (mask : U8) :
    ((mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = mask &&& DEFERRED_OWED := by
  rw [UScalar.eq_equiv_bv_eq, DEFERRED_ROWS_eq, DEFERRED_OWED_eq]
  simp only [UScalar.bv_and, UScalar.bv_or]
  exact (by decide : ∀ bits : BitVec 8, ((bits ||| 1#8) &&& 2#8) = bits &&& 2#8) mask.bv

theorem owed_bit_set (mask : U8) : ((mask ||| DEFERRED_OWED) &&& DEFERRED_OWED) ≠ 0#u8 := by
  rw [Ne, UScalar.eq_equiv_bv_eq, DEFERRED_OWED_eq]
  simp only [UScalar.bv_and, UScalar.bv_or]
  exact (by decide : ∀ bits : BitVec 8, ((bits ||| 2#8) &&& 2#8) ≠ 0#8) mask.bv

/-- Deferring the chosen reply chooses the one behind it. -/
theorem chosenOwed_deferred {s s' : Tcp M Bf Rn Rw Ow}
    (mask : s'.deferred_mask = s.deferred_mask ||| DEFERRED_OWED)
    (behind : s'.owed_behind = chosenOwed s) (room : (chosenOwed s).val < Usize.max) :
    (chosenOwed s').val = (chosenOwed s).val + 1 := by
  rw [chosenOwed_behind (mask ▸ owed_bit_set _) (behind ▸ room), behind]

/-- Passing over the chosen reply chooses no earlier one. -/
theorem chosenOwed_le_next (s : Tcp M Bf Rn Rw Ow) :
    (chosenOwed s).val ≤ (chosenOwed ({ s with owed_behind := chosenOwed s } : Tcp M Bf Rn Rw Ow)).val := by
  by_cases clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8
  · rw [chosenOwed_first clear]; exact Nat.zero_le _
  · change _ ≤ (ite _ _ (core.num.Usize.saturating_add (chosenOwed s) 1#usize)).val
    rw [ite_eq_right clear, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have := (chosenOwed s).hBounds
    scalar_tac

end TcpEffect

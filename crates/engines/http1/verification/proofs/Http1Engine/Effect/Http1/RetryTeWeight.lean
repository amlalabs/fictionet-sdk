import Http1Engine.Effect.Http1.RetryWrittenChecks

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Te

variable (bytes : Slice U8)

theorem advance {i : Usize} {b : U16} (read : http1.class.at bytes i = ok b)
    (octet : b ≠ 256#u16) :
    (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 ∧
    i.val + 1 ≤ bytes.val.length := by
  have pos : i.val < bytes.val.length := by
    by_contra outside
    exact octet (Result.ok_injective (read.symm.trans (at_ge bytes i (by omega))))
  exact ⟨wadd_val _ _ (by scalar_tac), pos⟩

private theorem digits (i : Usize) (first value scale : U16) :
    ∃ weight j, http1.send.qvalue_loop bytes i first value scale = ok (weight, j) ∧
      i.val ≤ j.val := by
  rw [http1.send.qvalue_loop.eq_1]
  split
  · obtain ⟨d, read, _⟩ := at_spec bytes i
    simp only [read, lift, is_digit_spec, bind_ok]
    split
    · exact ⟨_, _, rfl, le_rfl⟩
    rename_i digit
    split
    · exact ⟨_, _, rfl, le_rfl⟩
    have step := (advance bytes read (by intro eq; subst d; simp at digit)).1
    obtain ⟨smaller, divide, size⟩ := Library.ok_of_spec
      (U16.div_spec scale (y := 10#u16) (by decide))
    rw [divide, bind_ok]
    obtain ⟨_, _, ran, le⟩ := digits (core.num.Usize.wrapping_add i 1#usize) first
      (core.num.U16.wrapping_add value
        (core.num.U16.wrapping_mul (core.num.U16.wrapping_sub d 48#u16) scale)) smaller
    exact ⟨_, _, ran, by omega⟩
  · exact ⟨_, _, rfl, le_rfl⟩
termination_by scale.val
decreasing_by
  rw [size]
  exact Nat.div_lt_self (by scalar_tac) (by decide)

theorem weight (c : Cursor) :
    ∃ w next, http1.send.qvalue bytes c = ok (w, next) ∧ c.at.val ≤ next.at.val := by
  obtain ⟨d, read, _⟩ := at_spec bytes c.at
  simp only [http1.send.qvalue, read, lift, bind_ok]
  split
  · exact ⟨_, _, rfl, le_rfl⟩
  rename_i first
  have step := (advance bytes read (by intro eq; subst d; contradiction)).1
  obtain ⟨dot, check, _⟩ := at_spec bytes (core.num.Usize.wrapping_add c.at 1#usize)
  rw [check, bind_ok]
  split
  · exact ⟨_, _, rfl, by dsimp only; omega⟩
  rename_i point
  have more := (advance bytes check (by intro eq; subst dot; contradiction)).1
  obtain ⟨_, _, ran, le⟩ := digits bytes
    (core.num.Usize.wrapping_add (core.num.Usize.wrapping_add c.at 1#usize) 1#usize)
    d (core.num.U16.wrapping_mul (core.num.U16.wrapping_sub d 48#u16) 1000#u16) 100#u16
  rw [ran, bind_ok]
  exact ⟨_, _, rfl, by dsimp only; omega⟩

end Http1EnginePorts.Sender.Te

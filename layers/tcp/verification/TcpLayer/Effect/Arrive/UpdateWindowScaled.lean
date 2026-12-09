import FictionetLayerTcp.Groups.seq_le32
import TcpLayer.Effect.Flight.HasRetry

/-! # `Conn::update_window_scaled`, the one place proofs read it

`Conn::update_window_scaled self position ack window` updates `send.window`,
`send.wl1`, and `send.wl2` when `(position, ack)` is at least as new as
`(wl1, wl2)` in 32-bit wire sequence space (`SND.WL1 < SEG.SEQ`, or
`SND.WL1 = SEG.SEQ` and `SND.WL2 ≤ SEG.ACK`), and leaves `self` unchanged
otherwise. An accepted increase schedules a pending path-MTU retry.

`update_window_scaled_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.update_window_scaled`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Low 32 bits of a 64-bit sequence number as a wire `U32`. -/
def wire32 (x : U64) : U32 :=
  UScalar.cast .U32 (x &&& 4294967295#u64)

/-- 32-bit serial sequence comparison `s ≤ t` (`t - s < 2 ^ 31` mod `2 ^ 32`). -/
def le32Bool (s t : U32) : Bool :=
  core.num.U32.wrapping_sub t s < 2147483648#u32

/-- Whether `(position, ack)` is at least as new as `(wl1, wl2)` in 32-bit
wire sequence space. -/
def updateWindowNewer (self : conn.Conn B E) (position ack : U64) : Bool :=
  let d := core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1)
  if d = 0#u32 then le32Bool (wire32 self.incarnation.send.wl2) (wire32 ack)
  else le32Bool 0#u32 d

/-- The connection after `Conn::update_window_scaled`: updates `send.window`,
`send.wl1`, and `send.wl2` when `updateWindowNewer` holds. It also schedules a
pending path-MTU retry when the accepted window grows. -/
def updateWindowScaled (self : conn.Conn B E) (position ack window : U64) : conn.Conn B E :=
  if updateWindowNewer self position ack then
    { self with
      incarnation :=
        { self.incarnation with
          send :=
            { self.incarnation.send with
              window := window, wl1 := position, wl2 := ack } }
      owes := if window > self.incarnation.send.window then
        if self.flight.retry_end != 0#u64 then true else self.owes
      else self.owes }
  else self

private theorem seq_wire_eq (x : U64) : seq.wire x = ok (wire32 x) := by
  unfold seq.wire wire32
  simp only [lift, bind_ok]

private theorem seq_le32_eq (s t : U32) : seq.le32 s t = ok (le32Bool s t) := by
  unfold seq.le32 le32Bool
  simp only [lift, bind_ok]

private theorem u32_wrapping_sub_val (t s : U32) :
    (core.num.U32.wrapping_sub t s).val = (t.val + 4294967296 - s.val) % 4294967296 := by
  have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  rw [core.num.U32.wrapping_sub_val_eq, h32]
  have h1 : t.val < 4294967296 := t.hBounds
  have h2 : s.val < 4294967296 := s.hBounds
  omega

/-- The numeric value of `wire32 x`: `x.val % 4294967296`. -/
theorem wire32_val (x : U64) : (wire32 x).val = x.val % 4294967296 := by
  unfold wire32
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits, UScalar.val_and]
  have h42 : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
  rw [h42, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- `le32Bool s t` holds iff `(t.val + 4294967296 - s.val) % 4294967296 < 2147483648`. -/
theorem le32Bool_iff (s t : U32) :
    le32Bool s t = true ↔ (t.val + 4294967296 - s.val) % 4294967296 < 2147483648 := by
  have hbound : (2147483648#u32).val = 2147483648 := rfl
  simp only [le32Bool, decide_eq_true_eq, UScalar.lt_equiv, u32_wrapping_sub_val, hbound]

/-- `updateWindowNewer self position ack` holds iff either `position` and
`wl1` match in 32-bit wire space and `ack` is at least `wl2`, or the 32-bit
difference `position - wl1` is strictly between `0` and `2 ^ 31`. -/
theorem updateWindowNewer_iff (self : conn.Conn B E) (position ack : U64) :
    updateWindowNewer self position ack = true ↔
      (let p := position.val % 4294967296
       let w1 := self.incarnation.send.wl1.val % 4294967296
       let w2 := self.incarnation.send.wl2.val % 4294967296
       let a := ack.val % 4294967296
       let d := (p + 4294967296 - w1) % 4294967296
       (p = w1 ∧ (a + 4294967296 - w2) % 4294967296 < 2147483648) ∨
       (0 < d ∧ d < 2147483648)) := by
  dsimp only
  unfold updateWindowNewer
  set d := core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1)
  have hd_val : d.val = (position.val % 4294967296 + 4294967296 -
      self.incarnation.send.wl1.val % 4294967296) % 4294967296 := by
    dsimp only [d]
    rw [u32_wrapping_sub_val, wire32_val, wire32_val]
  by_cases hd0 : d = 0#u32
  · have hdv : d.val = 0 := by rw [hd0]; rfl
    have hp : position.val % 4294967296 = self.incarnation.send.wl1.val % 4294967296 := by
      rw [hd_val] at hdv
      omega
    simp only [hd0, ↓reduceIte, le32Bool_iff, wire32_val]
    constructor
    · intro h
      exact Or.inl ⟨hp, h⟩
    · rintro (⟨_, h⟩ | ⟨hpos, _⟩)
      · exact h
      · rw [hp] at hpos
        omega
  · have hdv : d.val ≠ 0 := fun hv => hd0 (UScalar.eq_of_val_eq hv)
    have hp : position.val % 4294967296 ≠ self.incarnation.send.wl1.val % 4294967296 := by
      intro heq
      apply hdv
      rw [hd_val, heq]
      omega
    simp only [hd0, ↓reduceIte, le32Bool_iff]
    have hd_bound : d.val < 4294967296 := d.hBounds
    have h0 : (0#u32).val = 0 := rfl
    have hmod : (d.val + 4294967296 - (0#u32).val) % 4294967296 = d.val := by
      rw [h0]
      omega
    rw [hmod, hd_val]
    constructor
    · intro h
      exact Or.inr ⟨by rw [← hd_val]; omega, h⟩
    · rintro (⟨heq, _⟩ | ⟨_, h⟩)
      · exact absurd heq hp
      · exact h

/-- The effect lemma of `Conn::update_window_scaled`, the only proof that
unfolds `arrive.Conn.update_window_scaled`. -/
theorem update_window_scaled_eq (self : conn.Conn B E) (position ack window : U64) :
    arrive.Conn.update_window_scaled iR iM eR eM self position ack window =
      ok (updateWindowScaled self position ack window) := by
  unfold arrive.Conn.update_window_scaled updateWindowScaled updateWindowNewer
  simp only [seq_wire_eq, seq_le32_eq, flight_has_retry_eq, lift, bind_ok]
  by_cases hd : core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1) = 0#u32
  · simp only [hd, ↓reduceIte, bind_ok]
    cases le32Bool (wire32 self.incarnation.send.wl2) (wire32 ack) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases larger : window > self.incarnation.send.window <;>
      cases retry : (self.flight.retry_end != 0#u64) <;> simp_all
    simp [Nat.not_lt_of_ge larger]
  · simp only [hd, ↓reduceIte, bind_ok]
    cases le32Bool 0#u32
        (core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases larger : window > self.incarnation.send.window <;>
      cases retry : (self.flight.retry_end != 0#u64) <;> simp_all
    simp [Nat.not_lt_of_ge larger]

/-- When `(position, ack)` is at least as new as `(wl1, wl2)`,
`Conn::update_window_scaled` updates `send.window`, `send.wl1`, and `send.wl2`
and schedules a pending path-MTU retry when the window grows. -/
theorem update_window_scaled_update_eq {self : conn.Conn B E} {position ack window : U64}
    (newer : updateWindowNewer self position ack = true) :
    arrive.Conn.update_window_scaled iR iM eR eM self position ack window =
      ok
        { self with
          incarnation :=
            { self.incarnation with
              send :=
                { self.incarnation.send with
                  window := window, wl1 := position, wl2 := ack } }
          owes := if window > self.incarnation.send.window then
            if self.flight.retry_end != 0#u64 then true else self.owes
          else self.owes } := by
  rw [update_window_scaled_eq]
  unfold updateWindowScaled
  simp only [newer, ↓reduceIte]

/-- When `(position, ack)` is older than `(wl1, wl2)`,
`Conn::update_window_scaled` leaves `self` unchanged. -/
theorem update_window_scaled_keep_eq {self : conn.Conn B E} {position ack window : U64}
    (older : updateWindowNewer self position ack = false) :
    arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok self := by
  rw [update_window_scaled_eq]
  unfold updateWindowScaled
  simp only [older, Bool.false_eq_true, ↓reduceIte]

/-- `Conn::update_window_scaled` always succeeds, returning
`updateWindowScaled self position ack window`. -/
theorem update_window_scaled_exists (self : conn.Conn B E) (position ack window : U64) :
    ∃ out : conn.Conn B E,
      arrive.Conn.update_window_scaled iR iM eR eM self position ack window = ok out ∧
      out = updateWindowScaled self position ack window :=
  ⟨updateWindowScaled self position ack window,
    update_window_scaled_eq iR iM eR eM self position ack window, rfl⟩

/-- The new-window branch carries the updated output scheduling flag. -/
theorem updateWindowScaled_shape (self : conn.Conn B E) (position ack window : U64) :
    let out := updateWindowScaled self position ack window
    out = if updateWindowNewer self position ack then
      { self with
        incarnation.send := { self.incarnation.send with window := window, wl1 := position, wl2 := ack }
        owes := out.owes }
    else self := by
  unfold updateWindowScaled
  cases updateWindowNewer self position ack <;> rfl

theorem updateWindowScaled_window (self : conn.Conn B E) (position ack window : U64) :
    let out := updateWindowScaled self position ack window
    out.incarnation.send.window = window ∨ out.incarnation.send.window = self.incarnation.send.window := by
  unfold updateWindowScaled
  cases updateWindowNewer self position ack
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `updateWindowScaled` changes only `incarnation.send.window`,
`incarnation.send.wl1`, `incarnation.send.wl2`, and `owes`. -/
theorem updateWindowScaled_frame (self : conn.Conn B E) (position ack window : U64) :
    let out := updateWindowScaled self position ack window
    out =
      { self with
        incarnation :=
          { self.incarnation with
            send :=
              { self.incarnation.send with
                window := out.incarnation.send.window,
                wl1 := out.incarnation.send.wl1,
                wl2 := out.incarnation.send.wl2 } }
        owes := out.owes } := by
  unfold updateWindowScaled
  cases updateWindowNewer self position ack <;> rfl

end TcpEffect

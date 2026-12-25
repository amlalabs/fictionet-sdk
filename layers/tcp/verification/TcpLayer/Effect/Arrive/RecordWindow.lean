import TcpLayer.Effect.Seq.Raise
import FictionetLayerTcp.Groups.seq_le32
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Seq.Le32
import TcpLayer.Effect.Seq.Wire

/-! # `Conn::record_window`, the one place proofs read it

`Conn::record_window self position ack window` updates `send.window`,
`send.wl1`, and `send.wl2` when `(position, ack)` is at least as new as
`(wl1, wl2)` in 32-bit wire sequence space (`SND.WL1 < SEG.SEQ`, or
`SND.WL1 = SEG.SEQ` and `SND.WL2 ≤ SEG.ACK`), and leaves `self` unchanged
otherwise. An accepted increase schedules a pending path-MTU retry.

`record_window_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.record_window`. -/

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

/-- Whether `(position, ack)` is at least as new as `(wl1, wl2)` in 32-bit
wire sequence space. -/
def updateWindowNewer (self : conn.Conn B E) (position ack : U64) : Bool :=
  let d := core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1)
  if d = 0#u32 then
    decide (core.num.U32.wrapping_sub (wire32 ack) (wire32 self.incarnation.send.wl2) < 2147483648#u32)
  else decide (core.num.U32.wrapping_sub d 0#u32 < 2147483648#u32)

/-- The highest right edge offered once a segment at `ack` offers `window`. -/
def offeredEdge (self : conn.Conn B E) (ack window : U64) : U64 :=
  if core.num.U64.saturating_add ack window > self.incarnation.send.edge then
    core.num.U64.saturating_add ack window
  else self.incarnation.send.edge

/-- It is the larger of the old edge and SEG.ACK + SEG.WND, as numbers. -/
theorem offeredEdge_val (self : conn.Conn B E) (ack window : U64) :
    (offeredEdge self ack window).val =
      max self.incarnation.send.edge.val (min U64.max (ack.val + window.val)) := by
  exact raise_val _ _ _

/-- The connection after `Conn::record_window`: raises `send.edge` to the edge offered, and
updates `send.window`, `send.taken`, `send.wl1`, and `send.wl2` when `updateWindowNewer` holds. It
also schedules a pending path-MTU retry when the accepted window grows. -/
def recordWindow (self : conn.Conn B E) (position ack window : U64) : conn.Conn B E :=
  if updateWindowNewer self position ack then
    { self with
      incarnation :=
        { self.incarnation with
          send :=
            { self.incarnation.send with
              window := window, wl1 := position, wl2 := ack, taken := window,
              edge := offeredEdge self ack window } }
      owes := if window > self.incarnation.send.window then
        if self.flight.retry_end != 0#u64 then true else self.owes
      else self.owes }
  else
    { self with
      incarnation := { self.incarnation with
        send := { self.incarnation.send with edge := offeredEdge self ack window } } }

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
    simp only [hd0, ↓reduceIte, decide_eq_true_eq, UScalar.lt_equiv, u32_wrapping_sub_val,
      wire32_val, show (2147483648#u32).val = 2147483648 from rfl]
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
    simp only [hd0, ↓reduceIte, decide_eq_true_eq, UScalar.lt_equiv, u32_wrapping_sub_val,
      show (2147483648#u32).val = 2147483648 from rfl]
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

private theorem if_ok_eq {α : Type _} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b) = ok (if c then a else b) := by
  split <;> rfl

/-- The effect lemma of `Conn::record_window`, the only proof that
unfolds `arrive.Conn.record_window`. -/
theorem record_window_eq (self : conn.Conn B E) (position ack window : U64) :
    arrive.Conn.record_window iR iM eR eM self position ack window =
      ok (recordWindow self position ack window) := by
  unfold arrive.Conn.record_window recordWindow updateWindowNewer
  have wire : ∀ x, seq.wire x = ok (wire32 x) := wire_eq
  simp only [wire, le32_eq, flight_has_retry_eq, lift, bind_ok, if_ok_eq]
  rw [← offeredEdge]
  by_cases hd : core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1) = 0#u32
  · simp only [hd, ↓reduceIte]
    cases decide (core.num.U32.wrapping_sub (wire32 ack) (wire32 self.incarnation.send.wl2) <
        2147483648#u32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases larger : window > self.incarnation.send.window <;>
      cases retry : (self.flight.retry_end != 0#u64) <;> simp_all
    simp [Nat.not_lt_of_ge larger]
  · simp only [hd, ↓reduceIte]
    cases decide (core.num.U32.wrapping_sub
        (core.num.U32.wrapping_sub (wire32 position) (wire32 self.incarnation.send.wl1)) 0#u32 <
        2147483648#u32) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases larger : window > self.incarnation.send.window <;>
      cases retry : (self.flight.retry_end != 0#u64) <;> simp_all
    simp [Nat.not_lt_of_ge larger]

/-- When `(position, ack)` is at least as new as `(wl1, wl2)`,
`Conn::record_window` updates `send.window`, `send.wl1`, and `send.wl2`
and schedules a pending path-MTU retry when the window grows. -/
theorem record_window_update_eq {self : conn.Conn B E} {position ack window : U64}
    (newer : updateWindowNewer self position ack = true) :
    arrive.Conn.record_window iR iM eR eM self position ack window =
      ok
        { self with
          incarnation :=
            { self.incarnation with
              send :=
                { self.incarnation.send with
                  window := window, wl1 := position, wl2 := ack, taken := window,
                  edge := offeredEdge self ack window } }
          owes := if window > self.incarnation.send.window then
            if self.flight.retry_end != 0#u64 then true else self.owes
          else self.owes } := by
  rw [record_window_eq]
  unfold recordWindow
  simp only [newer, ↓reduceIte]

/-- When `(position, ack)` is older than `(wl1, wl2)`,
`Conn::record_window` changes only the highest edge offered. -/
theorem record_window_keep_eq {self : conn.Conn B E} {position ack window : U64}
    (older : updateWindowNewer self position ack = false) :
    arrive.Conn.record_window iR iM eR eM self position ack window =
      ok { self with
        incarnation := { self.incarnation with
          send := { self.incarnation.send with edge := offeredEdge self ack window } } } := by
  rw [record_window_eq]
  unfold recordWindow
  simp only [older, Bool.false_eq_true, ↓reduceIte]

/-- `Conn::record_window` always succeeds, returning
`recordWindow self position ack window`. -/
theorem record_window_exists (self : conn.Conn B E) (position ack window : U64) :
    ∃ out : conn.Conn B E,
      arrive.Conn.record_window iR iM eR eM self position ack window = ok out ∧
      out = recordWindow self position ack window :=
  ⟨recordWindow self position ack window,
    record_window_eq iR iM eR eM self position ack window, rfl⟩

/-- The new-window branch carries the updated output scheduling flag. -/
theorem recordWindow_shape (self : conn.Conn B E) (position ack window : U64) :
    let out := recordWindow self position ack window
    out = if updateWindowNewer self position ack then
      { self with
        incarnation.send := { self.incarnation.send with
          window := window, wl1 := position, wl2 := ack, taken := window, edge := offeredEdge self ack window }
        owes := out.owes }
    else { self with
      incarnation.send := { self.incarnation.send with edge := offeredEdge self ack window } } := by
  unfold recordWindow
  cases updateWindowNewer self position ack <;> rfl

theorem recordWindow_window (self : conn.Conn B E) (position ack window : U64) :
    let out := recordWindow self position ack window
    out.incarnation.send.window = window ∨ out.incarnation.send.window = self.incarnation.send.window := by
  unfold recordWindow
  cases updateWindowNewer self position ack
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `recordWindow` changes only `incarnation.send.window`,
`incarnation.send.wl1`, `incarnation.send.wl2`, `incarnation.send.taken`, `incarnation.send.edge`,
and `owes`. -/
theorem recordWindow_frame (self : conn.Conn B E) (position ack window : U64) :
    let out := recordWindow self position ack window
    out =
      { self with
        incarnation :=
          { self.incarnation with
            send :=
              { self.incarnation.send with
                window := out.incarnation.send.window,
                wl1 := out.incarnation.send.wl1,
                wl2 := out.incarnation.send.wl2,
                taken := out.incarnation.send.taken,
                edge := out.incarnation.send.edge } }
        owes := out.owes } := by
  unfold recordWindow
  cases updateWindowNewer self position ack <;> rfl

end TcpEffect

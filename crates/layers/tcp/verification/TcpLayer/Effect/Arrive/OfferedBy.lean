import FictionetLayerTcp.Groups.arrive_Conn_offered_by
import Library
import TcpLayer.Effect.Arrive.Has

/-! # `Conn::offered_by`, the one place proofs read it

`offered_by self seg` is the send window `seg` offers: SEG.WND as it stands on a segment with
SYN (RFC 7323 section 2.2: "The window field in a segment where the SYN bit is set (i.e., a
<SYN> or <SYN,ACK>) MUST NOT be scaled."), and SEG.WND shifted left by `agreed.send_shift` on any
other.

`offered_by_eq` states the call and `offered_by_val` its value, `offeredWindow`. The first is the only proof that unfolds `arrive.Conn.offered_by`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What `Conn::offered_by` answers: SEG.WND as it stands with SYN, scaled without. -/
abbrev offeredBy (self : conn.Conn B E) (seg : arrive.Seg) : Result U64 :=
  if ((seg.flags &&& arrive.SYN) != 0#u8) = true then ok (UScalar.cast .U64 seg.window)
  else UScalar.cast .U64 seg.window <<< self.incarnation.agreed.send_shift

/-- The effect lemma of `Conn::offered_by`, failures included. -/
theorem offered_by_eq (self : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.offered_by iR iM eR eM self seg = offeredBy self seg := by
  unfold arrive.Conn.offered_by offeredBy
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [lift, bind_ok]

/-- Without SYN the window is scaled. -/
theorem offeredBy_of_no_syn (self : conn.Conn B E) (seg : arrive.Seg)
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) :
    offeredBy self seg =
      core.convert.num.FromU64U16.from seg.window <<< self.incarnation.agreed.send_shift := by
  simp only [offeredBy, noSyn, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Two rows with the same Window Scale agreement are offered the same window. -/
theorem offered_by_congr {self other : conn.Conn B E} (seg : arrive.Seg)
    (shift : other.incarnation.agreed.send_shift = self.incarnation.agreed.send_shift) :
    arrive.Conn.offered_by iR iM eR eM other seg = arrive.Conn.offered_by iR iM eR eM self seg := by
  simp only [offered_by_eq, offeredBy, shift]

/-- The octets `seg` offers under the agreed `shift`: SEG.WND, scaled unless the segment has SYN
(RFC 7323 section 2.2). -/
def offeredWindow (shift : U8) (seg : arrive.Seg) : Nat :=
  if ((seg.flags &&& arrive.SYN) != 0#u8) = true then seg.window.val
  else seg.window.val * 2 ^ shift.val

/-- Without SYN the window is scaled. -/
theorem offeredWindow_of_no_syn (shift : U8) {seg : arrive.Seg}
    (noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false) :
    offeredWindow shift seg = seg.window.val * 2 ^ shift.val := by
  simp only [offeredWindow, noSyn, Bool.false_eq_true, ↓reduceIte]

/-- With a shift of at most 14 (RFC 7323 section 2.3) a segment offers less than 2^30 octets. -/
theorem offeredWindow_le {shift : U8} (seg : arrive.Seg) (small : shift.val ≤ 14) :
    offeredWindow shift seg ≤ 65535 * 2 ^ 14 := by
  have field : seg.window.val ≤ 65535 := by scalar_tac
  unfold offeredWindow
  split
  · omega
  · exact Nat.mul_le_mul field (Nat.pow_le_pow_right (by decide) small)

/-- With a send shift of at most 14 the call answers `offeredWindow`. -/
theorem offered_by_val (self : conn.Conn B E) (seg : arrive.Seg)
    (small : self.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ offered, arrive.Conn.offered_by iR iM eR eM self seg = ok offered ∧
      offered.val = offeredWindow self.incarnation.agreed.send_shift seg := by
  have bound := offeredWindow_le seg small
  unfold offeredWindow at bound ⊢
  rw [offered_by_eq]
  unfold offeredBy
  cases flag : ((seg.flags &&& arrive.SYN) != 0#u8)
  · simp only [flag, Bool.false_eq_true, ↓reduceIte] at bound ⊢
    have same : (UScalar.cast .U64 seg.window : U64).val = seg.window.val := by simp
    obtain ⟨offered, call, value, -⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_spec (x := UScalar.cast .U64 seg.window)
        (y := self.incarnation.agreed.send_shift) (UScalar.size .U64)
        (by simp [UScalarTy.numBits]; omega) rfl)
    refine ⟨offered, call, ?_⟩
    rw [value, same, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalar.size_def, UScalarTy.numBits]; omega)
  · exact ⟨_, rfl, by simp⟩

end TcpEffect

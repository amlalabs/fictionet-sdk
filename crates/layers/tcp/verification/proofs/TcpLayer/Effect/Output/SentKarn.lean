import FictionetLayerTcp.Groups.output_Conn_sent_karn

/-! # `Conn::sent_karn`, the one place proofs read it

`sent_karn` updates Karn's RTT tracking marker after a segment covering
`seqNo .. endSeq` is emitted given `prevMax` and `now`, whether or not
Timestamps were agreed:
- When `seqNo < prevMax` (a retransmission), it clears `karn.active` to `false`.
- Otherwise, when `karn.active = false`, it arms the marker with `seq := endSeq`,
  `sent_at := now`, and `active := true`.
- Otherwise, `self` is unchanged.

`sent_karn_eq` states this equation directly as `sentKarnValue`. This is the
only file that unfolds `output.Conn.sent_karn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Post-state `sent_karn` returns for `self`, `seqNo`, `endSeq`, `prevMax`, and `now`. -/
def sentKarnValue (self : conn.Conn B E) (seqNo endSeq prevMax now : U64) : conn.Conn B E :=
  if seqNo < prevMax then
    { self with incarnation := { self.incarnation with
      karn := { self.incarnation.karn with active := false } } }
  else if self.incarnation.karn.active then self
  else
    { self with incarnation := { self.incarnation with
      karn := { self.incarnation.karn with seq := endSeq, sent_at := now, active := true } } }

/-- The effect lemma of `sent_karn`, the only proof that unfolds it. -/
theorem sent_karn_eq (self : conn.Conn B E) (seqNo endSeq prevMax now : U64) :
    output.Conn.sent_karn iR iM eR eM self seqNo endSeq prevMax now =
      ok (sentKarnValue self seqNo endSeq prevMax now) := by
  unfold output.Conn.sent_karn sentKarnValue
  by_cases hlt : seqNo < prevMax
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    cases self.incarnation.karn.active <;> simp

/-- On a retransmission (`seqNo.val < prevMax.val`), `sent_karn` clears `karn.active`. -/
theorem sent_karn_retransmit_eq (self : conn.Conn B E) (seqNo endSeq prevMax now : U64)
    (hlt : seqNo.val < prevMax.val) :
    output.Conn.sent_karn iR iM eR eM self seqNo endSeq prevMax now =
      ok { self with incarnation := { self.incarnation with
        karn := { self.incarnation.karn with active := false } } } := by
  rw [sent_karn_eq]
  have hlt' : seqNo < prevMax := by simpa [UScalar.lt_equiv] using hlt
  simp [sentKarnValue, hlt']

/-- When `prevMax.val ≤ seqNo.val` and `karn.active = false`, `sent_karn` arms
the Karn marker at `(endSeq, now)`. -/
theorem sent_karn_arm_any (self : conn.Conn B E) (seqNo endSeq prevMax now : U64)
    (hge : prevMax.val ≤ seqNo.val)
    (hinactive : self.incarnation.karn.active = false) :
    output.Conn.sent_karn iR iM eR eM self seqNo endSeq prevMax now =
      ok { self with incarnation := { self.incarnation with
        karn := { self.incarnation.karn with seq := endSeq, sent_at := now, active := true } } } := by
  rw [sent_karn_eq]
  have hnot : ¬ (seqNo < prevMax) := by simpa [UScalar.lt_equiv] using Nat.not_lt.mpr hge
  simp [sentKarnValue, hnot, hinactive]

/-- When `prevMax.val ≤ seqNo.val`, timestamps are `Off`, and `karn.active = false`,
`sent_karn` arms the Karn marker at `(endSeq, now)`. -/
theorem sent_karn_arm_eq (self : conn.Conn B E) (seqNo endSeq prevMax now : U64)
    (hge : prevMax.val ≤ seqNo.val)
    (_hoff : self.incarnation.agreed.stamps = .Off)
    (hinactive : self.incarnation.karn.active = false) :
    output.Conn.sent_karn iR iM eR eM self seqNo endSeq prevMax now =
      ok { self with incarnation := { self.incarnation with
        karn := { self.incarnation.karn with seq := endSeq, sent_at := now, active := true } } } :=
  sent_karn_arm_any iR iM eR eM self seqNo endSeq prevMax now hge hinactive

/-- When `prevMax.val ≤ seqNo.val` and `karn.active = true`, `sent_karn` leaves
`self` unchanged. -/
theorem sent_karn_unchanged_eq (self : conn.Conn B E) (seqNo endSeq prevMax now : U64)
    (hge : prevMax.val ≤ seqNo.val)
    (hkeep : self.incarnation.karn.active = true) :
    output.Conn.sent_karn iR iM eR eM self seqNo endSeq prevMax now = ok self := by
  rw [sent_karn_eq]
  have hnot : ¬ (seqNo < prevMax) := by simpa [UScalar.lt_equiv] using Nat.not_lt.mpr hge
  simp [sentKarnValue, hnot, hkeep]

end TcpEffect

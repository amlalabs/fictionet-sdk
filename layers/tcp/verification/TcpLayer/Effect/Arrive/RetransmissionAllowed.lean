import FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import TcpLayer.Effect.Arrive.Has
import Library

/-! # `Conn::retransmission_allowed`, the one place proofs read it

`Conn::retransmission_allowed self flags now` exempts the first SYN,ACK owed
on a passive open from the R1/R2 limit, and otherwise delegates to
`Conn::check_retrans_r1_r2`:

- `exempt`: `first_syn_ack_owed = ok true` and SYN is set -> `(true, self)`.
- `checked`: otherwise -> `arrive.Conn.check_retrans_r1_r2 self now`.

`retransmission_allowed_effect` states a run as `RetransmissionAllowedRun`.
This is the only file that unfolds `arrive.Conn.retransmission_allowed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRetransAllowed

instance : DecidableEq conn.FirstSynAck := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

theorem first_syn_ack_owed_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    arrive.Conn.first_syn_ack_owed bR bM eR eM row =
      ok (decide (row.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed)) := by
  unfold arrive.Conn.first_syn_ack_owed
  cases row.incarnation.send_cold.first_syn_ack <;> rfl

end TcpLayerRetransAllowed

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.retransmission_allowed` answers. -/
inductive RetransmissionAllowedRun (self : conn.Conn B E) (flags : U8) (now : U64) :
    Bool × conn.Conn B E → Prop
  /-- First SYN,ACK owed and SYN flag set: exempt from R1/R2. -/
  | exempt (owed : arrive.Conn.first_syn_ack_owed iR iM eR eM self = ok true)
      (is_syn : (flags &&& arrive.SYN) ≠ 0#u8) :
      RetransmissionAllowedRun self flags now (true, self)
  /-- Otherwise: delegates to `arrive.Conn.check_retrans_r1_r2`. -/
  | checked {owed_flag : Bool} {out : Bool × conn.Conn B E}
      (owed_ok : arrive.Conn.first_syn_ack_owed iR iM eR eM self = ok owed_flag)
      (not_exempt : ¬ (owed_flag = true ∧ (flags &&& arrive.SYN) ≠ 0#u8))
      (check_ok : arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now = ok out) :
      RetransmissionAllowedRun self flags now out

/-- `arrive.Conn.retransmission_allowed` succeeds with `out` iff
`RetransmissionAllowedRun` holds. -/
theorem retransmission_allowed_effect (self : conn.Conn B E) (flags : U8) (now : U64)
    (out : Bool × conn.Conn B E) :
    arrive.Conn.retransmission_allowed iR iM eR eM self flags now = ok out ↔
      RetransmissionAllowedRun iR iM eR eM self flags now out := by
  constructor
  · intro h
    unfold arrive.Conn.retransmission_allowed at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    rw [TcpLayerHas.has_eq, bind_ok] at h
    by_cases hex : (b && ((flags &&& arrive.SYN) != 0#u8)) = true
    · simp only [hex, ↓reduceIte] at h
      cases Library.ok_inj h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hex
      obtain ⟨rfl, hsyn⟩ := hex
      exact .exempt hb hsyn
    · have hex' : (b && ((flags &&& arrive.SYN) != 0#u8)) = false :=
        Bool.eq_false_iff.mpr hex
      simp only [hex', Bool.false_eq_true, ↓reduceIte] at h
      have hne : ¬ (b = true ∧ (flags &&& arrive.SYN) ≠ 0#u8) := by
        intro ⟨hb1, hsyn⟩
        exact hex (by simp [hb1, hsyn])
      exact .checked hb hne h
  · intro h
    unfold arrive.Conn.retransmission_allowed
    match h with
    | .exempt (owed := hb) (is_syn := hsyn) =>
      have hsyn' : ((flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
      simp only [hb, bind_ok, TcpLayerHas.has_eq, hsyn', Bool.true_and, ↓reduceIte]
    | .checked (owed_flag := owed_flag) (owed_ok := hb) (not_exempt := hne) (check_ok := hchk) =>
      have hex' : (owed_flag && ((flags &&& arrive.SYN) != 0#u8)) = false := by
        cases owed_flag with
        | false => rfl
        | true =>
          by_cases hs : (flags &&& arrive.SYN) = 0#u8
          · simp [hs]
          · exact absurd ⟨rfl, hs⟩ hne
      simp only [hb, bind_ok, TcpLayerHas.has_eq, hex', Bool.false_eq_true, ↓reduceIte, hchk]

/-- Equation form of `arrive.Conn.retransmission_allowed` once `first_syn_ack_owed`
has answered `b` (including failure cases of `check_retrans_r1_r2`). -/
theorem retransmission_allowed_eq_of_owed (self : conn.Conn B E) (flags : U8) (now : U64)
    {b : Bool} (hb : arrive.Conn.first_syn_ack_owed iR iM eR eM self = ok b) :
    arrive.Conn.retransmission_allowed iR iM eR eM self flags now =
      if b && ((flags &&& arrive.SYN) != 0#u8) then ok (true, self)
      else arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now := by
  unfold arrive.Conn.retransmission_allowed
  rw [hb, bind_ok, TcpLayerHas.has_eq, bind_ok]

end TcpEffect

import FictionetLayerTcp

/-! # `Conn::idle_sent`, the one place proofs read it

`idle_sent` records a transmitted segment on a row that is keeping idle state.
If the segment is a keep-alive probe (`seq < SND.NXT`, zero text, no FIN), it
clears `keep_alive_owed`, saturates `probes_unanswered` by `1`, and stamps
`keep_alive_from` and `last_keep_alive` with `now`. If the segment occupies
sequence space (text, SYN or FIN) while nothing was in flight (`SND.MAX = SND.UNA`),
it stamps `outstanding_since` with `now`. `idle_sent_eq` is the only proof that
unfolds `alive.Conn.idle_sent`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::idle_sent`. -/
theorem idle_sent_eq (row : conn.Conn B E) (plan : output.Plan) (now : U64) :
    let isKa : Bool := decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8)
    let occupies : Bool := decide (0 < plan.text.val ∨
      (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    alive.Conn.idle_sent iR iM eR eM row plan now =
      ok { row with
        incarnation.keep_alive_owed :=
          if isKa then conn.KeepAlive.No else row.incarnation.keep_alive_owed
        incarnation.probes_unanswered :=
          if isKa then core.num.U8.saturating_add row.incarnation.probes_unanswered 1#u8
          else row.incarnation.probes_unanswered
        incarnation.keep_alive_from := if isKa then now else row.incarnation.keep_alive_from
        incarnation.last_keep_alive := if isKa then now else row.incarnation.last_keep_alive
        incarnation.outstanding_since :=
          if occupies && decide (row.incarnation.send.max = row.incarnation.send.una) then now
          else row.incarnation.outstanding_since } := by
  dsimp only
  unfold alive.Conn.idle_sent
  simp only [lift, bind_ok]
  have hka_eq :
      ((decide (plan.seq < row.incarnation.send.next) && decide (plan.text = 0#u64)) &&
        decide ((plan.flags &&& arrive.FIN) = 0#u8)) =
      decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
        (plan.flags &&& arrive.FIN) = 0#u8) := by
    by_cases h1 : plan.seq.val < row.incarnation.send.next.val <;>
      by_cases h2 : plan.text = 0#u64 <;>
      by_cases h3 : (plan.flags &&& arrive.FIN) = 0#u8 <;>
      simp [h1, h2, h3, UScalar.lt_equiv]
  have hocc_eq :
      ((decide (plan.text > 0#u64) || (plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8)) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)) =
      (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
        decide (row.incarnation.send.max = row.incarnation.send.una)) := by
    by_cases h1 : 0 < plan.text.val <;>
      by_cases h2 : (plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 <;>
      by_cases h3 : row.incarnation.send.max = row.incarnation.send.una <;>
      simp [h1, h2, h3, gt_iff_lt, UScalar.lt_equiv]
  rw [hka_eq]
  cases hka : decide (plan.seq.val < row.incarnation.send.next.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] <;>
    rw [hocc_eq] <;>
    cases hocc : (decide (0 < plan.text.val ∨ (plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
      decide (row.incarnation.send.max = row.incarnation.send.una)) <;>
    simp

end TcpEffect

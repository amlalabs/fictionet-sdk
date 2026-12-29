import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Lemmas.Emit.Plan.Source
import TcpLayer.Lemmas.PathRetry.PlanFacts

/-! # The text a plan carries fits the effective send MSS (`plan_text_fits`)

Every segment `output.Conn.plan` chooses carries at most `data_mss` octets of text
(RFC 9293 section 3.7.1, MUST-16: Eff.snd.MSS less the SACK option octets the segment
carries): new text and retransmissions take at most `data_mss` (or `data_mss_cold`, which is
`data_mss` whenever `COLD_TX` is set and at most SendMSS otherwise), the one octet
`plan_first` sends again into a closed window goes only when that bound is positive, a closed
window's probe and a keep-alive (`plan_ask`) carry no text, and the hot planner, which takes
`agreed.send_mss`, runs only with `COLD_TX` clear, where `data_mss` is `agreed.send_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopEmitPlanText

open TcpLayerSegmentOut (plan_again_fields)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The plan's text, when it has any, fits `data_mss` of the row. -/
def TextFits (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  0 < pl.text.val → ∃ dm, output.Conn.data_mss iR iM eR eM c = ok dm ∧ pl.text.val ≤ dm.val

export TcpLayerSegmentOut (data_mss_cold_le)
export TcpEffect (data_mss_hot data_mss_cold_eq)

theorem fits_of_le_dm (c : conn.Conn B E) (pl : output.Plan) (d : U64)
    (hd : output.Conn.data_mss iR iM eR eM c = ok d) (h : pl.text.val ≤ d.val) :
    TextFits iR iM eR eM c pl :=
  fun _ => ⟨d, hd, h⟩

theorem fits_of_zero (c : conn.Conn B E) (pl : output.Plan) (h : pl.text.val = 0) :
    TextFits iR iM eR eM c pl := by
  intro hp
  omega

/-- Text within `data_mss_cold` fits `data_mss`: with `COLD_TX` set the two are one, and
with it clear `data_mss` is SendMSS, which bounds `data_mss_cold`. -/
theorem fits_of_le_cold (c : conn.Conn B E) (pl : output.Plan) (m : U64)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m) (h : pl.text.val ≤ m.val) :
    TextFits iR iM eR eM c pl := by
  intro _
  by_cases h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨_, data_mss_hot iR iM eR eM c h0, Nat.le_trans h (data_mss_cold_le iR iM eR eM c m hm)⟩
  · exact ⟨m, by rw [data_mss_cold_eq iR iM eR eM c h0]; exact hm, h⟩

/-- Text within `next_mss`, which `data_mss_cold` bounds, fits `data_mss`. -/
theorem fits_of_le_next (c : conn.Conn B E) (pl : output.Plan) (m : U64)
    (hm : output.Conn.next_mss iR iM eR eM c = ok m) (h : pl.text.val ≤ m.val) :
    TextFits iR iM eR eM c pl := by
  obtain ⟨whole, cold, le, -⟩ := TcpLayerSegmentOut.next_mss_cut hm
  exact fits_of_le_cold iR iM eR eM c pl whole cold (h.trans le)

/-- Text within SendMSS fits `data_mss` while `COLD_TX` is clear. -/
theorem fits_of_hot (c : conn.Conn B E) (pl : output.Plan)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (h : pl.text.val ≤ c.incarnation.agreed.send_mss.val) :
    TextFits iR iM eR eM c pl :=
  fits_of_le_dm iR iM eR eM c pl _ (data_mss_hot iR iM eR eM c h0) h

/-- `plan_lost` takes at most `data_mss`. -/
theorem plan_lost_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h with
  | .planned (mss := d) (mss_ok := hd) (min_mss_ok := hi6) (text_ok := ht) (plan_ok := hp) .. =>
    have hi6v := TcpEffect.min64_val hi6
    have htv := TcpEffect.min64_val ht
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ d hd ?_
    rw [e2]; omega

/-- `plan_first` takes at most `data_mss`, and its one-octet probe needs it positive. -/
theorem plan_first_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
    simp only [TcpEffect.planFirstZeroWinProbe, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hd1 : 0 < d0.val := hc.2
    exact fits_of_le_dm iR iM eR eM c _ d0 hd0 (by show (1#u64 : U64).val ≤ d0.val; simp; omega)
  | .planned (mss := dm) (mss_ok := hdm) (min1_ok := ht0) (min2_ok := ht) (again_ok := hp) .. =>
    have ht0v := TcpEffect.min64_val ht0
    have htv := TcpEffect.min64_val ht
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ dm hdm ?_
    rw [e2]; omega

/-- **Every segment `plan` chooses carries at most `data_mss` octets of text.** -/
theorem plan_text_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : TextFits iR iM eR eM c pl :=
  match plan_text_source h with
  | .empty none_ => fits_of_zero iR iM eR eM c pl none_
  | .lost planned => plan_lost_fits iR iM eR eM c pl planned
  | .first _ planned => plan_first_fits iR iM eR eM c pl planned
  | .retry planned => TcpLayerPathRetryPlan.text_fits planned
  | .limited _ size le => fits_of_le_cold iR iM eR eM c pl _ size le
  | .hot clear le => fits_of_hot iR iM eR eM c pl clear le
  | .new _ size le => fits_of_le_next iR iM eR eM c pl _ size le

end plan

end TcpLayerTopEmitPlanText

import FictionetLayerTcp
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Inv.TopInv.OfFrame

/-! # A planned segment with text carries no SYN (`plan_text_no_syn`)

Every segment `output.Conn.plan` chooses with text has the SYN bit clear: the SYN and
SYN,ACK of `plan_syn` carry no text, and every planner that takes text sets ACK, PSH and
at most FIN (lib.rs and output.rs: `plan_syn` is the only planner that sets SYN). And a
plan with text comes only from a state with a four-tuple: the planners of CLOSED, LISTEN,
SYN-SENT, SYN-RECEIVED and TIME-WAIT send no text (`plan_text_has_four_tuple`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopEmitPlanText

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerSegmentFin (bit1_ack bit1_ack_psh)
open TcpLayerTopInv (HasFourTuple)

/-- The plan's text, when it has any, goes without the SYN bit. -/
def NoSynText (pl : output.Plan) : Prop :=
  0 < pl.text.val → pl.flags.val.testBit 1 = false

theorem noSyn_of_zero (pl : output.Plan) (h : pl.text.val = 0) : NoSynText pl := by
  intro hp
  omega

theorem noSyn_of_bit (pl : output.Plan) (h : pl.flags.val.testBit 1 = false) : NoSynText pl :=
  fun _ => h

theorem bit1_or_fin (f : U8) (h : f.val.testBit 1 = false) :
    (f ||| arrive.FIN).val.testBit 1 = false := by
  rw [UScalar.val_or, Nat.testBit_or, h]
  simp [arrive.FIN_eq]
  decide

theorem bit1_base (t : U64) :
    (if t > 0#u64 then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 1 = false := by
  split
  · exact bit1_ack_psh
  · exact bit1_ack

theorem bit1_with_fin (f : U8) (fg : Bool) (h : f.val.testBit 1 = false) :
    (if fg then f ||| arrive.FIN else f).val.testBit 1 = false := by
  cases fg
  · exact h
  · exact bit1_or_fin f h

theorem bit1_base_cond (b : Bool) :
    (if b then arrive.ACK ||| arrive.PSH else arrive.ACK).val.testBit 1 = false := by
  cases b
  · exact bit1_ack
  · exact bit1_ack_psh

theorem bit1_new_text (u t : U64) (fg : Bool) :
    (TcpEffect.planNewTextFlags u t fg).val.testBit 1 = false := by
  unfold TcpEffect.planNewTextFlags
  exact bit1_with_fin _ fg (bit1_base_cond _)

theorem bit1_new_tx (u t : U64) (fg : Bool) :
    (TcpEffect.planNewTxFlags u t fg).val.testBit 1 = false := by
  unfold TcpEffect.planNewTxFlags
  exact bit1_with_fin _ fg (bit1_base_cond _)

theorem bit1_again {B E : Type} (c : conn.Conn B E) (start t : U64) (fg : Bool) :
    (TcpEffect.planAgainFlags c start t fg).val.testBit 1 = false := by
  unfold TcpEffect.planAgainFlags TcpEffect.planAgainBaseFlags
  cases fg
  · dsimp only
    split
    · exact bit1_ack_psh
    · exact bit1_ack
  · dsimp only
    split
    · exact bit1_or_fin _ bit1_ack_psh
    · exact bit1_or_fin _ bit1_ack

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `plan_again` sets ACK, PSH with text, and FIN at most. -/
theorem plan_again_no_syn (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) :
    pl.flags.val.testBit 1 = false := by
  match (TcpEffect.plan_again_effect iR iM eR eM c start text pl).mp h with
  | .not_sent .. => exact bit1_again c start text false
  | .sent .. => exact bit1_again c start text _

theorem plan_ack_no_syn (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : NoSynText pl := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact noSyn_of_zero _ rfl

theorem plan_syn_no_syn (c : conn.Conn B E) (f : U8) (pl : output.Plan)
    (h : output.Conn.plan_syn iR iM eR eM c f = ok (some pl)) : NoSynText pl := by
  cases (TcpEffect.plan_syn_effect iR iM eR eM c f _).mp h with
  | syn _ => exact noSyn_of_zero _ rfl
  | ack _ ack => exact plan_ack_no_syn iR iM eR eM c pl ack

theorem plan_lost_no_syn (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : NoSynText pl := by
  match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h with
  | .planned (plan_ok := hp) .. => exact noSyn_of_bit _ (plan_again_no_syn iR iM eR eM _ _ _ _ hp)

theorem plan_first_no_syn (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : NoSynText pl := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe .. => exact noSyn_of_bit _ bit1_ack_psh
  | .planned (again_ok := hp) .. => exact noSyn_of_bit _ (plan_again_no_syn iR iM eR eM _ _ _ _ hp)

theorem plan_limited_transmit_no_syn (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) : NoSynText pl := by
  match (TcpEffect.plan_limited_transmit_effect iR iM eR eM c u (some pl)).mp h with
  | .planned .. =>
    exact noSyn_of_bit _ (by dsimp only; split <;> [exact bit1_ack_psh; exact bit1_ack])

theorem plan_ecn_hold_no_syn (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : NoSynText pl := by
  have tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → NoSynText pl := by
    intro out ht heq
    match ht with
    | .bare_fin .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_zero _ rfl
    | .ask (ask_ok := hk) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_zero _ (by rw [(TcpEffect.plan_ask_some iR iM eR eM hk).2.2.1]; rfl)
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_no_syn iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .data .. => exact noSyn_of_bit _ (bit1_with_fin _ _ bit1_ack_psh)
  | .zero_text (tail_run := ht) .. => exact tail ht rfl
  | .no_room (tail_run := ht) .. => exact tail ht rfl

theorem plan_new_tx_no_syn (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hs : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) : NoSynText pl := by
  have handle_tail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → NoSynText pl := by
    intro mss tsRoom epHolds out htail heq
    match htail with
    | .persist_text .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_bit _ bit1_ack_psh
    | .ask (ask_ok := hk) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_zero _ (by rw [(TcpEffect.plan_ask_some iR iM eR eM hk).2.2.1]; rfl)
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_no_syn iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  have handle_tx : ∀ {out : output.Planned},
      TcpEffect.PlanNewTxRun iR iM eR eM c u counted out →
      out = .Segment pl → NoSynText pl := by
    intro out hrun heq
    match hrun with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [heq] at hecn
      exact plan_ecn_hold_no_syn iR iM eR eM c u pl hecn
    | .send .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_bit _ (bit1_new_tx _ _ _)
    | .zero_text (tail_run := htail) .. => exact handle_tail htail heq
    | .held_by_ep (tail_run := htail) .. => exact handle_tail htail heq
  exact handle_tx ((TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp hs) rfl

theorem plan_new_text_no_syn (c : conn.Conn B E) (u t : U64) (pl : output.Plan)
    (hs : output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl)) : NoSynText pl := by
  have handle_text : ∀ {out : output.Planned},
      TcpEffect.PlanNewTextRun iR iM eR eM c u t out →
      out = .Segment pl → NoSynText pl := by
    intro out hrun heq
    match hrun with
    | .segment .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_bit _ (bit1_new_text _ _ _)
    | .persist .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_bit _ bit1_ack_psh
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact noSyn_of_zero _ rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_no_syn iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  exact handle_text ((TcpEffect.plan_new_text_effect iR iM eR eM c u t (.Segment pl)).mp hs) rfl

theorem plan_no_resend_no_syn (c : conn.Conn B E) (pl : output.Plan)
    (hs : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) : NoSynText pl := by
  have handle_cold : ∀ (u : U64),
      output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl) → NoSynText pl := by
    intro u hs
    match (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp hs with
    | .awaits_ack (ack_ok := ack) .. => exact plan_ack_no_syn iR iM eR eM c pl ack
    | .limited_transmit (lt_ok := hlimited) .. =>
      exact plan_limited_transmit_no_syn iR iM eR eM c u pl hlimited
    | .initial (initial_ok := hinit) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp hinit with
      | .cold_tx (tx_ok := htx) .. => exact plan_new_tx_no_syn iR iM eR eM c u true pl htx
      | .hot_pos (text_ok := htext) .. => exact plan_new_text_no_syn iR iM eR eM c u _ pl htext
      | .hot_zero (text_ok := htext) .. => exact plan_new_text_no_syn iR iM eR eM c u _ pl htext
    | .tx (tx_ok := htx) .. => exact plan_new_tx_no_syn iR iM eR eM c u false pl htx
  match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp hs with
  | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
    have := TcpEffect.segment_or_nothing_segment.mp hseg; subst this
    exact plan_ack_no_syn iR iM eR eM _ _ ho
  | .cold (unsent := u) (cold_ok := hcold) .. => exact handle_cold u hcold
  | .warm_zero (text_ok := htext) .. => exact plan_new_text_no_syn iR iM eR eM c _ _ pl htext
  | .warm_pos (text_ok := htext) .. => exact plan_new_text_no_syn iR iM eR eM c _ _ pl htext

/-- **Every segment `plan` chooses with text has the SYN bit clear.** -/
theorem plan_text_no_syn (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    0 < pl.text.val → pl.flags.val.testBit 1 = false := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → NoSynText pl := by
    intro hs
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact plan_syn_no_syn iR iM eR eM c _ _ planned
    | pathRetry _ _ _ retry _ =>
      obtain ⟨_, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure retry
      cases payload with
      | @data fin raw _ again planned =>
        have rawBit := plan_again_no_syn iR iM eR eM c _ _ raw again
        subst planned
        apply noSyn_of_bit
        cases fin with
        | some => exact rawBit
        | none =>
          change ((raw.flags &&& ~~~ arrive.FIN).val.testBit 1) = false
          rw [UScalar.val_and, Nat.testBit_and, rawBit, Bool.false_and]
      | fin _ _ _ empty _ _ _ _ => exact noSyn_of_zero _ (by rw [empty]; rfl)
    | pathRetryAck _ _ _ _ _ ack => exact plan_ack_no_syn iR iM eR eM c _ ack
    | fresh _ _ _ hs => exact plan_no_resend_no_syn iR iM eR eM c pl hs
    | owed _ _ hs =>
      match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp hs with
      | .none (new_ok := hnew) .. => exact plan_no_resend_no_syn iR iM eR eM c pl hnew
      | .direct (resend_some := ho) .. =>
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
        | .lost (lost_ok := hlost) .. => exact plan_lost_no_syn iR iM eR eM c _ hlost
        | .first (first_ok := hfirst) .. => exact plan_first_no_syn iR iM eR eM c _ hfirst
      | .held_ack (ack_some := ho1) .. => exact plan_ack_no_syn iR iM eR eM _ _ ho1
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → NoSynText pl := by
    intro hs
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact plan_syn_no_syn iR iM eR eM c _ _ planned
    | fin _ _ _ => exact noSyn_of_zero _ rfl
    | ack _ _ ack seg =>
      have := son _ seg; subst this
      exact plan_ack_no_syn iR iM eR eM c pl ack
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg =>
    have := son _ seg; subst this
    exact plan_ack_no_syn iR iM eR eM c pl ack
  | syn _ planned seg =>
    have := son _ seg; subst this
    exact plan_syn_no_syn iR iM eR eM c _ _ planned
  | synReceived _ run => exact syn_rcvd run
  | opened _ run => exact opn run

/-- **A segment `plan` chooses with text comes from a state with a four-tuple**: CLOSED,
LISTEN, SYN-SENT, SYN-RECEIVED and TIME-WAIT plan no text. -/
theorem plan_text_has_four_tuple (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) (positive : 0 < pl.text.val) :
    HasFourTuple c.incarnation.state := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have ackZero : ∀ {c1 : conn.Conn B E}, output.Conn.plan_ack iR iM eR eM c1 = ok (some pl) →
      HasFourTuple c.incarnation.state := by
    intro c1 ack
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ack
    exact absurd positive (Nat.lt_irrefl 0)
  have synZero : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) →
      HasFourTuple c.incarnation.state := by
    intro f hs
    cases (TcpEffect.plan_syn_effect iR iM eR eM c f _).mp hs with
    | syn _ => exact absurd positive (Nat.lt_irrefl 0)
    | ack _ ack => exact ackZero ack
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg =>
    have := son _ seg; subst this
    exact ackZero ack
  | syn _ planned seg =>
    have := son _ seg; subst this
    exact synZero _ planned
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp run with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact synZero _ planned
    | fin _ _ _ => exact absurd positive (Nat.lt_irrefl 0)
    | ack _ _ ack seg =>
      have := son _ seg; subst this
      exact ackZero ack
  | opened state _ =>
    rcases state with e | e | e | e | e | e <;> rw [e] <;> trivial

end plan

end TcpLayerTopEmitPlanText

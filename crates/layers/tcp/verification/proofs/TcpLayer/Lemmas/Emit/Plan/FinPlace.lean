import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanPathRetry
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Lemmas.Emit.Plan.Window
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan

/-! # Row emit: a planned FIN has a place in the send window

The FIN takes the sequence number after the segment's text (RFC 9293 section
3.4), and "The range of new sequence numbers that may be emitted by a TCP
implementation lies between SND.NXT and SND.UNA + SND.WND - 1" (section 4).
`plan_fin_place`: every segment `output.Conn.plan` plans with a FIN has that
number in the peer's window (`FinRoom`), or at SND.UNA, where it probes a zero window
(section 3.8.6.1). New FINs go through `fin_goes`, FINs sent again through
`plan_again` and the path repair; each checks the place (`finFits`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopEmitPlanWindow (PlanInWindow plan_window)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopEmitPlanFinPlace

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The sequence number after the plan's text has a place in the window (`FinRoom`). -/
def FinPlace (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  TcpEffect.FinRoom c.incarnation.send (pl.seq.val + pl.text.val)

/-- The FIN bit of the plan has a place. -/
def FinPlaced (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.flags.val.testBit 0 = true → FinPlace c pl

theorem placed_of_bit0 {c : conn.Conn B E} {pl : output.Plan}
    (clear : pl.flags.val.testBit 0 = false) : FinPlaced c pl := by
  intro set
  rw [clear] at set
  cases set

theorem ack_clear : (arrive.ACK : U8).val.testBit 0 = false := by rw [arrive.ACK_eq]; decide
theorem ackPsh_clear : (arrive.ACK ||| arrive.PSH : U8).val.testBit 0 = false := by
  rw [arrive.ACK_eq, arrive.PSH_eq]; decide
theorem syn_clear : (arrive.SYN : U8).val.testBit 0 = false := by rw [arrive.SYN_eq]; decide
theorem synAck_clear : (arrive.SYN ||| arrive.ACK : U8).val.testBit 0 = false := by
  rw [arrive.SYN_eq, arrive.ACK_eq]; decide

/-- A cleared FIN bit is clear. -/
theorem bit0_without_fin (f : U8) : (f &&& ~~~ arrive.FIN).val.testBit 0 = false := by
  rw [arrive.FIN_eq]
  simp [UScalar.val_and]

theorem placed_ack {c : conn.Conn B E} {pl : output.Plan}
    (run : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : FinPlaced c pl := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ run
  exact placed_of_bit0 ack_clear

/-- `plan_ask` plans an empty ACK (a closed window's probe or a keep-alive): no FIN. -/
theorem placed_ask {c : conn.Conn B E} {pl : output.Plan}
    (run : output.Conn.plan_ask iR iM eR eM c = ok (some pl)) : FinPlaced c pl := by
  obtain ⟨-, -, -, flags⟩ := TcpEffect.plan_ask_some iR iM eR eM run
  exact placed_of_bit0 (by rw [flags]; exact ack_clear)

theorem placed_syn {c : conn.Conn B E} {flags : U8} {pl : output.Plan}
    (clear : flags.val.testBit 0 = false)
    (run : output.Conn.plan_syn iR iM eR eM c flags = ok (some pl)) : FinPlaced c pl := by
  cases (TcpEffect.plan_syn_effect iR iM eR eM c flags _).mp run with
  | syn _ => exact placed_of_bit0 clear
  | ack _ ack => exact placed_ack iR iM eR eM ack

/-- What is left of the last window has a place for a FIN sent before that fits. -/
theorem finRoom_of_fits {c : conn.Conn B E} {at_ finAt : U64}
    (sent : c.incarnation.send.fin = .Sent finAt) (fits : TcpEffect.finFits c at_ = true) :
    TcpEffect.FinRoom c.incarnation.send at_.val :=
  (TcpEffect.finFits_place fits).imp_right fun same => .inr ⟨same, finAt, sent⟩

/-- A FIN sent again goes only where it fits. -/
theorem placed_again {c : conn.Conn B E} {start text : U64} {pl : output.Plan}
    (run : output.Conn.plan_again iR iM eR eM c start text = ok pl) : FinPlaced c pl := by
  have base : (TcpEffect.planAgainBaseFlags c start text).val.testBit 0 = false := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · exact ackPsh_clear
    · exact ack_clear
  match (TcpEffect.plan_again_effect iR iM eR eM c start text pl).mp run with
  | .not_sent .. => exact placed_of_bit0 base
  | .sent (finAt := finAt) (endSeq := endSeq) (is_sent := sent) (end_ok := end_ok) =>
    cases goes : decide (endSeq = finAt) && TcpEffect.finFits c finAt with
    | false => exact placed_of_bit0 base
    | true =>
      intro _
      obtain ⟨same, fits⟩ := Bool.and_eq_true_iff.mp goes
      have place := finRoom_of_fits sent fits
      have sum := TcpLayerScoreboard.add_ok _ _ _ end_ok
      rw [← of_decide_eq_true same, sum] at place
      exact place

/-- The send window ends below 2^64, and SND.UNA lies below the last number. -/
structure Below (c : conn.Conn B E) : Prop where
  window : c.incarnation.send.una.val + c.incarnation.send.window.val ≤ U64.max
  una : c.incarnation.send.una.val < U64.max

/-- A plan that lies in the send window, or is a probe, ends below 2^64. -/
theorem ends_below {c : conn.Conn B E} {pl : output.Plan} (below : Below c)
    (window : PlanInWindow c pl) : pl.seq.val + pl.text.val ≤ U64.max := by
  have := below.window
  have := below.una
  have small : pl.seq.val ≤ U64.max := by scalar_tac
  have edge : c.incarnation.send.edge.val ≤ U64.max := by scalar_tac
  unfold PlanInWindow TcpEffect.openWindow at window
  split at window <;> rcases window with zero | inside | ⟨one, atUna⟩ <;> omega

/-- A FIN that `fin_goes` lets go has its place after the text. -/
theorem place_of_goes {c : conn.Conn B E} {text unsent : U64} {flags : U8}
    (goes : output.Conn.fin_goes iR iM eR eM c text unsent = ok true)
    (ends : c.incarnation.send.next.val + text.val ≤ U64.max) :
    FinPlace c { seq := c.incarnation.send.next, text := text, flags := flags } := by
  have place := (TcpEffect.fin_goes_place iR iM eR eM goes).2
  rw [Library.u64_saturating_add_val, Nat.min_eq_right ends] at place
  exact place

theorem placed_ecn_hold {c : conn.Conn B E} {u : U64} {pl : output.Plan}
    (ends : pl.seq.val + pl.text.val ≤ U64.max)
    (run : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : FinPlaced c pl := by
  have tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → FinPlaced c pl := by
    intro out run same
    match run with
    | .bare_fin (fin_ok := goes) (send_fin := sent) =>
      obtain rfl := output.Planned.Segment.inj same
      rw [(Bool.and_eq_true_iff.mp sent).2] at goes
      exact fun _ => place_of_goes iR iM eR eM goes ends
    | .ask (ask_ok := ask) .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_ask iR iM eR eM ask
    | .ack (ack_ok := ack) .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_ack iR iM eR eM ack
    | .no_ack .. => exact absurd same TcpEffect.held_or_nothing_ne_segment
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp run with
  | .data (fg := fg) (fin_ok := goes) .. =>
    cases sent : TcpEffect.finAlreadySent c.incarnation.send.fin && fg with
    | false => exact placed_of_bit0 (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ackPsh_clear)
    | true =>
      rw [(Bool.and_eq_true_iff.mp sent).2] at goes
      exact fun _ => place_of_goes iR iM eR eM goes ends
  | .zero_text (tail_run := run) .. => exact tail run rfl
  | .no_room (tail_run := run) .. => exact tail run rfl

theorem placed_new_tx {c : conn.Conn B E} {u : U64} {counted : Bool} {pl : output.Plan}
    (ends : pl.seq.val + pl.text.val ≤ U64.max)
    (run : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) : FinPlaced c pl := by
  have tail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out → out = .Segment pl →
      FinPlaced c pl := by
    intro mss tsRoom epHolds out run same
    match run with
    | .persist_text .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_of_bit0 ackPsh_clear
    | .ask (ask_ok := ask) .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_ask iR iM eR eM ask
    | .ack (ack_ok := ack) .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_ack iR iM eR eM ack
    | .no_ack .. => exact absurd same TcpEffect.held_or_nothing_ne_segment
  match (TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp run with
  | .ecn_hold (ecn_ok := run) .. => exact placed_ecn_hold iR iM eR eM ends run
  | .send (text := text) (fin := fin) (fin_ok := goes) .. =>
    cases fin with
    | true => exact fun _ => place_of_goes iR iM eR eM goes ends
    | false =>
      refine placed_of_bit0 ?_
      unfold TcpEffect.planNewTxFlags
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact ackPsh_clear
      · exact ack_clear
  | .zero_text (tail_run := run) .. => exact tail run rfl
  | .held_by_ep (tail_run := run) .. => exact tail run rfl

theorem placed_new_text {c : conn.Conn B E} {u text : U64} {pl : output.Plan}
    (ends : pl.seq.val + pl.text.val ≤ U64.max)
    (run : output.Conn.plan_new_text iR iM eR eM c u text = ok (.Segment pl)) : FinPlaced c pl := by
  have go : ∀ {out : output.Planned},
      TcpEffect.PlanNewTextRun iR iM eR eM c u text out → out = .Segment pl → FinPlaced c pl := by
    intro out run same
    match run with
    | .segment (fg := fg) (fin_ok := goes) .. =>
      obtain rfl := output.Planned.Segment.inj same
      cases fg with
      | true => exact fun _ => place_of_goes iR iM eR eM goes ends
      | false =>
        refine placed_of_bit0 ?_
        unfold TcpEffect.planNewTextFlags
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · exact ackPsh_clear
        · exact ack_clear
    | .persist .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_of_bit0 ackPsh_clear
    | .keep_alive .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_of_bit0 ack_clear
    | .ack (ack_ok := ack) .. =>
      obtain rfl := output.Planned.Segment.inj same
      exact placed_ack iR iM eR eM ack
    | .no_ack .. => exact absurd same TcpEffect.held_or_nothing_ne_segment
  exact go ((TcpEffect.plan_new_text_effect iR iM eR eM c u text (.Segment pl)).mp run) rfl

theorem placed_new {c : conn.Conn B E} {pl : output.Plan}
    (ends : pl.seq.val + pl.text.val ≤ U64.max)
    (run : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) : FinPlaced c pl := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp run with
  | .ack_only (ack_ok := ack) (seg_ok := seg) .. =>
    obtain rfl := TcpEffect.segment_or_nothing_segment.mp seg
    exact placed_ack iR iM eR eM ack
  | .cold (unsent := u) (cold_ok := cold) .. =>
    match (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp cold with
    | .awaits_ack (ack_ok := ack) .. => exact placed_ack iR iM eR eM ack
    | .limited_transmit (lt_ok := limited) .. =>
      refine placed_of_bit0 ?_
      generalize same : some pl = out at limited
      cases (TcpEffect.plan_limited_transmit_effect iR iM eR eM c u out).mp limited <;> cases same
      dsimp only
      split
      · exact ackPsh_clear
      · exact ack_clear
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact placed_new_tx iR iM eR eM ends tx
      | .hot_pos (text_ok := text) .. => exact placed_new_text iR iM eR eM ends text
      | .hot_zero (text_ok := text) .. => exact placed_new_text iR iM eR eM ends text
    | .tx (tx_ok := tx) .. => exact placed_new_tx iR iM eR eM ends tx
  | .warm_zero (text_ok := text) .. => exact placed_new_text iR iM eR eM ends text
  | .warm_pos (text_ok := text) .. => exact placed_new_text iR iM eR eM ends text

/-- A path repair sends the FIN only below its edge, which the window bounds. -/
theorem placed_path_retry {c : conn.Conn B E} {pl : output.Plan}
    (run : output.Conn.plan_path_retry iR iM eR eM c = ok (some pl)) : FinPlaced c pl := by
  have candidate : ∀ {allowed edge edge1 : U64} {fin : Option U64} {at_ : U64},
      seq.min64 c.incarnation.send.window c.incarnation.congestion.cwnd = ok allowed →
      seq.min64 (core.num.U64.saturating_add c.incarnation.send.una allowed)
        c.incarnation.send.next = ok edge →
      TcpEffect.PlanPathRetryEdge c edge edge1 →
      TcpEffect.PathRetryFin eR eM c edge1 fin → fin = some at_ →
      at_.val < c.incarnation.send.una.val + c.incarnation.send.window.val := by
    intro allowed edge edge1 fin at_ hallowed hedge clamp found is
    have allowedVal := TcpEffect.min64_val hallowed
    have edgeVal := TcpEffect.min64_val hedge
    rw [Library.u64_saturating_add_val] at edgeVal
    have clamped : edge1.val ≤ edge.val := by
      cases clamp with
      | none_rec _ => exact le_refl _
      | timeout_rec _ _ clamp =>
        rw [TcpEffect.min64_val clamp]
        exact Nat.min_le_left _ _
    have before : at_.val < edge1.val := by
      subst is
      cases found with
      | hole _ _ _ _ inside => exact inside
    omega
  generalize same : some pl = out at run
  match (TcpEffect.plan_path_retry_effect iR iM eR eM c out).mp run with
  | .no_hole (fin := fin) (allowed_ok := allowed) (edge_ok := edge) (edge1_ok := clamp)
      (fin_ok := found) (fin_plan := plan) .. =>
    subst same
    cases fin with
    | none => cases plan
    | some at_ =>
      have inside := candidate allowed edge clamp found rfl
      have shape : pl = { seq := at_, text := 0#u64, flags := arrive.ACK ||| arrive.FIN } := by
        unfold TcpEffect.pathRetryFinOnly at plan
        dsimp only at plan
        split at plan
        · split at plan
          · cases plan
          · exact (Option.some.inj plan).symm
        · exact (Option.some.inj plan).symm
      subst shape
      exact fun _ => .inl (by simpa using inside)
  | .planned (fin := fin) (plan := plan) (plan_ok := again) .. =>
    obtain rfl := Option.some.inj same
    cases fin with
    | none => exact placed_of_bit0 (bit0_without_fin _)
    | some at_ => exact placed_again iR iM eR eM again
  | .ecn_hold .. | .fast_recovery .. | .post_rto_skip ..
  | .zero_text .. => cases same

/-- **Every planned FIN has its place in the send window.** In SYN-RECEIVED our SYN is not
acknowledged (`unacked`), so the first FIN is past SND.UNA. -/
theorem plan_fin_place {c : conn.Conn B E} {pl : output.Plan} (below : Below c)
    (unacked : c.incarnation.state = .SynReceived → c.incarnation.send.una = c.incarnation.send.iss)
    (ordered : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (run : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : FinPlaced c pl := by
  have ends := ends_below below (plan_window iR iM eR eM c pl run ordered)
  have taken : ∀ {o : Option output.Plan}, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    TcpEffect.segment_or_nothing_segment.mp
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp run with
  | ack _ ack seg =>
    obtain rfl := taken seg
    exact placed_ack iR iM eR eM ack
  | syn _ syn seg =>
    obtain rfl := taken seg
    exact placed_syn iR iM eR eM syn_clear syn
  | synReceived state run =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp run with
    | syn _ syn seg =>
      obtain rfl := taken seg
      exact placed_syn iR iM eR eM synAck_clear syn
    | fin past _ _ fits =>
      rcases TcpEffect.finFits_place fits with inside | same
      · exact fun _ => .inl inside
      · exact absurd ((UScalar.eq_of_val_eq same).trans (unacked state)) past
    | ack _ _ ack seg =>
      obtain rfl := taken seg
      exact placed_ack iR iM eR eM ack
  | opened _ run =>
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp run with
    | syn _ syn seg =>
      obtain rfl := taken seg
      exact placed_syn iR iM eR eM synAck_clear syn
    | pathRetry _ _ _ retry _ => exact placed_path_retry iR iM eR eM retry
    | pathRetryAck _ _ _ _ _ ack => exact placed_ack iR iM eR eM ack
    | fresh _ _ _ run => exact placed_new iR iM eR eM ends run
    | owed _ _ run =>
      match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp run with
      | .none (new_ok := run) .. => exact placed_new iR iM eR eM ends run
      | .direct (resend_some := run) .. =>
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp run with
        | .lost (lost_ok := run) .. =>
          generalize same : some pl = out at run
          match (TcpEffect.plan_lost_effect iR iM eR eM c out).mp run with
          | .planned (plan_ok := again) .. =>
            obtain rfl := Option.some.inj same
            exact placed_again iR iM eR eM again
          | .no_hole .. | .blocked .. => cases same
        | .first (first_ok := run) .. =>
          generalize same : some pl = out at run
          match (TcpEffect.plan_first_effect iR iM eR eM c out).mp run with
          | .probe .. =>
            obtain rfl := Option.some.inj same
            exact placed_of_bit0 ackPsh_clear
          | .planned (again_ok := again) .. =>
            obtain rfl := Option.some.inj same
            exact placed_again iR iM eR eM again
          | .dropped .. => cases same
      | .held_ack (ack_some := ack) .. => exact placed_ack iR iM eR eM ack

#print axioms plan_fin_place

end TcpLayerTopEmitPlanFinPlace

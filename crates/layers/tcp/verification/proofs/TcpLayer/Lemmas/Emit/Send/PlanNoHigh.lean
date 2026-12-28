import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the planner sets no URG, ECE or CWR bit

Every planner of `output.Conn.plan` (output.rs) builds its flags from FIN, SYN, PSH and ACK, so
bits 5 to 7 of a prepared plan are clear: `output.Conn.outgoing` adds URG, ECE and CWR on the
wire. `plan_noHigh` walks the planner; `high_bits` carries it to the plan of the emit context. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendPlanNoHigh

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The planner sets no URG, ECE or CWR bit -/

/-- The plan's flags fit in the five low bits (FIN, SYN, RST, PSH, ACK). -/
def NoHigh (pl : output.Plan) : Prop := pl.flags.val < 32

theorem lt32_or {a b : U8} (ha : a.val < 32) (hb : b.val < 32) : (a ||| b).val < 32 := by
  rw [UScalar.val_or]
  exact Nat.or_lt_two_pow (n := 5) ha hb

theorem ack_lt : arrive.ACK.val < 32 := by rewrite [arrive.ACK_eq]; decide
theorem psh_lt : arrive.PSH.val < 32 := by rewrite [arrive.PSH_eq]; decide
theorem fin_lt : arrive.FIN.val < 32 := by rewrite [arrive.FIN_eq]; decide
theorem syn_lt : arrive.SYN.val < 32 := by rewrite [arrive.SYN_eq]; decide
theorem ackPsh_lt : (arrive.ACK ||| arrive.PSH).val < 32 := lt32_or ack_lt psh_lt

macro "nh_close" : tactic => `(tactic| first
  | exact ack_lt | exact ackPsh_lt | exact lt32_or ack_lt fin_lt | exact lt32_or ackPsh_lt fin_lt
  | exact lt32_or fin_lt ack_lt | exact lt32_or (lt32_or ack_lt fin_lt) psh_lt)

theorem nh_sel {text : U64} {fl : U8}
    (hfl : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = (ok fl : Result U8)) :
    fl.val < 32 := by
  split at hfl
  · rw [← ok_inj hfl]; exact ackPsh_lt
  · rw [← ok_inj hfl]; exact ack_lt

theorem planAck_nh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) : NoHigh p := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ack_lt

theorem planSyn_nh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan) (hlt : fl.val < 32)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) : NoHigh p := by
  cases (TcpEffect.plan_syn_effect bR bM eR eM c fl _).mp h with
  | syn _ => exact hlt
  | ack _ ack => exact planAck_nh bR bM eR eM c p ack

theorem nh_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : NoHigh p := by
  have hbase : (TcpEffect.planAgainBaseFlags c start text).val < 32 := by
    unfold TcpEffect.planAgainBaseFlags
    split
    · exact ackPsh_lt
    · exact ack_lt
  cases (TcpEffect.plan_again_effect bR bM eR eM c start text _).mp h with
  | not_sent _ _ => exact hbase
  | sent _ _ =>
    unfold NoHigh TcpEffect.planAgainFlags
    dsimp only
    split
    · exact hbase
    · exact lt32_or hbase fin_lt

/-- A path-MTU repair keeps the flags `plan_again` gives (less FIN), or is ACK|FIN alone. -/
theorem nh_path_retry {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_path_retry bR bM eR eM c = ok (some p)) : NoHigh p := by
  obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure h
  cases payload with
  | data _ again result =>
    have hraw := nh_again bR bM eR eM c _ _ _ again
    subst result
    unfold NoHigh TcpEffect.pathRetryDataPlan
    split
    · show (_ &&& _ : U8).val < 32
      rw [UScalar.val_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left hraw
    · exact hraw
  | fin _ _ _ _ flags _ _ _ =>
    unfold NoHigh
    rw [flags]
    exact lt32_or ack_lt fin_lt

theorem nh_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : NoHigh p := by
  have go : ∀ o, TcpEffect.PlanLimitedTransmitRun bR bM eR eM c u o → o = some p → NoHigh p := by
    intro o run heq
    match run with
    | .no_credit .. | .skipped .. | .blocked .. => cases heq
    | .planned .. =>
      have e := Option.some.inj heq; subst e
      unfold NoHigh
      dsimp only
      split
      · exact ackPsh_lt
      · exact ack_lt
  exact go _ ((TcpEffect.plan_limited_transmit_effect bR bM eR eM c u _).mp h) rfl

/-- The tail every new-data planner falls back to: the FIN alone, the keep-alive or `plan_ack`. -/
theorem nh_quiet_tail {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (u : U64) (s : conn.Sending) (pl : output.Plan)
    (h : (do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (s.max = s.una)) && (¬ c.incarnation.ack_owed) then do
            let i ← s.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c1
            match o with
            | none =>
              if u > 0#u64 then ok output.Planned.Held
              else do
                let waits ← output.Conn.fin_unsent bR bM eR eM c1
                if waits then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) : NoHigh pl := by
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    nh_close
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => rw [TcpEffect.held_or_nothing_eq] at h; exact absurd (ok_inj h) TcpEffect.held_or_nothing_ne_segment
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAck_nh bR bM eR eM c1 _ ho

theorem nh_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : NoHigh pl := by
  have go : ∀ out, TcpEffect.PlanNewTextRun bR bM eR eM c u text out → out = .Segment pl → NoHigh pl := by
    intro out run heq
    match run with
    | .segment (fg := fg) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hbase : (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val < 32 := by
        split
        · exact ackPsh_lt
        · exact ack_lt
      unfold NoHigh TcpEffect.planNewTextFlags
      dsimp only
      cases fg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hbase
      · simp only [↓reduceIte]
        exact lt32_or hbase fin_lt
    | .persist .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact ackPsh_lt
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact ack_lt
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact planAck_nh bR bM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  exact go _ ((TcpEffect.plan_new_text_effect bR bM eR eM c u text _).mp h) rfl

theorem nh_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : NoHigh pl := by
  have htail :
      (do
        let b ← output.Conn.fin_goes bR bM eR eM c 0#u64 u
        if TcpLayerTopTimersPlan.finSent c && b then do
          let i2 ← lift (arrive.ACK ||| arrive.FIN)
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 0#u64, flags := i2 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
            let i2 ← c.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i2, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c
            match o with
            | none =>
              if u > 0#u64 then ok output.Planned.Held
              else do
                let waits ← output.Conn.fin_unsent bR bM eR eM c
                if waits then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      NoHigh pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      nh_close
    · exact nh_quiet_tail bR bM eR eM c c u c.incarnation.send pl ht
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact lt32_or ackPsh_lt fin_lt
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ackPsh_lt
    · exact htail h
  · exact htail h

theorem nh_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : NoHigh pl := by
  have tail_nh : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail bR bM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → NoHigh pl := by
    intro mss tsRoom epHolds out tail heq
    match tail with
    | .persist_probe .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact ackPsh_lt
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact ack_lt
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact planAck_nh bR bM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  have go : ∀ out, TcpEffect.PlanNewTxRun bR bM eR eM c u counted out →
      out = .Segment pl → NoHigh pl := by
    intro out run heq
    match run with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [heq] at hecn
      exact nh_ecn_hold bR bM eR eM c u pl hecn
    | .send (text := text) (fin := fin) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hbase : (if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK).val < 32 := by
        split
        · exact ackPsh_lt
        · exact ack_lt
      unfold NoHigh TcpEffect.planNewTxFlags
      dsimp only
      cases fin
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact hbase
      · simp only [↓reduceIte]
        exact lt32_or hbase fin_lt
    | .zero_text (tail_run := htail) .. => exact tail_nh htail heq
    | .held_by_ep (tail_run := htail) .. => exact tail_nh htail heq
  exact go _ ((TcpEffect.plan_new_tx_effect bR bM eR eM c u counted _).mp h) rfl

theorem nh_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : NoHigh pl := by
  have go : ∀ out, TcpEffect.PlanNewColdRun bR bM eR eM c u out →
      out = .Segment pl → NoHigh pl := by
    intro out run heq
    match run with
    | .limited_transmit (lt_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact nh_limited_transmit bR bM eR eM c u _ ho
    | .initial (initial_ok := hi) .. =>
      rw [heq] at hi
      have goInit : ∀ out0, TcpEffect.PlanNewInitialRun bR bM eR eM c u out0 →
          out0 = .Segment pl → NoHigh pl := by
        intro out0 r0 heq0
        match r0 with
        | .cold_tx (tx_ok := htx) .. =>
          rw [heq0] at htx
          exact nh_new_tx bR bM eR eM c u true pl htx
        | .hot_pos (text := text) (text_ok := htxt) .. =>
          rw [heq0] at htxt
          exact nh_new_text bR bM eR eM c u text pl htxt
        | .hot_zero (text_ok := htxt) .. =>
          rw [heq0] at htxt
          exact nh_new_text bR bM eR eM c u 0#u64 pl htxt
      exact goInit _ ((TcpEffect.plan_new_initial_effect bR bM eR eM c u _).mp hi) rfl
    | .tx (tx_ok := htx) .. =>
      rw [heq] at htx
      exact nh_new_tx bR bM eR eM c u false pl htx
  exact go _ ((TcpEffect.plan_new_cold_effect bR bM eR eM c u _).mp h) rfl

theorem nh_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_no_resend bR bM eR eM c = ok (.Segment pl)) : NoHigh pl := by
  have go : ∀ out, TcpEffect.PlanNoResendRun bR bM eR eM c out → out = .Segment pl → NoHigh pl := by
    intro out run heq
    match run with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      rw [heq] at hseg
      cases TcpEffect.segment_or_nothing_segment.mp hseg
      exact planAck_nh bR bM eR eM c _ ho
    | .cold (cold_ok := hcold) .. =>
      rw [heq] at hcold
      exact nh_new_cold bR bM eR eM c _ pl hcold
    | .warm_zero (text_ok := htxt) .. =>
      rw [heq] at htxt
      exact nh_new_text bR bM eR eM c 0#u64 0#u64 pl htxt
    | .warm_pos (text_ok := htxt) .. =>
      rw [heq] at htxt
      exact nh_new_text bR bM eR eM c _ _ pl htxt
  exact go _ ((TcpEffect.plan_no_resend_effect bR bM eR eM c _).mp h) rfl

theorem nh_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : NoHigh p := by
  match (TcpEffect.plan_resend_effect bR bM eR eM c (some p)).mp h with
  | .lost (lost_ok := hl) .. =>
    have goLost : ∀ o, TcpEffect.PlanLostRun bR bM eR eM c o → o = some p → NoHigh p := by
      intro o r heq
      match r with
      | .no_hole .. | .blocked .. => cases heq
      | .planned (plan_ok := hp0) .. =>
        have e := Option.some.inj heq; subst e
        exact nh_again bR bM eR eM c _ _ _ hp0
    exact goLost _ ((TcpEffect.plan_lost_effect bR bM eR eM c _).mp hl) rfl
  | .first (first_ok := hf) .. =>
    have goFirst : ∀ o, TcpEffect.PlanFirstRun bR bM eR eM c o → o = some p → NoHigh p := by
      intro o r heq
      match r with
      | .probe .. =>
        have e := Option.some.inj heq; subst e
        exact ackPsh_lt
      | .dropped .. => cases heq
      | .planned (again_ok := hp0) .. =>
        have e := Option.some.inj heq; subst e
        exact nh_again bR bM eR eM c _ _ _ hp0
    exact goFirst _ ((TcpEffect.plan_first_effect bR bM eR eM c _).mp hf) rfl

/-- **No URG, ECE or CWR on any plan** (`output.Conn.plan`). -/
theorem plan_noHigh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : NoHigh pl := by
  have ackSeg : ∀ (c1 : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack bR bM eR eM c1 = ok o → output.segment_or_nothing o = ok (.Segment pl) →
      NoHigh pl := by
    intro c1 o ho seg
    cases TcpEffect.segment_or_nothing_segment.mp seg
    exact planAck_nh bR bM eR eM c1 _ ho
  have synSeg : ∀ (fl : U8) (o : Option output.Plan), fl.val < 32 →
      output.Conn.plan_syn bR bM eR eM c fl = ok o → output.segment_or_nothing o = ok (.Segment pl) →
      NoHigh pl := by
    intro fl o hlt ho seg
    cases TcpEffect.segment_or_nothing_segment.mp seg
    exact planSyn_nh bR bM eR eM c fl pl hlt ho
  cases (TcpEffect.plan_effect bR bM eR eM c _).mp h with
  | ack _ ack seg => exact ackSeg c _ ack seg
  | syn _ syn seg => exact synSeg _ _ syn_lt syn seg
  | synReceived _ run =>
    cases (TcpEffect.plan_syn_received_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (lt32_or syn_lt ack_lt) syn seg
    | fin _ _ _ => nh_close
    | ack _ _ ack seg => exact ackSeg c _ ack seg
  | opened _ run =>
    cases (TcpEffect.plan_open_effect bR bM eR eM c _).mp run with
    | syn _ syn seg => exact synSeg _ _ (lt32_or syn_lt ack_lt) syn seg
    | pathRetry _ _ _ retry _ => exact nh_path_retry bR bM eR eM c pl retry
    | pathRetryAck _ _ _ _ _ ack => exact planAck_nh bR bM eR eM c _ ack
    | fresh _ _ _ h => exact nh_new bR bM eR eM _ pl h
    | owed _ _ h =>
      have goOwed : ∀ out, TcpEffect.PlanOwedRun bR bM eR eM c out → out = .Segment pl → NoHigh pl := by
        intro out r heq
        match r with
        | .none (new_ok := hn) .. =>
          rw [heq] at hn
          exact nh_new bR bM eR eM c pl hn
        | .direct (resend_some := hr) .. =>
          have e := output.Planned.Segment.inj heq; subst e
          exact nh_resend bR bM eR eM c _ hr
        | .held .. => cases heq
        | .held_ack (ack_some := ha) .. =>
          have e := output.Planned.Segment.inj heq; subst e
          exact planAck_nh bR bM eR eM c _ ha
      exact goOwed _ ((TcpEffect.plan_owed_effect bR bM eR eM c _).mp h) rfl

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

section Ctx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- The prepared plan sets no URG, ECE or CWR bit: it is a plan of `output.Conn.plan` or the
owed ACK. -/
theorem flags_lt : s'.built.plan.flags.val < 32 := by
  rcases C.ready.planner_source with ⟨source, -, -, hplan⟩ | ⟨-, hfl, -, -⟩
  · exact plan_noHigh _ _ _ _ source _ hplan
  · rw [hfl]; exact ack_lt

theorem high_bits :
    s'.built.plan.flags.val.testBit 5 = false ∧ s'.built.plan.flags.val.testBit 6 = false ∧
      s'.built.plan.flags.val.testBit 7 = false := by
  have h := flags_lt C
  exact ⟨Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega),
    Nat.testBit_lt_two_pow (by omega)⟩

end Ctx

end TcpLayerTopEmitSendPlanNoHigh

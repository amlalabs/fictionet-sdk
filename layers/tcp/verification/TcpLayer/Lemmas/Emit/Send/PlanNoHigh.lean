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

namespace TcpLayerTopEmitSendPlanNoHigh

/-! ## The planner sets no URG, ECE or CWR bit -/

/-- The plan's flags fit in the five low bits (FIN, SYN, RST, PSH, ACK). -/
def NoHigh (pl : output.Plan) : Prop := pl.flags.val < 32

theorem lt32_or {a b : U8} (ha : a.val < 32) (hb : b.val < 32) : (a ||| b).val < 32 := by
  rw [UScalar.val_or]
  exact Nat.or_lt_two_pow (n := 5) ha hb

theorem ack_lt : arrive.ACK.val < 32 := by unfold arrive.ACK; decide
theorem psh_lt : arrive.PSH.val < 32 := by unfold arrive.PSH; decide
theorem fin_lt : arrive.FIN.val < 32 := by unfold arrive.FIN; decide
theorem syn_lt : arrive.SYN.val < 32 := by unfold arrive.SYN; decide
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
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact ack_lt
  · cases ok_inj h

theorem planSyn_nh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan) (hlt : fl.val < 32)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) : NoHigh p := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact hlt
  · exact planAck_nh bR bM eR eM c p h

theorem nh_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : NoHigh p := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hsel := nh_sel hfl
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact lt32_or hsel fin_lt
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact hsel

theorem nh_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : NoHigh p := by
  unfold output.Conn.plan_limited_transmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact ackPsh_lt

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
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) : NoHigh pl := by
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    nh_close
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAck_nh bR bM eR eM c1 _ ho

theorem nh_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : NoHigh pl := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hsel := nh_sel hfl
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact lt32_or hsel fin_lt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact hsel
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ackPsh_lt
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ackPsh_lt
    · exact nh_quiet_tail bR bM eR eM c c u c.incarnation.send pl h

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
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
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
  have hpersist : ∀ (c1 : conn.Conn B E) (s : conn.Sending) (mss ts_room : U64) (cond : Bool),
      (do
        let b1 ← seq.reached c.incarnation.timers.persist c.now
        if ((((cond && b1) && (s.max = s.una)) && (u > 0#u64)) && (mss > 0#u64)) && (ts_room > 0#u64) then do
          let i ← output.Conn.fits bR bM eR eM c1 u mss
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then
            ok (output.Planned.Segment { seq := s.next, text := fits, flags := i1 })
          else
            ok (output.Planned.Segment { seq := s.next, text := 1#u64, flags := i1 })
        else do
          let b2 ← match c.incarnation.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          if (b2 && (s.max = s.una)) && (¬ c.incarnation.ack_owed) then do
            let i ← s.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack bR bM eR eM c1
            match o with
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      NoHigh pl := by
    intro c1 s mss ts_room cond hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ackPsh_lt
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        exact ackPsh_lt
    · exact nh_quiet_tail bR bM eR eM c c1 u s pl hp
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact nh_ecn_hold bR bM eR eM c u pl h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
        have hsel := nh_sel hfl
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact lt32_or hsel fin_lt
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact hsel
      · exact hpersist _ s mss ts_room _ h
    · exact hpersist _ c.incarnation.send mss ts_room _ h

theorem nh_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : NoHigh pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact nh_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact nh_new_tx bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact nh_new_text bR bM eR eM _ u text pl h
    · exact nh_new_tx bR bM eR eM c u false pl h

theorem nh_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : NoHigh pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ka, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases ok_inj h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planAck_nh bR bM eR eM _ _ ho
    · simp only [lift, bind_ok] at h
      split at h
      · exact nh_new_cold bR bM eR eM _ u pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact nh_new_text bR bM eR eM _ u text pl h
  · simp only [lift, bind_ok] at h
    split at h
    · exact nh_new_cold bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact nh_new_text bR bM eR eM _ u text pl h

theorem nh_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : NoHigh p := by
  unfold output.Conn.plan_resend at h
  obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · unfold output.Conn.plan_lost at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · cases ok_inj h
    · simp only [lift, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · cases ok_inj h
      · obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
        obtain rfl := Option.some.inj (ok_inj h)
        exact nh_again bR bM eR eM _ _ _ p0 hp0
  · unfold output.Conn.plan_first at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
      have efl : fl = arrive.ACK ||| arrive.PSH := by
        simp only [lift] at hfl; exact (ok_inj hfl).symm
      obtain rfl := Option.some.inj (ok_inj h)
      subst efl
      exact ackPsh_lt
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨p0, hp0, h⟩ := bind_ok_inv h
    split at h
    · cases ok_inj h
    · obtain rfl := Option.some.inj (ok_inj h)
      exact nh_again bR bM eR eM _ _ _ p0 hp0

/-- **No URG, ECE or CWR on any plan** (`output.Conn.plan`). -/
theorem plan_noHigh {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : NoHigh pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → NoHigh pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact planAck_nh bR bM eR eM c1 _ ho
  have synTail : ∀ (fl : U8), fl.val < 32 → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → NoHigh pl := by
    intro fl hlt ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact planSyn_nh bR bM eR eM c fl p hlt ho
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ syn_lt h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (lt32_or syn_lt ack_lt) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          nh_close
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (lt32_or syn_lt ack_lt) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact nh_new bR bM eR eM _ pl h
      · unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact nh_new bR bM eR eM _ pl h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact planAck_nh bR bM eR eM _ _ ho1
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact nh_resend bR bM eR eM _ p hop)
  all_goals exact ackTail c h

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

section Ctx

variable (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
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

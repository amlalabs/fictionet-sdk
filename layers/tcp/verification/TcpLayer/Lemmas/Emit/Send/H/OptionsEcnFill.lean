import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Tos
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.TsSynAckPrefix
import TcpLayer.Lemmas.PeerWsOffered
/-! # Row emit: the option and ECN clauses of `SendOk` for the emitted segment

The MSS, window-scale, SACK-permitted, ECN-setup `<SYN,ACK>`, ECT, CWR and ECE clauses of
`TcpProtoSpec.SendRules` for the segment a row emits, each proved from the emit context
`EmitSendCtx`. The wire facts come from `write_wire_facts`, which needs the plan's URG, ECE and
CWR bits clear: `plan_noHigh` walks `output.Conn.plan` (every planner sets only FIN, SYN, PSH
and ACK) and `plan_flags_noHigh` carries it to the prepared plan. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHOptionsEcnFill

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

/-- **PSH on every plan with text** (`output.Conn.plan`). -/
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
/-! ## Facts about the emitted segment -/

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

/-- A plan with text runs after the acknowledged SYN: with SND.UNA = ISS the row is in
SYN-SENT or SYN-RECEIVED (no text planned) or a FIN-WAIT-1 / CLOSING row with an empty send
buffer. -/
theorem iss_lt_una (pos : 0 < s'.built.plan.text.val) : row.send.iss.val < row.send.una.val := by
  by_contra late
  have before := C.ready.iss_una
  have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
  obtain ⟨_, inBuf, _⟩ := C.hspan pos
  rcases (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 same with h | h | h | h
  · rw [(C.hff.synSent_only h).1] at pos; exact absurd pos (by decide)
  · rw [C.hff.synRecv_no_text h] at pos; exact absurd pos (by decide)
  · have empty := C.hrm0.syn_unacked_no_text C.hft same h
    rw [empty] at inBuf
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z] at inBuf
    omega
  · have empty := C.hreads.closing_no_text h same
    rw [empty] at inBuf
    have z : (0#usize : Usize).val = 0 := rfl
    rw [z] at inBuf
    omega

theorem flight : row.send.max.val - row.send.una.val ≤ 1073741826 := by
  have fl := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).send_room
  omega

theorem una_le_next : row.send.una.val ≤ row.send.next.val := by
  have h := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  exact h

theorem shift_le : row.agreed.receive_shift.val ≤ 14 := by
  have h := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).receive_shift_le
  exact h

theorem text_le : s'.built.plan.text.val ≤ 65535 := by
  obtain ⟨_, htot_le, hmax, _, _⟩ :=
    TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row s'.built.plan s'.built
      C.ready.cold_tx_sound C.ready.tx_ok C.ready.built_ok
  by_cases h0 : s'.built.plan.text.val = 0
  · omega
  · have hp := Nat.pos_of_ne_zero h0
    have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
      rw [UScalar.cast_val_eq]
      have h1 := (C.hspan hp).1; have h2 := (C.hspan hp).2.1
      have h3 : row.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := row.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
    rw [htv] at htot_le; omega

theorem nonempty (pos : 0 < s'.built.plan.text.val) : seg.data ≠ [] := by
  intro e
  have := C.hdlen
  rw [e, List.length_nil] at this
  omega

/-- A segment with text is a probe exactly when the send window is zero. -/
theorem probe_iff (pos : 0 < s'.built.plan.text.val) :
    isProbe inc.agreed inc.proto seg = true ↔ row.send.window.val = 0 := by
  have hu := iss_lt_una C pos
  exact TcpLayerTopTimersRowEmitActive.isProbe_iff_zero_window_of_synAcked C.hft C.hrm0
    (Nat.lt_of_lt_of_le hu C.ready.una_max) hu (C.ready.occupied_not_time_wait (Or.inl pos))
    seg (nonempty C pos)

theorem textStart_le (pos : 0 < s'.built.plan.text.val) : textStart row ≤ s'.built.plan.seq.val := by
  have hu := iss_lt_una C pos
  have hs := (C.hspan pos).1
  unfold textStart
  change max row.send.una.val (row.send.iss.val + 1) ≤ _
  change row.send.una.val ≤ _ at hs
  omega

theorem syn_no_text : seg.header.flags.syn = true → s'.built.plan.text = 0#u64 :=
  fun h => (C.hff.syn_at_iss (C.hsyn.symm.trans h)).2.1

/-- The octets of the emitted segment not sent before are those at or past SND.MAX. -/
theorem newCount :
    newOctets inc.agreed inc.proto seg =
      s'.built.plan.seq.val + s'.built.plan.text.val - max row.send.max.val s'.built.plan.seq.val := by
  have fl := flight C
  have tl := text_le C
  have sl := C.ready.plan_facts.seq_le_max
  change s'.built.plan.seq.val ≤ row.send.max.val at sl
  apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore (tx := emitTx s' row inc hd out' seg) C.hft C.hrm0 C.hno_rst C.hseq C.hdlen
    (syn_no_text C) (textStart_le C) (fun _ => sl)
  · intro pos
    have hb := (C.hspan pos).2.1
    have ht := textStart_le C pos
    have hu := iss_lt_una C pos
    unfold textStart
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.send.una.val + row.send_buffer.len.val at hb
    omega
  · intro _
    omega
  · omega

theorem newData_iff (pos : 0 < s'.built.plan.text.val) :
    newData inc.agreed inc.proto seg = true ↔
      row.send.max.val < min (s'.built.plan.seq.val + s'.built.plan.text.val) seq.FAR.val := by
  have sl := C.ready.plan_facts.seq_le_max
  change s'.built.plan.seq.val ≤ row.send.max.val at sl
  have maxFar : row.send.max.val < seq.FAR.val :=
    Nat.lt_trans C.ready.max_lt (by unfold seq.LIMIT seq.FAR; decide)
  rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, newCount C]
  omega

end Ctx

/-! ## The clauses -/

section Clauses

variable (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- RFC 9293 section 3.7.1: MSS only on a SYN, within the local MMS_R. -/
theorem mss_of_ctx :
    ∀ v ∈ (emitTx s' row inc hd out' seg).seg.mssValues,
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true ∧
        v + 20 ≤ (tcpLocalConfigOf config.receive_bytes key).mmsR := by
  dsimp only [emitTx]
  intro v hv
  obtain ⟨hmss, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hmss] at hv
  cases hs : s'.built.plan.flags.val.testBit 1 with
  | false => rw [hs] at hv; simp at hv
  | true =>
    rw [hs] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
    refine ⟨C.hsyn.trans hs, ?_⟩
    have ok := C.hrm0.receive_mss_ok C.hft
    have hlt : row.agreed.receive_mss.val < 65536 := by omega
    have hcast : (UScalar.cast UScalarTy.U16 row.incarnation.agreed.receive_mss).val =
        row.agreed.receive_mss.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
    rw [hcast]
    exact ok

/-- RFC 2018 section 2: SACK-permitted only on a SYN. -/
theorem sackPermitted_of_ctx :
    (emitTx s' row inc hd out' seg).seg.hasSackPermitted = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true := by
  dsimp only [emitTx]
  intro h
  obtain ⟨_, _, hsp, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hsp] at h
  exact C.hsyn.trans (Bool.and_eq_true _ _ |>.mp h).1

/-- RFC 3168 section 6.1.1: an ECN-setup `<SYN,ACK>` answers an ECN-setup SYN of the peer. -/
theorem ecnSetup_of_ctx :
    (emitTx s' row inc hd out' seg).seg.isEcnSetupSynAck = true →
      ((peerSyns inc.proto).any fun x => x.isEcnSetupSyn) = true := by
  dsimp only [emitTx]
  intro hesa
  obtain ⟨_, _, _, _, _, hece, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  unfold Segment.isEcnSetupSynAck at hesa
  simp only [Bool.and_eq_true] at hesa
  obtain ⟨⟨hsa, hece_t⟩, _⟩ := hesa
  have hs_t : s'.built.plan.flags.val.testBit 1 = true := by
    unfold Segment.isSynAck at hsa
    have := (Bool.and_eq_true _ _ |>.mp hsa).1
    rwa [C.hsyn] at this
  have ha_t : s'.built.plan.flags.val.testBit 4 = true := by
    unfold Segment.isSynAck at hsa
    have := (Bool.and_eq_true _ _ |>.mp hsa).2
    rwa [C.hack_bit] at this
  rw [hece, hs_t, ha_t] at hece_t
  simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and] at hece_t
  have hecn_on : row.agreed.ecn = .On := by
    change row.incarnation.agreed.ecn = .On
    cases he : row.incarnation.agreed.ecn with
    | On => rfl
    | Off => rw [he] at hece_t; simp at hece_t
  have hnss : row.incarnation.state ≠ .SynSent := by
    intro h0
    have hfl := C.hff.syn_flags hs_t
    rw [h0] at hfl
    rw [hfl] at ha_t
    revert ha_t; unfold arrive.SYN; decide
  have hnext : row.incarnation.send.next = row.incarnation.send.iss := by
    rcases C.hff.syn_only_at_unacked hs_t with h | h
    · exact absurd h hnss
    · exact h
  have hune := una_le_next C
  have hiu := C.ready.iss_una
  have huna : row.send.una = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have hv := congrArg UScalar.val hnext
    change row.send.next.val = row.send.iss.val at hv
    omega
  exact C.hrm0.ecn_setup_syn_ack C.hft hecn_on huna

/-- RFC 3168 sections 6.1.1, 6.1.5, 6.1.6: ECT only on new, non-probe data of a connection
that may mark. -/
theorem ect_of_ctx :
    (emitTx s' row inc hd out' seg).ect = true →
      keepAliveForm (sndState inc.agreed inc.proto) (emitTx s' row inc hd out' seg).seg = false ∧
        (emitTx s' row inc hd out' seg).seg.header.flags.syn = false ∧
          (emitTx s' row inc hd out' seg).seg.data ≠ [] ∧
            (∀ i < List.length (emitTx s' row inc hd out' seg).seg.data,
                sentBefore inc.agreed inc.proto ((emitTx s' row inc hd out' seg).seg.firstDataSeq + UInt32.ofNat i) =
                  false) ∧
              isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false ∧
                ecnMayMark inc.proto = true := by
  dsimp only [emitTx]
  intro hect
  obtain ⟨s0, now0, prep⟩ := C.hprep
  obtain ⟨tos, tosRun, tosEq⟩ :=
    TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now0 hd at_ row C.hRows prep C.hsel C.hslot
  rw [tosEq] at hect
  have h2 := TcpLayerTopTimersRowEmitActive.tx_tos_ect_zero_of_ect _ _ _ _ row _ _ _ tos tosRun hect
  obtain ⟨hecn_on, hno_sr, ht_pos, hseq_ge, hwin_pos⟩ :=
    (TcpLayerTopTimersRowEmitActive.tx_tos_ect_iff _ _ _ _ row _ _ _ tos tosRun).mp h2
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := by
    have hv := congrArg UScalar.val hno_sr
    rw [UScalar.val_and, UScalar.val_or] at hv
    have hsr : (arrive.SYN : U8).val ||| (arrive.RST : U8).val = 6 := by simp [arrive.SYN, arrive.RST]
    have h0v : (0#u8 : U8).val = 0 := rfl
    rw [hsr, h0v] at hv
    have htb := congrArg (fun n => Nat.testBit n 1) hv
    simp only [Nat.testBit_and] at htb
    have h6 : (6 : Nat).testBit 1 = true := by decide
    have h0 : (0 : Nat).testBit 1 = false := by decide
    rw [h6, Bool.and_true, h0] at htb
    exact htb
  have hnsyn : seg.header.flags.syn = false := C.hsyn.trans hsyn_f
  have sl := C.ready.plan_facts.seq_le_max
  have hcount := newCount C
  have hnew : newData inc.agreed inc.proto seg = true := by
    rw [TcpLayerTopTimersRowEmitActive.newData_iff_newOctets_pos, hcount]
    change row.send.max.val ≤ s'.built.plan.seq.val at hseq_ge
    omega
  have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = false := by
    unfold newData at hnew
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnew
    exact hnew.1.2
  have hfds : seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
    unfold Segment.firstDataSeq; rw [C.hseq, hnsyn]; simp
  refine ⟨hka, hnsyn, nonempty C ht_pos, ?_, ?_, ?_⟩
  · intro i hi
    rw [C.hdlen] at hi
    have hadd : seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (s'.built.plan.seq.val + i) := by
      rw [hfds]; apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      exact (Nat.add_mod _ _ _).symm
    have hts := textStart_le C ht_pos
    have hb := (C.hspan ht_pos).2.1
    have hu := iss_lt_una C ht_pos
    have fl := flight C
    have tl := text_le C
    change row.send.max.val ≤ s'.built.plan.seq.val at hseq_ge
    change s'.built.plan.seq.val ≤ row.send.max.val at sl
    change s'.built.plan.seq.val + s'.built.plan.text.val ≤ row.send.una.val + row.send_buffer.len.val at hb
    rw [hadd, C.hrm0.sent_before C.hft (s'.built.plan.seq.val + i) (by omega)
      (by unfold textStart; omega)]
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  · apply Bool.eq_false_iff.mpr
    intro hp
    have h0 := (probe_iff C ht_pos).mp hp
    change 0 < row.send.window.val at hwin_pos
    omega
  · have hnss : row.state ≠ .SynSent := by
      intro h
      rw [(C.hff.synSent_only h).1] at ht_pos
      exact absurd ht_pos (by decide)
    have hnsr : row.state ≠ .SynReceived := by
      intro h
      rw [C.hff.synRecv_no_text h] at ht_pos
      exact absurd ht_pos (by decide)
    exact C.hreads.ecn_may_mark C.hft hnss
      (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr) hecn_on

/-- RFC 3168 section 6.1.6: no CWR on a window probe. -/
theorem cwrProbe_of_ctx :
    (emitTx s' row inc hd out' seg).seg.header.flags.cwr = true →
      isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false := by
  dsimp only [emitTx]
  intro hcwr_t
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hcwr] at hcwr_t
  cases hs : s'.built.plan.flags.val.testBit 1 with
  | true =>
    have ht0 : s'.built.plan.text.val = 0 := by
      rw [(C.hff.syn_at_iss hs).2.1]; rfl
    have hnil : seg.data = [] := List.eq_nil_of_length_eq_zero (C.hdlen.trans ht0)
    unfold isProbe
    simp [hnil]
  | false =>
    rw [hs] at hcwr_t
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcwr_t
    have ht_pos := hcwr_t.1.1.2
    have hwin_pos := hcwr_t.2
    apply Bool.eq_false_iff.mpr
    intro hp
    have h0 := (probe_iff C ht_pos).mp hp
    change 0 < row.send.window.val at hwin_pos
    omega

/-- RFC 3168 section 6.1.2: CWR on the first new data after a reduction. -/
theorem cwrPending_of_ctx :
    ectEver inc.proto = true →
      cwrPending inc.agreed inc.proto = true →
        (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
          newData inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = true →
            isProbe inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = false →
              (emitTx s' row inc hd out' seg).seg.header.flags.cwr = true := by
  dsimp only [emitTx]
  intro hect_ev hcwr_p hnsyn hnew hnp
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  obtain ⟨hect0, _, _, _, hcwr1, _, _⟩ := C.hrm0.ecn_sync C.hft
  have hon : row.agreed.ecn = .On := hect0 hect_ev
  have hcwr_ow : row.ecn.cwr_owed = true := hcwr1 hcwr_p
  have ht_pos : 0 < s'.built.plan.text.val := by
    by_contra h0
    have hd0 : seg.data.length = 0 := by rw [C.hdlen]; omega
    unfold newData at hnew; rw [hd0] at hnew; simp at hnew
  have hwin_pos : 0 < row.send.window.val := by
    by_contra h0
    have hp := (probe_iff C ht_pos).mpr (by omega)
    rw [hp] at hnp; cases hnp
  have hgt_max := (newData_iff C ht_pos).mp hnew
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  rw [hcwr, hsyn_f]
  have hon' : row.incarnation.agreed.ecn = .On := hon
  have hcwr_ow' : row.incarnation.ecn.cwr_owed = true := hcwr_ow
  simp [hon', hcwr_ow', ht_pos, hgt_max, hwin_pos, TcpLayerTopTimersRowEmitActive.ecnIsOn]

/-- RFC 3168 section 6.1.2: no CWR without a reduction owed. -/
theorem cwrOff_of_ctx :
    ectEver inc.proto = true →
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
        cwrPending inc.agreed inc.proto = false →
          (emitTx s' row inc hd out' seg).seg.header.flags.cwr = false := by
  dsimp only [emitTx]
  intro hect_ev hnsyn hncwr
  obtain ⟨_, _, _, _, _, _, hcwr, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  obtain ⟨_, _, _, _, _, hcwr2, _⟩ := C.hrm0.ecn_sync C.hft
  have hcwr_f : row.ecn.cwr_owed = false := by
    by_contra h
    have ht := Bool.eq_true_of_not_eq_false h
    rw [hcwr2 ht hect_ev] at hncwr; cases hncwr
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  have hcwr_f' : row.incarnation.ecn.cwr_owed = false := hcwr_f
  rw [hcwr, hsyn_f, hcwr_f']; simp

/-- RFC 3168 section 6.1.3: ECE on an ACK exactly while an echo is owed. -/
theorem ece_of_ctx :
    (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
      (emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
        (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
          ((emitTx s' row inc hd out' seg).seg.header.flags.ece = true → eceOn inc.proto = true) ∧
            (ecnRequired inc.proto = true →
              eceOn inc.proto = true → (emitTx s' row inc hd out' seg).seg.header.flags.ece = true) := by
  dsimp only [emitTx]
  intro hnsyn hack _
  obtain ⟨_, _, _, _, _, hece, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  obtain ⟨_, _, _, hece0, _, _, _⟩ := C.hrm0.ecn_sync C.hft
  have hsyn_f : s'.built.plan.flags.val.testBit 1 = false := C.hsyn.symm.trans hnsyn
  have hack_t : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
  rw [hece, hsyn_f, hack_t]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  refine ⟨fun h => hece0.mpr (Bool.and_eq_true _ _ |>.mp h).2, fun _ hece_on => ?_⟩
  have owed := hece0.mp hece_on
  have enabled : row.agreed.ecn = .On := by
    cases agreed : row.agreed.ecn with
    | Off => rw [C.hreads.ecn_off_quiet C.hft agreed] at owed; cases owed
    | On => rfl
  have enabled' : row.incarnation.agreed.ecn = .On := enabled
  have owed' : row.incarnation.ecn.ece_owed = true := owed
  simp [enabled', owed', TcpLayerTopTimersRowEmitActive.ecnIsOn]

end Clauses

section Ws

variable (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

/-- RFC 7323 section 2.2: Window Scale only on a SYN, on a `<SYN,ACK>` only answering the
peer's initial SYN that offered it, carrying the local shift. -/
theorem ws_of_ctx :
    ∀ c ∈ (emitTx s' row inc hd out' seg).seg.wsValues,
      (emitTx s' row inc hd out' seg).seg.header.flags.syn = true ∧
        ((emitTx s' row inc hd out' seg).seg.header.flags.ack = true →
            (peerInitialSynHas inc.proto fun o => !o.wsValues.isEmpty) = true) ∧
          c = (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted ∧
            (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted ≤ maxShift := by
  dsimp only [emitTx]
  intro c hc
  obtain ⟨_, hws, -⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
    seg C.ready C.hspan (high_bits C).1 (high_bits C).2.1 (high_bits C).2.2 C.hwr C.hencs
  rw [hws] at hc
  cases hcond : (s'.built.plan.flags.val.testBit 1 && (!s'.built.plan.flags.val.testBit 4 ||
      TcpLayerTopTimersRowEmitActive.scalingIsOn row.incarnation.agreed.scaling)) with
  | false => rw [hcond] at hc; simp at hc
  | true =>
    rw [hcond] at hc; simp only [↓reduceIte, List.mem_singleton] at hc; subst hc
    obtain ⟨hs, hrest⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hshift := C.hRows.receive_shift_sync at_ row C.hslot C.hft
    have hle := shift_le C
    -- outside SYN-SENT the SYN is a `<SYN,ACK>` and carries Window Scale only with scaling on
    have synAck (hns : row.incarnation.state ≠ .SynSent) :
        s'.built.plan.flags.val.testBit 4 = true ∧ row.incarnation.agreed.scaling = .On := by
      have hfl := C.hff.syn_flags hs
      have hflags : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
        rw [hfl]; cases h0 : row.incarnation.state <;> simp_all
      have ha : s'.built.plan.flags.val.testBit 4 = true := by
        rw [hflags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
      rw [ha] at hrest
      simp only [Bool.not_true, Bool.false_or] at hrest
      refine ⟨ha, ?_⟩
      cases hsc : row.incarnation.agreed.scaling with
      | On => rfl
      | Off => rw [hsc] at hrest; simp [TcpLayerTopTimersRowEmitActive.scalingIsOn] at hrest
    have hval : row.incarnation.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val := by
      change row.agreed.receive_shift.val = _
      rw [hshift]
      by_cases hss : row.incarnation.state = .SynSent
      · change (match row.incarnation.state, row.incarnation.agreed.scaling with
          | .SynSent, _ => tcpShiftFor config.receive_bytes.val
          | _, .On => tcpShiftFor config.receive_bytes.val
          | _, .Off => 0) = _
        rw [hss]
      · have hon := (synAck hss).2
        change (match row.incarnation.state, row.incarnation.agreed.scaling with
          | .SynSent, _ => tcpShiftFor config.receive_bytes.val
          | _, .On => tcpShiftFor config.receive_bytes.val
          | _, .Off => 0) = _
        rw [hon]
        cases row.incarnation.state <;> rfl
    refine ⟨C.hsyn.trans hs, ?_, hval, ?_⟩
    · intro hack
      have ha : s'.built.plan.flags.val.testBit 4 = true := C.hack_bit.symm.trans hack
      have hns : row.incarnation.state ≠ .SynSent := by
        intro h0
        have hfl := C.hff.syn_flags hs
        rw [h0] at hfl
        rw [hfl] at ha
        revert ha; unfold arrive.SYN; decide
      have hon := (synAck hns).2
      have hwo := (C.hrm0.agreed_scaling_sync C.hft hns).1.mp hon
      unfold peerInitialSynHas
      cases hpi : peerInitialSyn inc.proto with
      | some s0 =>
        simp only
        rwa [TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn hpi] at hwo
      | none =>
        exfalso
        -- crossing SYNs have a processed initial SYN of the peer
        have hcross : crossingSyns inc.proto = false := by
          cases hc : crossingSyns inc.proto
          · rfl
          · obtain ⟨s0, hs0⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing hc
            rw [hpi] at hs0
            cases hs0
        -- our SYN is unacknowledged: a SYN goes at SND.NXT = ISS outside SYN-SENT
        have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
          (C.hff.syn_only_at_unacked hs).resolve_left hns
        have hune := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
        have hiu := C.ready.iss_una
        have huna : row.send.una = row.send.iss := by
          apply UScalar.eq_of_val_eq
          have hv := congrArg UScalar.val hnext
          change row.send.next.val = row.send.iss.val at hv
          omega
        obtain ⟨net0, -, -, het0⟩ :=
          (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [C.hcs_nm]; simp)
        have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0
            inc.agreed inc.proto := het0.2.2.2.2.1
        have hEvs : ∀ pe ∈ withPrefix inc.proto,
            EventOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed pe := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := hvalid
          exact hevok
        by_cases hnil : ourSyns inc.proto = []
        · -- no SYN of ours yet: SYN-RECEIVED, whose only peer SYN is the peer's initial SYN,
          -- and there is none
          have hnsync : phase inc.agreed inc.proto ≠ .synchronized := fun h =>
            TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvalid
              C.hrm0.not_ended h hnil
          have hphS : phase inc.agreed inc.proto = .synReceived := by
            have hph := C.hrm0.phase_eq
            rw [hph] at hnsync ⊢
            have hft := C.hft
            unfold rowPhase at hnsync ⊢
            cases hst : row.state <;> simp only [hst] at hnsync hft hns ⊢ <;>
              simp_all [HasFourTuple]
          have hfin := TcpLayerTopRowEmitRecords.ourFinSeq_none_of_phase_synReceived hphS
          rw [TcpLayerTopRowEmitRecords.peerSyns_unsent hEvs hnil hfin, hpi] at hwo
          cases hwo
        · -- every SYN of ours is a SYN,ACK carrying Window Scale, scaling being on
          -- (`syn_unacked_syn_acks`); the first one met the send rule on its prefix, which then
          -- held the peer's initial SYN
          obtain ⟨s1, hs1⟩ := List.exists_mem_of_ne_nil _ hnil
          obtain ⟨hsa1, hws1⟩ := C.hrm0.syn_unacked_syn_acks C.hft huna hns hcross s1 hs1
          have hne1 : s1.wsValues ≠ [] := by
            intro hnil1
            have hoff := hon.symm.trans (hws1.mp (by rw [hnil1]; rfl))
            cases hoff
          obtain ⟨l0, r0, x, hsplit, hxs⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns hs1
          have hmem : (l0, Event.sent x) ∈ withPrefix inc.proto := by
            rw [hsplit]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid l0 r0 _
          have hok : SendOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed l0 x :=
            (hEvs _ hmem).2.2.2.2.2.2
          obtain ⟨-, hrules, -⟩ := hok
          obtain ⟨-, -, -, -, -, -, -, -, hwsR, -⟩ := hrules
          obtain ⟨c1, hc1⟩ := List.exists_mem_of_ne_nil _ hne1
          have hack1 : x.seg.header.flags.ack = true := by
            rw [hxs]; unfold Segment.isSynAck at hsa1; exact ((Bool.and_eq_true _ _).mp hsa1).2
          have hpre := (hwsR c1 (by rw [hxs]; exact hc1)).2.1 hack1
          have hall := TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append (q := Event.sent x :: r0) hpre
          rw [← hsplit] at hall
          unfold peerInitialSynHas at hall
          rw [hpi] at hall
          cases hall
    · change tcpShiftFor config.receive_bytes.val ≤ 14
      rw [← hval]
      exact hle

end Ws

end TcpLayerTopEmitSendHOptionsEcnFill

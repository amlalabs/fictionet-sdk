import TcpLayerTopEmitSendCtx

/-! # Row emit: the URG clauses of `SendRules`

RFC 9293 section 3.8.5 (MUST-30, MUST-31): the emitted segment carries URG exactly when
`loc.sndUp` is set ahead of it, and its urgent field points at SND.UP, or past the segment's end
when SND.UP is 65536 or more ahead (RFC 7323 Appendix A).

`output.Conn.outgoing` (output.rs) sets URG and the field `min(SND.UP - SEG.SEQ, 65535)` under
the same guard `emitSendLocal` uses for `sndUp`: urgent pending, no SYN, and
`SND.UNA <= SEG.SEQ < SND.UP`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHUrgFill

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem sub_ofNat_toNat {a b : Nat} (hab : b ≤ a) (hd : a - b < 4294967296) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have wrap : a % 4294967296 = (b + (a - b)) % 4294967296 := by congr 1; omega
  omega

theorem lt32_ofNat_true {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- The urgent guard of `output.Conn.outgoing` for plan `pl`. -/
def urgGuard {B E : Type} (row : conn.Conn B E) (pl : output.Plan) : Bool :=
  row.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
    decide (row.incarnation.send.una.val ≤ pl.seq.val) &&
    decide (pl.seq.val < row.incarnation.send_cold.urgent.val)

/-! ## The planner sets no flag above ACK

Every planner of `output.Conn.plan` (output.rs) builds its flags from ACK, PSH, FIN and SYN, so
bits 5 to 7 (URG, ECE, CWR) of a plan are clear: `outgoing` adds them on the wire. The walk
follows `TcpLayerTopTimersRowEmitResidual.plan_psh`. -/

section PlanLow

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-- A plan sets no flag above ACK. -/
def LowFlags (pl : output.Plan) : Prop := pl.flags.val < 32

theorem low_or {a b : U8} (ha : a.val < 32) (hb : b.val < 32) : (a ||| b).val < 32 := by
  rw [UScalar.val_or]; exact Nat.or_lt_two_pow (n := 5) ha hb

/-- A plan whose flags are a combination of ACK, PSH, FIN and SYN. -/
macro "low_lit" : tactic =>
  `(tactic| (simp only [LowFlags, arrive.ACK, arrive.PSH, arrive.FIN, arrive.SYN]; decide))

private theorem low_sel {text : U64} {fl : U8}
    (hfl : (if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK) = (ok fl : Result U8)) :
    fl.val < 32 := by
  split at hfl
  · rw [← ok_inj hfl]; simp only [arrive.ACK, arrive.PSH]; decide
  · rw [← ok_inj hfl]; simp only [arrive.ACK]; decide

private theorem low_plan_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM c = ok (some p)) : LowFlags p := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); low_lit
  · cases ok_inj h

private theorem low_plan_syn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (p : output.Plan) (hfl : fl.val < 32)
    (h : output.Conn.plan_syn bR bM eR eM c fl = ok (some p)) : LowFlags p := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact hfl
  · exact low_plan_ack bR bM eR eM c p h

private theorem low_again {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (p : output.Plan)
    (h : output.Conn.plan_again bR bM eR eM c start text = ok p) : LowFlags p := by
  unfold output.Conn.plan_again at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
  have hsel := low_sel hfl
  cases fin with
  | true =>
    simp only [↓reduceIte, lift, bind_ok] at h
    obtain rfl := ok_inj h
    exact low_or hsel (by low_lit)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact hsel

private theorem low_limited_transmit {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (p : output.Plan)
    (h : output.Conn.plan_limited_transmit bR bM eR eM c u = ok (some p)) : LowFlags p := by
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
      low_lit

/-- The tail every new-data planner falls back to: the FIN alone, the keep-alive or `plan_ack`. -/
private theorem low_quiet_tail {B E : Type}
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
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) : LowFlags pl := by
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    low_lit
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact low_plan_ack bR bM eR eM c1 _ ho

private theorem low_new_text {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_text bR bM eR eM c u text = ok (.Segment pl)) : LowFlags pl := by
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨fl, hfl, h⟩ := bind_ok_inv h
    have hsel := low_sel hfl
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact low_or hsel (by low_lit)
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
        low_lit
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        low_lit
    · exact low_quiet_tail bR bM eR eM c c u c.incarnation.send pl h

private theorem low_ecn_hold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold bR bM eR eM c u = ok (.Segment pl)) : LowFlags pl := by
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
      LowFlags pl := by
    intro ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    split at ht
    · simp only [lift, bind_ok] at ht
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      low_lit
    · exact low_quiet_tail bR bM eR eM c c u c.incarnation.send pl ht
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
        low_lit
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        low_lit
    · exact htail h
  · exact htail h

private theorem low_new_tx {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (h : output.Conn.plan_new_tx bR bM eR eM c u counted = ok (.Segment pl)) : LowFlags pl := by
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
      LowFlags pl := by
    intro c1 s mss ts_room cond hp
    obtain ⟨_, _, hp⟩ := bind_ok_inv hp
    split at hp
    · obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      obtain ⟨_, _, hp⟩ := bind_ok_inv hp
      simp only [lift, bind_ok] at hp
      split at hp
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        low_lit
      · obtain rfl := output.Planned.Segment.inj (ok_inj hp)
        low_lit
    · exact low_quiet_tail bR bM eR eM c c1 u s pl hp
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact low_ecn_hold bR bM eR eM c u pl h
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
        have hsel := low_sel hfl
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact low_or hsel (by low_lit)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact hsel
      · exact hpersist _ s mss ts_room _ h
    · exact hpersist _ c.incarnation.send mss ts_room _ h

private theorem low_new_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_new_cold bR bM eR eM c u = ok (.Segment pl)) : LowFlags pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some p =>
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    exact low_limited_transmit bR bM eR eM c u p ho
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact low_new_tx bR bM eR eM c u true pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact low_new_text bR bM eR eM _ u text pl h
    · exact low_new_tx bR bM eR eM c u false pl h

private theorem low_new {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_new bR bM eR eM c = ok (.Segment pl)) : LowFlags pl := by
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
        exact low_plan_ack bR bM eR eM _ _ ho
    · simp only [lift, bind_ok] at h
      split at h
      · exact low_new_cold bR bM eR eM _ u pl h
      · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        exact low_new_text bR bM eR eM _ u text pl h
  · simp only [lift, bind_ok] at h
    split at h
    · exact low_new_cold bR bM eR eM _ u pl h
    · obtain ⟨⟨a, text⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      exact low_new_text bR bM eR eM _ u text pl h

private theorem low_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_resend bR bM eR eM c = ok (some p)) : LowFlags p := by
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
        exact low_again bR bM eR eM _ _ _ p0 hp0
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
      low_lit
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
      exact low_again bR bM eR eM _ _ _ p0 hp0

/-- **No URG, ECE or CWR on any plan** (`output.Conn.plan`). -/
theorem plan_low {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan bR bM eR eM c = ok (.Segment pl)) : LowFlags pl := by
  have ackTail : ∀ (c1 : conn.Conn B E), (do
      let o ← output.Conn.plan_ack bR bM eR eM c1
      output.segment_or_nothing o) = ok (.Segment pl) → LowFlags pl := by
    intro c1 ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact low_plan_ack bR bM eR eM c1 _ ho
  have synTail : ∀ (fl : U8), fl.val < 32 → (do
      let o ← output.Conn.plan_syn bR bM eR eM c fl
      output.segment_or_nothing o) = ok (.Segment pl) → LowFlags pl := by
    intro fl hfl ht
    obtain ⟨o, ho, ht⟩ := bind_ok_inv ht; unfold output.segment_or_nothing at ht
    cases o with
    | none => cases ok_inj ht
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj ht)
      exact low_plan_syn bR bM eR eM c fl p hfl ho
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · exact ackTail c h
  · exact ackTail c h
  · exact synTail _ (by low_lit) h
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (by low_lit) h
    · obtain ⟨⟨f, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          low_lit
        · exact ackTail _ h
      · exact ackTail _ h
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      exact synTail _ (by low_lit) h
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact low_new bR bM eR eM _ pl h
      · unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none => exact low_new bR bM eR eM _ pl h
        | some p =>
          obtain ⟨sh, hsh, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact low_plan_ack bR bM eR eM _ _ ho1
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact low_resend bR bM eR eM _ p hop)
  all_goals exact ackTail c h

end PlanLow

/-- The planner never sets URG, ECE or CWR. -/
theorem plan_bits_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    s'.built.plan.flags.val.testBit 5 = false ∧ s'.built.plan.flags.val.testBit 6 = false ∧
      s'.built.plan.flags.val.testBit 7 = false := by
  have hlow : s'.built.plan.flags.val < 32 := by
    rcases C.ready.planner_source with ⟨source, _, _, hpl⟩ | ⟨_, hfl, _, _⟩
    · exact plan_low _ _ _ _ source s'.built.plan hpl
    · rw [hfl]; simp only [arrive.ACK]; decide
  exact ⟨Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega),
    Nat.testBit_lt_two_pow (by omega)⟩

/-! ## The urgent field on the wire -/

section Wire

open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-- `outgoing` writes the urgent field `min(SND.UP - SEG.SEQ, 65535)` under the URG guard, and 0
otherwise (output.rs). -/
theorem outgoing_urgent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.urgent.val = if (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) then
      min (c.incarnation.send_cold.urgent.val - pl.seq.val) 65535 else 0 := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
  have hc1 : c1 = c := by
    split at hack
    · obtain ⟨_, _, hack⟩ := bind_ok_inv hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
    · exact (Prod.mk.inj (ok_inj hack)).1.symm
  subst c1
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e, ecn_on⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e1, ecn_en⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s0, fl0⟩, hs0, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hs0u : s0 = c.incarnation.send := by
    split at hs0
    · obtain ⟨_, _, hs0⟩ := bind_ok_inv hs0
      exact (Prod.mk.inj (ok_inj hs0)).1.symm
    · split at hs0
      · obtain ⟨_, _, hs0⟩ := bind_ok_inv hs0
        obtain ⟨_, _, hs0⟩ := bind_ok_inv hs0
        exact (Prod.mk.inj (ok_inj hs0)).1.symm
      · exact (Prod.mk.inj (ok_inj hs0)).1.symm
  subst s0
  obtain ⟨⟨fl1, urg⟩, hfl1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  dsimp only
  have hsyn : (pl.flags &&& arrive.SYN != 0#u8) = pl.flags.val.testBit 1 := by
    have h2 : (arrive.SYN : U8).val = 2 ^ 1 := by simp [arrive.SYN]
    cases hb : pl.flags.val.testBit 1
    · simp only [bne_eq_false_iff_eq]
      apply UScalar.val_eq_imp_iff.mpr
      rw [UScalar.val_and, h2, Nat.and_two_pow, hb]; rfl
    · simp only [bne_iff_ne, ne_eq]
      intro e
      have := congrArg UScalar.val e
      rw [UScalar.val_and, h2, Nat.and_two_pow, hb] at this
      simp at this
  have hcond : (c.incarnation.send_cold.urgent_active && decide ¬(pl.flags &&& arrive.SYN != 0#u8) = true &&
        decide (pl.seq ≥ c.incarnation.send.una) && decide (c.incarnation.send_cold.urgent > pl.seq)) =
      (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) := by
    rw [hsyn]
    simp only [Bool.not_eq_true, TcpLayerTopTimersTickRow.uscalar_ge_iff,
      TcpLayerTopTimersTickRow.uscalar_gt_iff]
    cases pl.flags.val.testBit 1 <;> simp
  rw [hcond] at hfl1
  cases hc : (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) with
  | true =>
    simp only [hc, ↓reduceIte] at hfl1
    obtain ⟨d, hd, hfl1⟩ := bind_ok_inv hfl1
    obtain ⟨m, hm, hfl1⟩ := bind_ok_inv hfl1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl1)
    have hdv := (sub_ok _ _ _ hd).2
    have hmv := TcpLayerCongestion.min64_val hm
    simp only [↓reduceIte]
    rw [UScalar.cast_val_eq, hmv, hdv]
    have h65 : min (c.incarnation.send_cold.urgent.val - pl.seq.val) (65535#u64 : U64).val ≤ 65535 :=
      min_le_right _ _
    simp only [UScalarTy.numBits] at h65 ⊢
    exact Nat.mod_eq_of_lt (by omega)
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hfl1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl1)
    rfl

/-- Copy of the private `TcpLayerTopTimersRowEmitActive.finish_write_segOf_eq`: the octets `write`
finishes are the encoding of `segOf o`. -/
private theorem finish_write_segOf_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (pay : List U8),
      Encodes (rowNet c.ends.network)
        (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
        (tcpOcts out'.val) := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hmid_facts : ∃ (s4 : Slice U8),
      out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3); subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid); subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _; rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨_, _, _, hs4l, hsum1⟩ :=
        TcpLayerSegmentOut.copy_text_facts iR iM eR eM _ _ _ _ _ _
          (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base,
          CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l,
          List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      exact ⟨s4, hout2, hs4len, hsum1⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid); subst e1 e2
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨(Std.Array.empty U8).to_slice, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
  obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5); subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := TcpLayerSegmentOut.seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16 : (16#usize : Usize).val = 16 := rfl
  have hbh20 : 20 ≤ b.header.val := by
    have hlen := hhl.2.2.1
    rw [Slice.len_val] at hlen
    have hs1v : s1.val.length = b.header.val := hs1l
    omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      show (16#usize : Usize).val + 2 ≤ s2.val.length
      rw [h16, hs2l]; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  refine ⟨s4.val, ?_⟩
  rw [hout3, henc]
  have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
  simp only [List.append_nil, List.length_nil] at hal
  apply WireRoundTrip.encode_encodes
  · refine ⟨?_, ?_⟩
    · intro x hxm
      simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
      exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
    · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
  · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length, fixedHeaderLen]
    rw [hal, hs4len, ← hnet_eq]
    exact Nat.le_trans (by omega) hmax_opt

/-- The urgent field `write` puts on the wire: `outgoing`'s on the full-header path, and 0 on the
established fast path, where no urgent data is pending (`ColdTxSound`). -/
theorem write_urgent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    seg.header.urgent.toNat = if (c.incarnation.send_cold.urgent_active && !b.plan.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ b.plan.seq.val) &&
        decide (b.plan.seq.val < c.incarnation.send_cold.urgent.val)) then
      min (c.incarnation.send_cold.urgent.val - b.plan.seq.val) 65535 else 0 := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM c b.plan b
        ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1; have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le; omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h := hwr
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
      b.plan.text.val % 2 ^ System.Platform.numBits := by rw [UScalar.cast_val_eq]; rfl
  generalize UScalar.cast UScalarTy.Usize b.plan.text = text at h htv
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hol : out.length = b.header.val + text.val := by
    have : (↑out : List U8).length = i1.val := by simpa using hne
    show out.val.length = _; rw [this, hi1v]
  obtain ⟨nf, hnf, h⟩ := bind_ok_inv h
  split at h
  · -- Full-header path (`begin_syn` -> `outgoing` -> `segment.begin`).
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    unfold output.Conn.begin_syn at hbeg
    obtain ⟨o, ho, hbeg⟩ := bind_ok_inv hbeg
    simp only [lift, bind_ok] at hbeg
    have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
      (Std.Array.empty U8).to_slice s1' text)
    rw [hbeg] at hr0; obtain rfl := ok_inj hr0
    simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    rw [← outgoing_urgent iR iM eR eM c b.plan b.window o ho]
    simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]
  · -- Fast established path: no SYN and no cold TX feature, so no urgent data is pending.
    rename_i hfast
    have hnf_f : nf = false := Bool.eq_false_iff.mpr hfast
    unfold output.Conn.needs_full_header at hnf
    simp only [lift, bind_ok] at hnf
    have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
      (ok_inj hnf).trans hnf_f
    have hcm0 : (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      have h2 := (Bool.or_eq_false_iff.mp hor_f).2
      have heq := bne_eq_false_iff_eq.mp h2
      have hv := congrArg UScalar.val heq
      rwa [UScalar.val_and] at hv
    have hcold_f : coldTx c = false := by
      by_contra hne_c
      exact ready.cold_tx_sound (Bool.eq_true_of_not_eq_false hne_c) hcm0
    have hurg_f : c.incarnation.send_cold.urgent_active = false := by
      unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.2
    obtain ⟨⟨c1, ack⟩, hack, h⟩ := bind_ok_inv h
    have hc1_eq : c1 = c := by
      split at hack
      · obtain ⟨_, _, hack⟩ := bind_ok_inv hack; exact (Prod.mk.inj (ok_inj hack)).1.symm
      · exact (Prod.mk.inj (ok_inj hack)).1.symm
    rw [hc1_eq] at h
    obtain ⟨⟨st0, b_st⟩, hstb, h⟩ := bind_ok_inv h
    have hst0_eq : st0 = c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hstb <;>
        exact (Prod.mk.inj (ok_inj hstb)).1.symm
    have hc_st : { c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
      rw [hst0_eq]
    simp only [uncurry_apply_pair, hc_st] at h
    obtain ⟨timestamps, _, h⟩ := bind_ok_inv h
    obtain ⟨sq, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1, back⟩, hs1, h⟩ := bind_ok_inv h
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
    obtain ⟨⟨osum, s2⟩, hbeg, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp at h
    rename_i sum
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
      c.ends.network c.tx_base_sum pc c.tx_max_len
      c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1' text sum s2
      hpc hbs ready.tx_ok.2 hbeg
    obtain ⟨pay, hencs_s⟩ := finish_write_segOf_eq iR iM eR eM c b _ out out' s1' s2 back' text sum
      hol htv hsz hs1l hback hhl hs2v hhs h
    have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf _ [] pay) :=
      Except.ok.inj (hencs.1.symm.trans hencs_s.1)
    subst hseg_eq
    rw [hurg_f]
    simp [WireRoundTrip.sent, TcpSegmentRfc.segOf]

end Wire

/-- The urgent field `write` puts on the wire. -/
theorem urgent_field_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.header.urgent.toNat = if urgGuard row s'.built.plan then
      min (row.incarnation.send_cold.urgent.val - s'.built.plan.seq.val) 65535 else 0 :=
  write_urgent _ _ _ _ row s'.built hd.len out out' seg C.ready C.hspan C.hwr C.hencs

/-- The URG bit `write` puts on the wire is the guard. -/
theorem urg_bit_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.header.flags.urg = urgGuard row s'.built.plan := by
  obtain ⟨b5, b6, b7⟩ := plan_bits_of_ctx C
  obtain ⟨_, _, _, _, _, _, _, hurg⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
    s'.built hd.len out out' seg C.ready C.hspan b5 b6 b7 C.hwr C.hencs
  rw [hurg]; rfl

/-- The emitted text is under 65535 octets: header and text fit the 65535-octet segment, and the
header is at least 20 octets. -/
theorem text_lt_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    s'.built.plan.text.val < 65535 := by
  obtain ⟨_, htot, hmax, hfast, hfull⟩ := TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row
    s'.built.plan s'.built C.ready.cold_tx_sound C.ready.tx_ok C.ready.built_ok
  have hcast : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
    by_cases h0 : s'.built.plan.text.val = 0
    · rw [UScalar.cast_val_eq, h0]; simp
    · have hp := Nat.pos_of_ne_zero h0
      rw [UScalar.cast_val_eq]
      have h1 := (C.hspan hp).1
      have h2 := (C.hspan hp).2.1
      have h3 : row.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := row.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
  rw [hcast] at htot
  have hhdr : 20 ≤ s'.built.header.val := by
    have hnf : output.Conn.needs_full_header mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan =
        ok ((s'.built.plan.flags &&& arrive.SYN != 0#u8) ||
          (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) := by
      unfold output.Conn.needs_full_header; simp [lift]
    cases hb : ((s'.built.plan.flags &&& arrive.SYN != 0#u8) ||
        (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) with
    | false =>
      rw [hb] at hnf
      rw [hfast hnf]
      cases row.incarnation.agreed.stamps <;> simp
    | true =>
      rw [hb] at hnf
      obtain ⟨o, _, hl⟩ := hfull hnf
      simp only [TcpSegmentRfc.HlOut] at hl
      omega
  omega

/-- Under the urgent guard the segment is past ISS: a non-SYN segment at SND.UNA = ISS is not
planned while urgent octets are queued. -/
theorem seq_past_iss_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hg : urgGuard row s'.built.plan = true) :
    row.incarnation.send.iss.val + 1 ≤ s'.built.plan.seq.val := by
  have hg' := hg
  unfold urgGuard at hg'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨hact, hsyn1⟩, hge⟩, _⟩ := hg'
  by_contra hlt
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
  have hin : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have hseq_iss : s'.built.plan.seq.val = row.incarnation.send.iss.val := by omega
  have huna_v : row.incarnation.send.una.val = row.incarnation.send.iss.val := by omega
  have huna : row.send.una = row.send.iss := UScalar.val_eq_imp_iff.mpr huna_v
  -- With no octet queued the urgent end is not past SND.UNA = ISS, so URGENT is not pending.
  have empty : row.send_buffer.len = 0#usize → False := by
    intro hlen
    have hlen0 : row.send_buffer.len.val = 0 := by rw [hlen]; rfl
    have hurg := C.hrm0.urgent_sync C.hft
    have hbuf := (C.hrm0.send_buf_bytes C.hft).1
    cases huo : urgentEndOffset (entries inc.log) with
    | none =>
      rw [huo] at hurg
      have : row.incarnation.send_cold.urgent_active = false := hurg
      rw [hact] at this; cases this
    | some off =>
      rw [huo] at hurg
      have hpos := hurg.2.mp hact
      have hle := TcpLayerTopTimersOfferRow.urgentEndOffset_le_written _ off huo
      unfold written at hle
      rw [hbuf] at hle
      have hts : textStart row = row.send.iss.val + 1 := by
        unfold textStart
        change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) =
          row.incarnation.send.iss.val + 1
        omega
      rw [hts, hlen0] at hle
      omega
  have hst := (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 huna
  rcases hst with hss | hsr | hfw | hcl
  · have := (C.hff.synSent_only hss).2.2
    rw [hsyn1] at this; cases this
  · have htext0 : s'.built.plan.text = 0#u64 := C.hff.synRecv_no_text hsr
    have htext0v : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := by omega
    rcases C.hplan.2.2.2.1 (runsLaw laws) hiu hun hnm with ⟨_, hnext | htext | hfin⟩ | ⟨h1, h2, _, _⟩
    · have hni : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.val_eq_imp_iff.mpr (by omega)
      rcases C.hplan.2.2.2.2.2.2.1 hni with h | hmx
      · rw [hsyn1] at h; cases h
      · have hmi : row.incarnation.send.max = row.incarnation.send.iss := by
          rw [← hmx]; exact UScalar.val_eq_imp_iff.mpr hseq_iss
        have := C.hplan.2.2.2.2.2.2.2.1 hsr hmi huna hun hnm
        rw [hsyn1] at this; cases this
    · omega
    · have hb0 : s'.built.plan.flags.val.testBit 0 = true := by
        by_contra hb
        apply hfin
        apply UScalar.val_eq_imp_iff.mpr
        rw [UScalar.val_and]
        have h1 : (arrive.FIN : U8).val = 1 := by unfold arrive.FIN; rfl
        rw [h1, Nat.and_one_is_mod]
        simp only [Nat.testBit_zero, decide_eq_true_eq] at hb
        change _ = 0
        omega
      exact empty (C.hff.synRecv_fin_empty hsr hb0)
    · have h2v : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [h2]
      omega
  · exact empty (C.hrm0.syn_unacked_no_text C.hft huna hfw)
  · exact empty (C.hreads.closing_no_text hcl huna)

/-- `emitSendLocal`'s `sndUp` for the emitted segment. -/
theorem sndUp_eq_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).loc.sndUp =
      if urgGuard row s'.built.plan then
        if row.incarnation.send_cold.urgent.val -
            max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) < 2 ^ 31 then
          some (UInt32.ofNat row.incarnation.send_cold.urgent.val)
        else some (UInt32.ofNat (s'.built.plan.seq.val + 2 ^ 31 - 1))
      else none := by
  have hs : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 := C.hsyn
  change (emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg).sndUp = _
  unfold emitSendLocal urgGuard
  simp only [hs, Bool.and_assoc, Bool.decide_and]

theorem urgFlag_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
      ((emitTx s' row inc hd out' seg).seg.header.flags.urg = true ↔
        ∃ up, (emitTx s' row inc hd out' seg).loc.sndUp = some up ∧
          lt32 (emitTx s' row inc hd out' seg).seg.header.seq up = true) := by
  intro _
  change seg.header.flags.urg = true ↔ ∃ up, (emitTx s' row inc hd out' seg).loc.sndUp = some up ∧
    lt32 seg.header.seq up = true
  rw [urg_bit_of_ctx C, sndUp_eq_of_ctx C, C.hseq]
  cases hg : urgGuard row s'.built.plan with
  | false => simp
  | true =>
    have hp := seq_past_iss_of_ctx C hg
    have hlt : s'.built.plan.seq.val < row.incarnation.send_cold.urgent.val := by
      unfold urgGuard at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.2
    have hmax : max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) = s'.built.plan.seq.val :=
      max_eq_left hp
    simp only [hmax, ↓reduceIte, true_iff]
    split
    · exact ⟨_, rfl, lt32_ofNat_true hlt (by omega)⟩
    · exact ⟨_, rfl, lt32_ofNat_true (by omega) (by omega)⟩

theorem urgPointer_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ (up : UInt32),
      (emitTx s' row inc hd out' seg).loc.sndUp = some up →
        lt32 (emitTx s' row inc hd out' seg).seg.header.seq up = true →
          (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
            if (up - (emitTx s' row inc hd out' seg).seg.header.seq).toNat < 65536 then
              (emitTx s' row inc hd out' seg).seg.header.urgent.toNat =
                (up - (emitTx s' row inc hd out' seg).seg.header.seq).toNat
            else
              (List.length (emitTx s' row inc hd out' seg).seg.data +
                  if (emitTx s' row inc hd out' seg).seg.header.flags.syn = true then 1 else 0) <
                (emitTx s' row inc hd out' seg).seg.header.urgent.toNat := by
  intro up hup _ _
  change (if (up - seg.header.seq).toNat < 65536 then seg.header.urgent.toNat = (up - seg.header.seq).toNat
    else (seg.data.length + if seg.header.flags.syn = true then 1 else 0) < seg.header.urgent.toNat)
  rw [sndUp_eq_of_ctx C] at hup
  rw [urgent_field_of_ctx C, C.hseq, C.hdlen, C.hsyn]
  cases hg : urgGuard row s'.built.plan with
  | false => rw [hg] at hup; cases hup
  | true =>
    simp only [hg, ↓reduceIte] at hup
    have hp := seq_past_iss_of_ctx C hg
    have htext := text_lt_of_ctx C
    have hg' := hg
    unfold urgGuard at hg'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg'
    obtain ⟨⟨⟨_, hsyn1⟩, _⟩, hlt⟩ := hg'
    have hmax : max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) = s'.built.plan.seq.val :=
      max_eq_left hp
    simp only [hmax] at hup
    simp only [hsyn1, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    split at hup
    · obtain rfl := Option.some.inj hup
      rw [sub_ofNat_toNat hlt.le (by omega)]
      split
      · omega
      · omega
    · obtain rfl := Option.some.inj hup
      rw [sub_ofNat_toNat (by omega) (by omega)]
      split
      · omega
      · omega

end TcpLayerTopEmitSendHUrgFill

import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
/-! # The ACK stage's budget-gate fields (`TcpLayerTopAckStageGate`)

What the ACK stage of `arrive_ack_with` does to the row fields the fast-recovery budget gate
reads (`TcpLayerTopRowRecovery.FastGate`): the resend owed, SND.NXT, the Limited Transmit
credit and its `COLD_LIMITED` mask bit, and the RFC 5681 section 4.3 round budget
(`ep_seg_budget`, `ep_seg_sent`, `ep_partial`). Each lemma reads one native step from its run.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopAckStageGate

open TcpLayerArrive (ok_inj bind_ok_inv)

/-- The `COLD_LIMITED` bit of a row's cold mask. -/
abbrev limBit {B E : Type} (x : conn.Conn B E) : Nat := x.cold_mask.val &&& conn.COLD_LIMITED.val

/-- The `COLD_IW` bit of a row. -/
abbrev iwBit {B E : Type} (x : conn.Conn B E) : Nat :=
  x.incarnation.cold_mask.val &&& conn.COLD_IW.val

/-- A Limited Transmit credit is owed only with `COLD_LIMITED` set (`duplicate` sets both,
`clear_limited_transmit` clears both). -/
def LimitedMask {B E : Type} (x : conn.Conn B E) : Prop :=
  x.send_cold.limited_credit ≠ 0#u8 → limBit x ≠ 0

theorem LimitedMask.of_eq {B E : Type} {x d : conn.Conn B E} (h : LimitedMask x)
    (credit : d.send_cold.limited_credit = x.send_cold.limited_credit) (bit : limBit d = limBit x) :
    LimitedMask d := fun c => by rw [bit]; exact h (by rw [← credit]; exact c)

theorem LimitedMask.of_zero {B E : Type} {x : conn.Conn B E}
    (credit : x.send_cold.limited_credit = 0#u8) : LimitedMask x := fun c => absurd credit c

section Steps
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `refresh_cold_mask` keeps the `COLD_LIMITED` bit and every other field. -/
theorem refresh_gate (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ limBit d = limBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have sixteen : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  change m.val &&& conn.COLD_LIMITED.val = x.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rw [← sixteen, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- **`ep_round_check` with its reason.** Only the round's send count can change: it is kept,
or it is zero and either the round's last send was covered no sooner than `ep_min_until`, or
the repair is by SACK and the clock is at or past a finite round deadline. -/
theorem ep_round_check_reason {x d : conn.Conn B E} {covered : Bool}
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    d = { x with incarnation.send_cold :=
        { x.incarnation.send_cold with ep_seg_sent := d.incarnation.send_cold.ep_seg_sent } } ∧
      (d.incarnation.send_cold.ep_seg_sent = x.incarnation.send_cold.ep_seg_sent ∨
        (d.incarnation.send_cold.ep_seg_sent = 0#u64 ∧
          ((covered = true ∧ x.incarnation.send_cold.ep_min_until.val ≤ x.now.val) ∨
            (x.incarnation.congestion.repair = .Sack ∧
              x.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
              x.incarnation.send_cold.ep_round_until.val ≤ x.now.val)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨count, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM x d covered h
    rfl
  · unfold arrive.Conn.ep_round_check at h
    cases repair : x.incarnation.congestion.repair <;>
      rw [repair, bind_ok] at h <;> simp only [uncurry_apply_pair] at h <;>
      split at h <;> rw [← ok_inj h]
    · rename_i reset
      simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at reset
      exact Or.inr ⟨rfl, Or.inl ⟨reset.1, reset.2⟩⟩
    · exact Or.inl rfl
    · rename_i reset
      simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at reset
      rcases reset with ⟨cov, late⟩ | late
      · exact Or.inr ⟨rfl, Or.inl ⟨cov, late⟩⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, late⟩⟩
    · exact Or.inl rfl

theorem refresh_gate_iw (x d : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    ∃ m : U8, d = { x with incarnation.cold_mask := m } ∧ iwBit d = iwBit x := by
  obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM x d h
  have kept := TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_kept iR iM eR eM x m h
  refine ⟨m, rfl, ?_⟩
  have kv := congrArg UScalar.val kept
  rw [UScalar.val_and, UScalar.val_and] at kv
  have eight : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
      conn.COLD_IW.val = conn.COLD_IW.val := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  change m.val &&& conn.COLD_IW.val = x.incarnation.cold_mask.val &&& conn.COLD_IW.val
  rw [← eight, ← Nat.and_assoc, ← Nat.and_assoc, kv]

/-- `ep_round_check` keeps the round's send count or restarts it. -/
theorem ep_round_check_gate (x d : conn.Conn B E) (covered : Bool)
    (h : arrive.Conn.ep_round_check iR iM eR eM x covered = ok d) :
    ∃ count : U64, d = { x with incarnation.send_cold.ep_seg_sent := count } ∧
      (count = x.send_cold.ep_seg_sent ∨ count = 0#u64) := by
  obtain ⟨shape, kept | ⟨zero, _⟩⟩ := ep_round_check_reason iR iM eR eM h
  · exact ⟨d.send_cold.ep_seg_sent, shape, Or.inl kept⟩
  · exact ⟨d.send_cold.ep_seg_sent, shape, Or.inr zero⟩

/-- **`ep_round_ack` with its reason**: `ep_round_check`, covered when the ACK is past the
round's last send. -/
theorem ep_round_ack_reason {x d : conn.Conn B E} {ack : U64}
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    d = { x with incarnation.send_cold :=
        { x.incarnation.send_cold with ep_seg_sent := d.incarnation.send_cold.ep_seg_sent } } ∧
      (d.incarnation.send_cold.ep_seg_sent = x.incarnation.send_cold.ep_seg_sent ∨
        (d.incarnation.send_cold.ep_seg_sent = 0#u64 ∧
          ((x.incarnation.send_cold.ep_last_seq.val < ack.val ∧
              x.incarnation.send_cold.ep_min_until.val ≤ x.now.val) ∨
            (x.incarnation.congestion.repair = .Sack ∧
              x.incarnation.send_cold.ep_round_until.val < seq.FAR.val ∧
              x.incarnation.send_cold.ep_round_until.val ≤ x.now.val)))) := by
  unfold arrive.Conn.ep_round_ack at h
  obtain ⟨shape, reason⟩ := ep_round_check_reason iR iM eR eM h
  refine ⟨shape, ?_⟩
  rcases reason with kept | ⟨zero, ⟨cov, late⟩ | timed⟩
  · exact Or.inl kept
  · exact Or.inr ⟨zero, Or.inl ⟨by simpa using cov, late⟩⟩
  · exact Or.inr ⟨zero, Or.inr timed⟩

theorem ep_round_ack_gate (x d : conn.Conn B E) (ack : U64)
    (h : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    ∃ count : U64, d = { x with incarnation.send_cold.ep_seg_sent := count } ∧
      (count = x.send_cold.ep_seg_sent ∨ count = 0#u64) := by
  unfold arrive.Conn.ep_round_ack at h
  exact ep_round_check_gate iR iM eR eM x d _ h

/-- `sack_recovery` (RFC 6675 section 5): a fast retransmit still owed stays owed, a lost
segment is owed only with the round's budget left, and nothing else the gate reads moves. -/
theorem sack_recovery_gate (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.send = x.send ∧ d.send_cold.limited_credit = x.send_cold.limited_credit ∧
      d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧
      d.send_cold.ep_partial = x.send_cold.ep_partial ∧ d.cold_mask = x.cold_mask ∧
      d.congestion.recovery = x.congestion.recovery ∧ d.congestion.recover = x.congestion.recover ∧
      d.congestion.repair = x.congestion.repair ∧
      (d.incarnation.resend = .First ↔ x.incarnation.resend = .First) ∧
      (d.incarnation.resend = .Lost →
        x.send_cold.ep_seg_sent.val < x.send_cold.ep_seg_budget.val) := by
  obtain ⟨r, cwnd, room, shape, -⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d h
  have resendFacts : (r = .First ↔ x.incarnation.resend = .First) ∧
      (r = .Lost → x.send_cold.ep_seg_sent.val < x.send_cold.ep_seg_budget.val) := by
    have hr : d.incarnation.resend = r := by rw [shape]
    rw [← hr]
    clear hr shape
    unfold arrive.Conn.sack_recovery at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    cases hres : x.incarnation.resend <;>
      simp only [hres, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    · by_cases over : x.incarnation.send_cold.ep_seg_sent >= x.incarnation.send_cold.ep_seg_budget
      · simp only [over, ↓reduceIte] at h
        rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
      · simp only [over, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            exact ⟨by simp [hres], fun _ => by
              have : ¬ (x.send_cold.ep_seg_budget.val ≤ x.send_cold.ep_seg_sent.val) := over
              omega⟩
    · rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
    · by_cases over : x.incarnation.send_cold.ep_seg_sent >= x.incarnation.send_cold.ep_seg_budget
      · simp only [over, ↓reduceIte] at h
        rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
      · simp only [over, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · rw [← ok_inj h]; exact ⟨by simp [hres], fun e => (by cases e)⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            exact ⟨by simp [hres], fun _ => by
              have : ¬ (x.send_cold.ep_seg_budget.val ≤ x.send_cold.ep_seg_sent.val) := over
              omega⟩
  subst shape
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, resendFacts.1, resendFacts.2⟩

/-- The step keeps every row field the gate reads. -/
structure Keeps (x d : conn.Conn B E) : Prop where
  send : d.send = x.send
  resend : d.incarnation.resend = x.incarnation.resend
  cold : d.send_cold = x.send_cold
  mask : d.cold_mask = x.cold_mask
  cong : d.congestion = x.congestion
  clock : d.now = x.now

theorem Keeps.refl (x : conn.Conn B E) : Keeps x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {x y z : conn.Conn B E} (h1 : Keeps x y) (h2 : Keeps y z) : Keeps x z :=
  ⟨h2.send.trans h1.send, h2.resend.trans h1.resend, h2.cold.trans h1.cold, h2.mask.trans h1.mask,
    h2.cong.trans h1.cong, h2.clock.trans h1.clock⟩

/-- The Limited Transmit credit and its mask bit kept, or the credit cleared. -/
def CB (x d : conn.Conn B E) : Prop :=
  (d.send_cold.limited_credit = x.send_cold.limited_credit ∧ limBit d = limBit x) ∨
    d.send_cold.limited_credit = 0#u8

theorem CB.refl (x : conn.Conn B E) : CB x x := Or.inl ⟨rfl, rfl⟩

theorem CB.trans {x y z : conn.Conn B E} (h1 : CB x y) (h2 : CB y z) : CB x z := by
  rcases h2 with ⟨c2, b2⟩ | z2
  · rcases h1 with ⟨c1, b1⟩ | z1
    · exact Or.inl ⟨c2.trans c1, b2.trans b1⟩
    · exact Or.inr (c2.trans z1)
  · exact Or.inr z2

theorem CB.of_keep {x d : conn.Conn B E}
    (credit : d.send_cold.limited_credit = x.send_cold.limited_credit) (mask : limBit d = limBit x) :
    CB x d := Or.inl ⟨credit, mask⟩

theorem CB.zero {x d : conn.Conn B E} (h : CB x d)
    (credit : x.send_cold.limited_credit = 0#u8) : d.send_cold.limited_credit = 0#u8 :=
  h.elim (fun kept => kept.1.trans credit) id

theorem Keeps.cb {x d : conn.Conn B E} (h : Keeps x d) : CB x d :=
  Or.inl ⟨by rw [h.cold], by unfold limBit; rw [h.mask]⟩

theorem CB.limited {x d : conn.Conn B E} (h : CB x d) (hx : LimitedMask x) : LimitedMask d := by
  rcases h with ⟨c, b⟩ | z
  · exact hx.of_eq c b
  · exact LimitedMask.of_zero z

theorem sample_keeps (x d : conn.Conn B E) (echo : U32)
    (h : arrive.Conn.sample iR iM eR eM x echo = ok d) : Keeps x d := by
  unfold arrive.Conn.sample at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_karn_keeps (x d : conn.Conn B E)
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok d) : Keeps x d := by
  unfold arrive.Conn.sample_karn at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := TcpLayerArrive.observe_rtt_result iR iM eR eM _ _ _ h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_from_ack_keeps (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : Keeps x d := by
  unfold arrive.Conn.sample_from_ack at h
  obtain ⟨⟨s, on⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · have k := sample_karn_keeps iR iM eR eM _ _ h
      refine Keeps.trans ?_ k
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at h
    cases hs : stamps with
    | none => rw [hs] at h; dsimp only at h; rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
      obtain ⟨v, echo⟩ := p
      rw [hs] at h; dsimp only at h
      have k := sample_keeps iR iM eR eM _ _ _ h
      refine Keeps.trans ?_ k
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem set_retransmit_keeps (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : Keeps x d := by
  unfold conn.Conn.set_retransmit at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem advance_una_cubic_keeps (x d : conn.Conn B E) (ack acked next : U64)
    (h : arrive.Conn.advance_una_cubic iR iM eR eM x ack acked next = ok d) :
    d.send = x.send ∧ d.incarnation.resend = x.incarnation.resend ∧ d.send_cold = x.send_cold ∧
      d.cold_mask = x.cold_mask := by
  unfold arrive.Conn.advance_una_cubic at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- ACK processing preserves the last send and the deadline of the current round. -/
structure RoundTiming (x d : conn.Conn B E) : Prop where
  last : d.send_cold.ep_last_seq = x.send_cold.ep_last_seq
  until_ : d.send_cold.ep_round_until = x.send_cold.ep_round_until

theorem RoundTiming.trans {x y z : conn.Conn B E} (first : RoundTiming x y)
    (second : RoundTiming y z) : RoundTiming x z :=
  ⟨second.last.trans first.last, second.until_.trans first.until_⟩

theorem Keeps.roundTiming {x d : conn.Conn B E} (kept : Keeps x d) : RoundTiming x d :=
  ⟨by rw [kept.cold], by rw [kept.cold]⟩

/-- A partial ACK keeps the round timing and resets the count only after coverage or expiry. -/
structure RoundFeedback (x d : conn.Conn B E) (ack : U64) : Prop where
  timing : RoundTiming x d
  count : d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧
      (x.send_cold.ep_last_seq.val < ack.val ∨
        (x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)))

theorem RoundFeedback.pre {x y d : conn.Conn B E} {ack : U64} (feedback : RoundFeedback y d ack)
    (timing : RoundTiming x y) (count : y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent)
    (clock : y.now = x.now) : RoundFeedback x d ack :=
  ⟨timing.trans feedback.timing, by
    rw [← count, ← timing.last, ← timing.until_, ← clock]
    exact feedback.count⟩

theorem RoundFeedback.post {x d e : conn.Conn B E} {ack : U64} (feedback : RoundFeedback x d ack)
    (timing : RoundTiming d e) (count : e.send_cold.ep_seg_sent = d.send_cold.ep_seg_sent) :
    RoundFeedback x e ack :=
  ⟨feedback.timing.trans timing, by rw [count]; exact feedback.count⟩

theorem ep_round_ack_feedback (x d : conn.Conn B E) (ack : U64)
    (run : arrive.Conn.ep_round_ack iR iM eR eM x ack = ok d) :
    RoundFeedback x d ack := by
  obtain ⟨shape, reason⟩ := ep_round_ack_reason iR iM eR eM run
  refine ⟨⟨by rw [shape], by rw [shape]⟩, ?_⟩
  rcases reason with kept | ⟨zero, ⟨covered, _⟩ | ⟨_, finite, expired⟩⟩
  · exact Or.inl kept
  · exact Or.inr ⟨zero, Or.inl covered⟩
  · exact Or.inr ⟨zero, Or.inr ⟨finite, expired⟩⟩

/-- `clear_limited_transmit` clears the credit with its bit, or changes nothing. -/
theorem clear_limited_gate (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    d.send = x.send ∧ d.incarnation.resend = x.incarnation.resend ∧ d.congestion = x.congestion ∧
      d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧
      d.send_cold.ep_partial = x.send_cold.ep_partial ∧ CB x d ∧ RoundTiming x d ∧ d.now = x.now := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, ⟨rfl, rfl⟩, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, CB.refl _, ⟨rfl, rfl⟩, rfl⟩

theorem clear_limited_iw (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    iwBit d = iwBit x := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
    change (x.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED).val &&& conn.COLD_IW.val = iwBit x
    have preserved : (~~~conn.COLD_LIMITED).val &&& conn.COLD_IW.val = conn.COLD_IW.val := by
      unfold conn.COLD_LIMITED conn.COLD_IW
      decide
    rw [UScalar.val_and, Nat.and_assoc, preserved]
  · rw [← ok_inj h]

/-- `recovery_acked`: SND.NXT, the credit, its bit, the budget, the round's count and the
recovery state kept; in fast recovery a partial ACK without SACK records the partial ACK and owes
no lost segment, and with SACK the scoreboard's answer (`sack_recovery_gate`). -/
theorem recovery_acked_gate (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    d.send = x.send ∧ d.send_cold.limited_credit = x.send_cold.limited_credit ∧
      d.cold_mask = x.cold_mask ∧
      d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
      d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧
      d.congestion.recovery = x.congestion.recovery ∧ d.congestion.recover = x.congestion.recover ∧
      d.congestion.repair = x.congestion.repair ∧
      (x.congestion.recovery = .Fast → x.congestion.repair = .Partial →
        d.send_cold.ep_partial = .Seen ∧ d.incarnation.resend ≠ .Lost) ∧
      (x.congestion.recovery = .Fast → x.congestion.repair = .Sack →
        d.send_cold.ep_partial = x.send_cold.ep_partial ∧
        (d.incarnation.resend = .First ↔ x.incarnation.resend = .First) ∧
        (d.incarnation.resend = .Lost →
          x.send_cold.ep_seg_sent.val < x.send_cold.ep_seg_budget.val)) := by
  obtain ⟨notFast, partialCase, sackCase⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hf : x.incarnation.congestion.recovery = .Fast
  · by_cases hp : x.incarnation.congestion.repair = .Partial
    · rw [partialCase hf hp]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, ?_⟩, fun _ e => ?_⟩
      · dsimp only
        split <;> intro e <;> cases e
      · rw [hp] at e; cases e
    · have hs : x.incarnation.congestion.repair = .Sack := by
        cases r : x.incarnation.congestion.repair
        · exact absurd r hp
        · rfl
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ :=
        sack_recovery_gate iR iM eR eM x d (sackCase hf hs)
      exact ⟨s1, s2, s6, s3, s4, s7, s8, s9, fun _ e => absurd e hp, fun _ _ => ⟨s5, s10, s11⟩⟩
  · rw [notFast hf]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun e => absurd e hf, fun e => absurd e hf⟩

theorem recovery_acked_timing (x d : conn.Conn B E)
    (run : arrive.Conn.recovery_acked iR iM eR eM x = ok d) : RoundTiming x d := by
  obtain ⟨slow, partialAck, sackAck⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d run
  by_cases fast : x.incarnation.congestion.recovery = .Fast
  · cases mode : x.incarnation.congestion.repair with
    | Partial => rw [partialAck fast mode]; exact ⟨rfl, rfl⟩
    | Sack =>
      obtain ⟨_, _, _, shape, _⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM x d
        (sackAck fast mode)
      rw [shape]
      exact ⟨rfl, rfl⟩
  · rw [slow fast]; exact ⟨rfl, rfl⟩

/-- A partial ACK in fast recovery: the budget kept, the round's count kept or restarted;
without SACK the partial ACK recorded and no lost segment owed; with SACK the scoreboard's
answer (a fast retransmit still owed stays owed, a lost segment only with budget left). Read on
the repair mode of the row after the step. -/
def FastAcked (x d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
  (d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64) ∧
  (d.congestion.repair = .Partial → d.send_cold.ep_partial = .Seen ∧ d.incarnation.resend ≠ .Lost) ∧
  (d.congestion.repair = .Sack → d.send_cold.ep_partial = x.send_cold.ep_partial ∧
    (d.incarnation.resend = .First ↔ x.incarnation.resend = .First) ∧
    (d.incarnation.resend = .Lost → d.send_cold.ep_seg_sent.val < d.send_cold.ep_seg_budget.val))

theorem FastAcked.post {x d e : conn.Conn B E} (h : FastAcked x d)
    (budget : e.send_cold.ep_seg_budget = d.send_cold.ep_seg_budget)
    (sent : e.send_cold.ep_seg_sent = d.send_cold.ep_seg_sent)
    (epPartial : e.send_cold.ep_partial = d.send_cold.ep_partial)
    (resend : e.incarnation.resend = d.incarnation.resend)
    (repair : e.congestion.repair = d.congestion.repair) : FastAcked x e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [budget]; exact h1, by rw [sent]; exact h2, fun p => ?_, fun p => ?_⟩
  · rw [repair] at p; rw [epPartial, resend]; exact h3 p
  · rw [repair] at p
    obtain ⟨a, b, c⟩ := h4 p
    exact ⟨by rw [epPartial]; exact a, by rw [resend]; exact b,
      fun l => by rw [sent, budget]; exact c (by rw [← resend]; exact l)⟩

/-- `recovery_acked` on a row in fast recovery whose budget, partial-ACK flag and resend are the
ones of `x` and whose round count is `x`'s or restarted. -/
theorem FastAcked.of_recovery_acked {x y d : conn.Conn B E}
    (budget : y.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget)
    (sent : y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ y.send_cold.ep_seg_sent = 0#u64)
    (epPartial : y.send_cold.ep_partial = x.send_cold.ep_partial)
    (resend : y.incarnation.resend = x.incarnation.resend)
    (fast : y.congestion.recovery = .Fast)
    (h : arrive.Conn.recovery_acked iR iM eR eM y = ok d) : FastAcked x d := by
  obtain ⟨-, -, -, a4, a5, -, -, a8, a9, a10⟩ := recovery_acked_gate iR iM eR eM y d h
  refine ⟨a4.trans budget, by rw [a5]; exact sent, fun p => a9 fast (a8 ▸ p), fun p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a10 fast (a8 ▸ p)
  exact ⟨b1.trans epPartial, b2.trans (by rw [resend]), fun l => by rw [a4, a5]; exact b3 l⟩

/-- `recovery_ack`, the hot path's ACK of new data in fast recovery. -/
theorem recovery_ack_gate (y d : conn.Conn B E) (acked ack : U64)
    (h : arrive.Conn.recovery_ack iR iM eR eM y acked ack = ok d) :
    d.send = y.send ∧ CB y d ∧
      (¬ y.congestion.recover.val < ack.val → d.congestion.recovery = .Fast → FastAcked y d ∧ RoundFeedback y d ack) ∧ iwBit d = iwBit y := by
  unfold arrive.Conn.recovery_ack at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_inv h
  have feedback := ep_round_ack_feedback iR iM eR eM y y1 ack hy1
  obtain ⟨cnt, rfl, hcnt⟩ := ep_round_ack_gate iR iM eR eM y y1 ack hy1
  obtain ⟨c, hc, h⟩ := bind_ok_inv h
  obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, -⟩ := recovery_acked_gate iR iM eR eM _ d1 hd1
  have pre : CB y d1 := CB.of_keep a2 (by unfold limBit; rw [a3])
  by_cases over : ack > y.incarnation.congestion.recover
  · simp only [over, ↓reduceIte] at h
    obtain ⟨fin, hfin, h⟩ := bind_ok_inv h
    obtain ⟨endEst, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM d1 fin ack hfin
    obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM _ d h
    obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d h
    exact ⟨a1, pre.trans (CB.of_keep rfl bit), fun notOver _ => absurd over notOver,
      iw.trans (congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) a3)⟩
  · simp only [over, ↓reduceIte] at h
    obtain rfl := (ok_inj h).symm
    refine ⟨a1, pre, fun _ fast => ?_, congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) a3⟩
    have repaired := recovery_acked_timing iR iM eR eM _ _ hd1
    refine ⟨?_, feedback.post ⟨repaired.last, repaired.until_⟩ a5⟩
    refine FastAcked.of_recovery_acked iR iM eR eM ?_ ?_ ?_ ?_ ?_ hd1
    · rfl
    · exact hcnt
    · rfl
    · rfl
    · exact a6.symm.trans fast

/-- `clear_limited_transmit` leaves no credit on a row whose credit implies its bit. -/
theorem clear_limited_zero (x d : conn.Conn B E) (hl : LimitedMask x)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    d.send_cold.limited_credit = 0#u8 := by
  unfold conn.Conn.clear_limited_transmit at h
  simp only [lift, bind_ok] at h
  split at h
  · rw [← ok_inj h]
  · rename_i nb
    rw [← ok_inj h]
    by_contra c
    apply hl c
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at nb
    have := congrArg UScalar.val nb
    rw [UScalar.val_and] at this
    exact this

/-- `advance_una_cold`, the cold path of an ACK of new data: SND.NXT kept, the credit cleared
when its cold-mask invariant holds, and a partial ACK in fast recovery as `FastAcked`. -/
theorem advance_una_cold_gate (y d : conn.Conn B E) (una ack acked : U64)
    (stamps : Option (U32 × U32)) (ece : Bool)
    (h : arrive.Conn.advance_una_cold iR iM eR eM y una ack acked stamps ece = ok d) :
    d.send = y.send ∧ CB y d ∧
      (y.congestion.recovery = .Fast → ¬ y.congestion.recover.val < ack.val →
        d.congestion.recovery = .Fast → FastAcked y d ∧ RoundFeedback y d ack) ∧
      (LimitedMask y → d.send_cold.limited_credit = 0#u8) ∧ iwBit d = iwBit y := by
  unfold arrive.Conn.advance_una_cold at h
  obtain ⟨cleared, clearRun, h⟩ := bind_ok_inv h
  obtain ⟨c1, c2, c3, c4, c5, c6, cb1, clearTiming, clearClock⟩ := clear_limited_gate iR iM eR eM y cleared clearRun
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨o, b1⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have k1 := sample_from_ack_keeps iR iM eR eM _ x1 stamps ack hx1
  have x1send : x1.send = y.send := k1.send.trans c1
  have x1resend : x1.incarnation.resend = y.incarnation.resend := k1.resend.trans c2
  have x1cong : x1.congestion = y.congestion := k1.cong.trans c3
  have x1budget : x1.send_cold.ep_seg_budget = y.send_cold.ep_seg_budget := by
    rw [k1.cold]; exact c4
  have x1sent : x1.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent := by rw [k1.cold]; exact c5
  have x1partial : x1.send_cold.ep_partial = y.send_cold.ep_partial := by rw [k1.cold]; exact c6
  have cbx1 : CB cleared x1 :=
    CB.of_keep (by rw [k1.cold]) (by unfold limBit; rw [k1.mask])
  obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
  have hr : r1 = x1.incarnation.congestion.recovery ∧
      (wf = true ↔ x1.incarnation.congestion.recovery = .Fast) := by
    cases hx : x1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
  obtain ⟨hr1, hwf⟩ := hr
  subst hr1
  dsimp only at h
  obtain ⟨x3, hx3, h⟩ := bind_ok_inv h
  have s3 : x3.send = x1.send ∧ x3.incarnation.resend = x1.incarnation.resend ∧
      x3.congestion = x1.congestion ∧ x3.cold_mask = x1.cold_mask ∧
      x3.send_cold.limited_credit = x1.send_cold.limited_credit ∧
      x3.send_cold.ep_seg_budget = x1.send_cold.ep_seg_budget ∧
      x3.send_cold.ep_partial = x1.send_cold.ep_partial ∧
      RoundFeedback x1 x3 ack := by
    split at hx3
    · have feedback := ep_round_ack_feedback iR iM eR eM x1 x3 ack hx3
      obtain ⟨cnt, rfl, _⟩ := ep_round_ack_gate iR iM eR eM _ x3 ack hx3
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, feedback⟩
    · rw [← ok_inj hx3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, Or.inl rfl⟩⟩
  obtain ⟨s3send, s3resend, s3cong, s3mask, s3credit, s3budget, s3partial, feedback⟩ := s3
  have s3sent := feedback.count
  have cbx3 : CB x1 x3 := CB.of_keep s3credit (by unfold limBit; rw [s3mask])
  obtain ⟨x4, hx4, h⟩ := bind_ok_inv h
  have s4 : x4.send = x3.send ∧ CB x3 x4 ∧
      (wf = true → ¬ x1.incarnation.congestion.recover.val < ack.val →
        x4.congestion.recovery = .Fast →
        ∃ y4 : conn.Conn B E, y4.send_cold = x3.send_cold ∧
          y4.incarnation.resend = x3.incarnation.resend ∧
          y4.congestion.recovery = .Fast ∧ arrive.Conn.recovery_acked iR iM eR eM y4 = ok x4) ∧
      x4.cold_mask = x3.cold_mask := by
    cases ece <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
    · obtain ⟨x5', hx5', hx4⟩ := bind_ok_inv hx4
      have k5 : x5'.send = x3.send ∧ x5'.incarnation.resend = x3.incarnation.resend ∧
          x5'.send_cold = x3.send_cold ∧ x5'.cold_mask = x3.cold_mask := by
        split at hx5'
        · obtain ⟨_, _, hx5'⟩ := bind_ok_inv hx5'
          rw [← ok_inj hx5']; exact ⟨rfl, rfl, rfl, rfl⟩
        · exact advance_una_cubic_keeps iR iM eR eM _ _ _ _ _ hx5'
      cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨k5.1, CB.of_keep (by rw [k5.2.2.1]) (by unfold limBit; rw [k5.2.2.2]),
          (fun e => by cases e), k5.2.2.2⟩
      · obtain ⟨a1, a2, a3, -, -, a6, -⟩ := recovery_acked_gate iR iM eR eM _ _ hx4
        exact ⟨a1.trans k5.1, CB.of_keep (by rw [a2, k5.2.2.1]) (by unfold limBit; rw [a3, k5.2.2.2]),
          fun _ _ fast => ⟨x5', k5.2.2.1, k5.2.1, a6.symm.trans fast, hx4⟩, a3.trans k5.2.2.2⟩
    · cases wf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx4
      · rw [← ok_inj hx4]
        exact ⟨rfl, CB.of_keep rfl rfl, (fun e => by cases e), rfl⟩
      · by_cases over : ack > x1.incarnation.congestion.recover
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          rw [← ok_inj hx4]
          exact ⟨rfl, CB.of_keep rfl rfl, fun _ notOver _ => absurd over notOver, rfl⟩
        · simp only [over, ↓reduceIte] at hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨_, _, hx4⟩ := bind_ok_inv hx4
          obtain ⟨a1, a2, a3, -, -, a6, -⟩ := recovery_acked_gate iR iM eR eM _ _ hx4
          exact ⟨a1, CB.of_keep a2 (by unfold limBit; rw [a3]),
            fun _ _ fast => by refine ⟨_, ?_, ?_, a6.symm.trans fast, hx4⟩ <;> rfl, a3⟩
  obtain ⟨s4send, cbx4, s4fast, s4mask⟩ := s4
  obtain ⟨x5, hx5, h⟩ := bind_ok_inv h
  have s5 : x5.send = x4.send ∧ CB x4 x5 ∧ x5.congestion.recovery = x4.congestion.recovery ∧
      (¬ (wf = true ∧ x1.incarnation.congestion.recover.val < ack.val) →
        x5.send_cold.ep_seg_budget = x4.send_cold.ep_seg_budget ∧
        x5.send_cold.ep_seg_sent = x4.send_cold.ep_seg_sent ∧
        x5.send_cold.ep_partial = x4.send_cold.ep_partial ∧
        x5.incarnation.resend = x4.incarnation.resend ∧
        x5.congestion.repair = x4.congestion.repair ∧ RoundTiming x4 x5) ∧ x5.cold_mask = x4.cold_mask := by
    split at hx5 <;> rename_i fin
    · obtain ⟨endEst, rfl, _⟩ := TcpLayerArrive.finish_fast_recovery_result iR iM eR eM x4 x5 ack hx5
      refine ⟨rfl, CB.of_keep rfl rfl, rfl, fun nf => absurd ?_ nf, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fin
      exact ⟨fin.1, fin.2⟩
    · obtain ⟨_, _, hx5⟩ := bind_ok_inv hx5
      rw [← ok_inj hx5]
      exact ⟨rfl, CB.of_keep rfl rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩, rfl⟩
  obtain ⟨s5send, cbx5, s5rec, s5keep, s5mask⟩ := s5
  obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM x5 d h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM x5 d h
  have remaining : CB cleared { x5 with incarnation.cold_mask := m } :=
    cbx1.trans (cbx3.trans (cbx4.trans (cbx5.trans (CB.of_keep rfl bit))))
  refine ⟨s5send.trans (s4send.trans (s3send.trans x1send)), cb1.trans remaining,
    fun fast notOver dfast => ?_,
    fun mask => remaining.zero (clear_limited_zero iR iM eR eM y cleared mask clearRun),
    iw.trans ?_⟩
  swap
  ·
    change x5.cold_mask.val &&& conn.COLD_IW.val = iwBit y
    rw [s5mask, s4mask, s3mask, k1.mask]
    exact clear_limited_iw iR iM eR eM y cleared clearRun
  have wft : wf = true := hwf.mpr ((congrArg congestion.Congestion.recovery x1cong).trans fast)
  have notOver1 : ¬ x1.incarnation.congestion.recover.val < ack.val := by
    have e := congrArg congestion.Congestion.recover x1cong
    intro o; exact notOver (by rw [← e]; exact o)
  obtain ⟨y4, y4cold, y4resend, y4fast, y4run⟩ :=
    s4fast wft notOver1 (s5rec.symm.trans dfast)
  have y4sent : y4.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent ∨
      y4.send_cold.ep_seg_sent = 0#u64 := by
    rw [y4cold]
    rcases s3sent with e | ⟨e, _⟩
    · rw [e, x1sent]; exact Or.inl rfl
    · exact Or.inr e
  have fa := FastAcked.of_recovery_acked iR iM eR eM (x := y)
    (by rw [y4cold, s3budget, x1budget]) y4sent
    (by rw [y4cold, s3partial, x1partial]) (by rw [y4resend, s3resend, x1resend]) y4fast y4run
  obtain ⟨k1', k2', k3', k4', k5', timing⟩ := s5keep (fun ⟨_, o⟩ => notOver1 o)
  have repairedTiming := recovery_acked_timing iR iM eR eM _ _ y4run
  have repairedCount := (recovery_acked_gate iR iM eR eM _ _ y4run).2.2.2.2.1
  have sameTiming : RoundTiming x3 y4 := ⟨by rw [y4cold], by rw [y4cold]⟩
  have sameCount : y4.send_cold.ep_seg_sent = x3.send_cold.ep_seg_sent := by rw [y4cold]
  have sampleTiming : RoundTiming cleared x1 := ⟨k1.roundTiming.last, k1.roundTiming.until_⟩
  have checked := feedback.pre (clearTiming.trans sampleTiming) x1sent (k1.clock.trans clearClock)
  have repaired := checked.post (sameTiming.trans repairedTiming) (repairedCount.trans sameCount)
  exact ⟨fa.post k1' k2' k3' k4' k5', repaired.post ⟨timing.last, timing.until_⟩ k2'⟩

/-- The gate's fields include the send state, resend, cold mask, congestion state,
and the round's credit, budget, count, partial-ACK flag and timing. -/
def GateFields (x d : conn.Conn B E) : Prop :=
  d.send = x.send ∧ d.incarnation.resend = x.incarnation.resend ∧ d.cold_mask = x.cold_mask ∧
    d.congestion = x.congestion ∧ d.send_cold.limited_credit = x.send_cold.limited_credit ∧
    d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
    d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∧
    d.send_cold.ep_partial = x.send_cold.ep_partial ∧ RoundTiming x d

theorem Keeps.fields {x d : conn.Conn B E} (h : Keeps x d) : GateFields x d :=
  ⟨h.send, h.resend, h.mask, h.cong, by rw [h.cold], by rw [h.cold], by rw [h.cold], by rw [h.cold], h.roundTiming⟩

theorem GateFields.trans {x y z : conn.Conn B E} (h1 : GateFields x y) (h2 : GateFields y z) :
    GateFields x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, atime⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, btime⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, atime.trans btime⟩

theorem FastAcked.pre {x y d : conn.Conn B E} (h : FastAcked y d)
    (budget : y.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget)
    (sent : y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent)
    (epPartial : y.send_cold.ep_partial = x.send_cold.ep_partial)
    (resend : y.incarnation.resend = x.incarnation.resend) : FastAcked x d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans budget, by rw [← sent]; exact h2, h3, fun p => ?_⟩
  obtain ⟨a, b, c⟩ := h4 p
  exact ⟨a.trans epPartial, b.trans (by rw [resend]), c⟩

theorem FastAcked.post_fields {x d e : conn.Conn B E} (h : FastAcked x d) (k : GateFields d e) :
    FastAcked x e :=
  h.post k.2.2.2.2.2.1 k.2.2.2.2.2.2.1 k.2.2.2.2.2.2.2.1 k.2.1 (by rw [k.2.2.2.1])

/-- `left_handshake_edge` writes the RTT state and the `COLD_IW` bit: the gate's fields and the
`COLD_LIMITED` bit kept. -/
theorem left_handshake_gate (y d : conn.Conn B E) (una ack : U64)
    (h : arrive.Conn.left_handshake_edge iR iM eR eM y una ack = ok d) :
    d.send = y.send ∧ d.incarnation.resend = y.incarnation.resend ∧ d.send_cold = y.send_cold ∧
      d.congestion = y.congestion ∧ d.now = y.now ∧ limBit d = limBit y ∧
      (ack.val = y.send.iss.val + 1 → iwBit d = conn.COLD_IW.val) := by
  unfold arrive.Conn.left_handshake_edge at h
  obtain ⟨t, _, h⟩ := bind_ok_inv h
  obtain ⟨i, add, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  have hcb : ∀ b : Bool, (UScalar.cast_fromBool .U8 b).val ≤ 1 := by intro b; cases b <;> decide
  obtain ⟨i4', hi4', hi4v, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 (decide (ack = i))) 3#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  rw [hi4'] at hi4
  obtain rfl := ok_inj hi4
  have hsz : UScalar.size .U8 = 256 := by scalar_tac
  have hto : (3#i32).toNat = 3 := by decide
  have hi4c : i4'.val = 0 ∨ i4'.val = 8 := by
    rw [hi4v, hsz, hto, Nat.shiftLeft_eq]
    rcases (by have := hcb (decide (ack = i)); omega :
      (UScalar.cast_fromBool .U8 (decide (ack = i))).val = 0 ∨
      (UScalar.cast_fromBool .U8 (decide (ack = i))).val = 1) with h0 | h0 <;> rw [h0] <;> decide
  have hn : (~~~conn.COLD_IW : U8).val = 247 := by unfold conn.COLD_IW; decide
  have h16 : conn.COLD_LIMITED.val = 16 := by unfold conn.COLD_LIMITED; decide
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change ((y.incarnation.cold_mask &&& ~~~conn.COLD_IW) ||| i4').val &&& conn.COLD_LIMITED.val =
      y.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
    rw [UScalar.val_or, UScalar.val_and, hn, h16, Nat.and_or_distrib_right, Nat.and_assoc]
    rcases hi4c with e | e <;> rw [e] <;> simp
  · intro initial
    have iVal := TcpLayerScoreboard.add_ok _ _ _ add
    have same : ack = i := UScalar.eq_of_val_eq (by rw [initial, iVal]; rfl)
    have shifted : i4'.val = 8 := by
      rw [hi4v, hsz, hto, Nat.shiftLeft_eq, same, decide_eq_true (rfl : i = i)]
      decide
    have hw : conn.COLD_IW.val = 8 := by unfold conn.COLD_IW; decide
    change ((y.incarnation.cold_mask &&& ~~~conn.COLD_IW) ||| i4').val &&& conn.COLD_IW.val =
      conn.COLD_IW.val
    rw [UScalar.val_or, UScalar.val_and, hn, hw, Nat.and_or_distrib_right, Nat.and_assoc, shifted]
    simp

/-- `advance_una_inner`, an ACK of new data: SND.NXT moves up to the ACK, the credit is cleared
when its cold-mask invariant holds, and a partial ACK in fast recovery is `FastAcked`. -/
theorem advance_una_inner_gate (x d : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32))
    (ece : Bool) (h : arrive.Conn.advance_una_inner iR iM eR eM x ack stamps ece = ok d) :
    d.send.next = (if x.send.next < ack then ack else x.send.next) ∧ CB x d ∧
      (x.congestion.recovery = .Fast → ¬ x.congestion.recover.val < ack.val →
        d.congestion.recovery = .Fast → FastAcked x d ∧ RoundFeedback x d ack) ∧
      (LimitedMask x → d.send_cold.limited_credit = 0#u8) ∧
      (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit d = conn.COLD_IW.val) := by
  unfold arrive.Conn.advance_una_inner at h
  obtain ⟨⟨f, fa⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨edge, edgeRun, h⟩ := bind_ok_inv h
  have edgeVal := TcpLayerScoreboard.add_ok _ _ _ edgeRun
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v : i2 = (if x.send.next < ack then ack else x.send.next) := by
    split at hi2 <;> rename_i c <;> rw [← ok_inj hi2] <;> simp only [c, ↓reduceIte]
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have sy : y.send.next = i2 ∧ y.incarnation.resend = x.incarnation.resend ∧
      y.send_cold = x.send_cold ∧ y.congestion = x.congestion ∧ y.now = x.now ∧ limBit y = limBit x ∧
      (x.send.una.val < ack.val → ack.val = x.send.iss.val + 1 → iwBit y = conn.COLD_IW.val) := by
    split at hy
    · obtain ⟨a1, a2, a3, a4, a5, a6, iw⟩ := left_handshake_gate iR iM eR eM _ y _ _ hy
      exact ⟨by rw [a1], a2, a3, a4, a5, a6, fun _ initial => iw initial⟩
    · rename_i beyond
      rw [← ok_inj hy]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun advances initial => (beyond ?_).elim⟩
      change x.send.una.val ≤ edge.val
      have value : edge.val = x.send.iss.val + 1 := edgeVal
      omega
  obtain ⟨yn, yr, yc, ycg, yclock, yb, yIw⟩ := sy
  have cby : CB x y := CB.of_keep (by rw [yc]) yb
  obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
  have s1 : x1.send = y.send ∧ CB y x1 ∧
      (y.congestion.recovery = .Fast → ¬ y.congestion.recover.val < ack.val →
        x1.congestion.recovery = .Fast → FastAcked y x1 ∧ RoundFeedback y x1 ack) ∧
      (LimitedMask y → x1.send_cold.limited_credit = 0#u8) ∧ iwBit x1 = iwBit y := by
    split at hx1
    · exact advance_una_cold_gate iR iM eR eM y x1 _ ack _ stamps ece hx1
    · rename_i hot
      have maskZero : y.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
        by_contra nonzero
        exact hot (Bool.or_eq_true_iff.mpr (Or.inl (bne_iff_ne.mpr nonzero)))
      have intersection : (conn.COLD_RX ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val =
          conn.COLD_LIMITED.val := by
        unfold conn.COLD_RX conn.COLD_LIMITED
        decide
      have nativeZero := congrArg UScalar.val maskZero
      rw [UScalar.val_and] at nativeZero
      have bitZero : limBit y = 0 := by
        unfold limBit conn.Conn.cold_mask
        rw [← intersection, ← Nat.and_assoc, nativeZero]
        exact Nat.zero_and _
      have creditZero (limited : LimitedMask y) : y.send_cold.limited_credit = 0#u8 := by
        by_contra owes
        exact limited owes bitZero
      obtain ⟨x2, hx2, hx1⟩ := bind_ok_inv hx1
      have k2 := sample_from_ack_keeps iR iM eR eM y x2 stamps ack hx2
      obtain ⟨⟨r1, b⟩, hrb, hx1⟩ := bind_ok_inv hx1
      have hr : r1 = x2.incarnation.congestion.recovery ∧
          (b = true ↔ x2.incarnation.congestion.recovery = .Fast) := by
        cases hx : x2.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
      obtain ⟨hr1, hb⟩ := hr
      subst hr1
      simp only [uncurry_apply_pair] at hx1
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx1
      · obtain ⟨_, _, hx1⟩ := bind_ok_inv hx1
        rw [← ok_inj hx1]
        refine ⟨k2.send, k2.cb.trans (CB.of_keep rfl rfl), fun fast _ _ => ?_, k2.cb.zero ∘ creditZero, congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) k2.mask⟩
        exact absurd (hb.mpr ((congrArg congestion.Congestion.recovery k2.cong).trans fast)) (by simp)
      · obtain ⟨a1, a2, a3, aIw⟩ := recovery_ack_gate iR iM eR eM _ x1 _ ack hx1
        refine ⟨a1.trans k2.send, k2.cb.trans a2, fun _ notOver fast => ?_, (k2.cb.trans a2).zero ∘ creditZero,
          aIw.trans (congrArg (fun mask : U8 => mask.val &&& conn.COLD_IW.val) k2.mask)⟩
        have e := congrArg congestion.Congestion.recover k2.cong
        obtain ⟨ackedFast, feedback⟩ := a3 (fun o => notOver (by rw [← e]; exact o)) fast
        exact ⟨ackedFast.pre (by rw [k2.cold]) (by rw [k2.cold]) (by rw [k2.cold]) k2.resend,
          feedback.pre k2.roundTiming (by rw [k2.cold]) k2.clock⟩
  obtain ⟨s1send, cb1, s1fast, s1zero, s1Iw⟩ := s1
  have tail : GateFields x1 d := by
    split at h
    · split at h
      · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        refine GateFields.trans ?_
          (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
            rw [← ok_inj h]
            refine GateFields.trans ?_
              (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
          · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
        · obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
          rw [← ok_inj h]
          refine GateFields.trans ?_
            (GateFields.trans (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields ?_) <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨x2, hx2, h⟩ := bind_ok_inv h
      have k2 : GateFields x1 x2 := by
        split at hx2 <;> (try split at hx2) <;> (try split at hx2) <;> (try split at hx2) <;>
          first
          | (rw [← ok_inj hx2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩)
          | (refine GateFields.trans ?_ (set_retransmit_keeps iR iM eR eM _ x2 _ hx2).fields
             exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩)
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> (rw [← ok_inj h]; exact GateFields.trans k2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, timing⟩ := tail
  refine ⟨?_, cby.trans (cb1.trans (CB.of_keep t5 (by unfold limBit; rw [t3]))),
    fun fast notOver dfast => ?_, fun limited => t5.trans (s1zero (cby.limited limited)),
    fun advances initial => ?_⟩
  · rw [t1, s1send, yn, hi2v]
  · have yfast : y.congestion.recovery = .Fast := (congrArg congestion.Congestion.recovery ycg).trans fast
    have ynot : ¬ y.congestion.recover.val < ack.val := by
      have e := congrArg congestion.Congestion.recover ycg
      intro o; exact notOver (by rw [← e]; exact o)
    have x1fast : x1.congestion.recovery = .Fast := by rw [← t4]; exact dfast
    obtain ⟨ackedFast, feedback⟩ := s1fast yfast ynot x1fast
    exact ⟨(ackedFast.post t6 t7 t8 t2 (by rw [t4])).pre (by rw [yc]) (by rw [yc]) (by rw [yc]) yr,
      (feedback.post timing t7).pre ⟨by rw [yc], by rw [yc]⟩ (by rw [yc]) yclock⟩
  · change d.cold_mask.val &&& conn.COLD_IW.val = conn.COLD_IW.val
    rw [t3]
    exact s1Iw.trans (yIw advances initial)


/-- `init_recovery_budget`: a round budget of at least one segment, nothing sent in it yet, no
partial ACK seen. -/
theorem init_budget_gate (y d : conn.Conn B E) (fl una nx : U64)
    (h : arrive.Conn.init_recovery_budget iR iM eR eM y fl una nx = ok d) :
    d.send.next = y.send.next ∧ d.incarnation.resend = y.incarnation.resend ∧
      d.cold_mask = y.cold_mask ∧ d.congestion = y.congestion ∧
      d.send_cold.limited_credit = y.send_cold.limited_credit ∧
      0 < d.send_cold.ep_seg_budget.val ∧ d.send_cold.ep_seg_sent = 0#u64 ∧
      d.send_cold.ep_partial = .NotYet := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, finLen⟩, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨v, hv, hvv⟩ := TcpLayerTopCloseArriveAckSpec.seq_max64_spec i1 1#u64
  rw [hv] at hi2
  obtain rfl := ok_inj hi2
  rw [← ok_inj h]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  change 0 < v.val
  rw [hvv]
  have : (1#u64).val = 1 := rfl
  omega

/-- `cap_successive_loss` writes the congestion window and threshold only. -/
theorem cap_successive_loss_gate (y d : conn.Conn B E) (una pc ps : U64)
    (h : arrive.Conn.cap_successive_loss iR iM eR eM y una pc ps = ok d) :
    d.send = y.send ∧ d.incarnation.resend = y.incarnation.resend ∧ d.send_cold = y.send_cold ∧
      d.cold_mask = y.cold_mask ∧ d.congestion.recovery = y.congestion.recovery ∧
      d.congestion.repair = y.congestion.repair := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In fast recovery a duplicate ACK keeps the budget and the partial-ACK flag, keeps or
restarts the round's count, never adds a credit, keeps a fast retransmit owed and owes a lost
segment only with budget left (or as before). -/
def DupFast (x d : conn.Conn B E) : Prop :=
  d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget ∧
  d.send_cold.ep_partial = x.send_cold.ep_partial ∧ CB x d ∧
  (d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ x.congestion.repair = .Sack ∧
      x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)) ∧
  (d.incarnation.resend = .First ↔ x.incarnation.resend = .First) ∧
  (d.incarnation.resend = .Lost →
    d.send_cold.ep_seg_sent.val < d.send_cold.ep_seg_budget.val ∨ x.incarnation.resend = .Lost) ∧
  RoundTiming x d ∧ d.congestion.repair = x.congestion.repair ∧
  (x.congestion.repair = .Partial → d.incarnation.resend = x.incarnation.resend)

/-- The fresh episode of a loss entry: a fast retransmit owed, a round of at least one segment
with nothing sent, no partial ACK seen and no Limited Transmit credit. -/
def Entered (d : conn.Conn B E) : Prop :=
  d.incarnation.resend = .First ∧ d.send_cold.ep_seg_sent = 0#u64 ∧
  0 < d.send_cold.ep_seg_budget.val ∧ d.send_cold.ep_partial = .NotYet ∧
  d.send_cold.limited_credit = 0#u8

/-- The final scoreboard step of `duplicate` on a row in fast recovery with SACK, or nothing. -/
theorem DupFast.sack_step {x y d : conn.Conn B E} (h : DupFast x y)
    (sack : y.congestion.repair = .Sack)
    (run : arrive.Conn.sack_recovery iR iM eR eM y = ok d) : DupFast x d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := sack_recovery_gate iR iM eR eM y d run
  obtain ⟨b1, b2, b3, b4, b5, _, timing, mode, _⟩ := h
  obtain ⟨_, _, _, shape, _⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM y d run
  refine ⟨a3.trans b1, a5.trans b2, b3.trans (CB.of_keep a2 (by unfold limBit; rw [a6])),
    by rw [a4]; exact b4, a10.trans b5, fun l => Or.inl ?_,
    timing.trans ⟨by rw [shape], by rw [shape]⟩, a9.trans mode, ?_⟩
  · rw [a3, a4]; exact a11 l
  · intro partialRepair
    rw [mode, partialRepair] at sack
    cases sack

theorem Entered.sack_step {y d : conn.Conn B E} (h : Entered y)
    (run : arrive.Conn.sack_recovery iR iM eR eM y = ok d) : Entered d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := sack_recovery_gate iR iM eR eM y d run
  obtain ⟨b1, b2, b3, b4, b5⟩ := h
  exact ⟨a10.mpr b1, a4.trans b2, by rw [a3]; exact b3, a5.trans b4, a2.trans b5⟩

theorem DupFast.step {x y z : conn.Conn B E} (h : DupFast x y)
    (budget : z.send_cold.ep_seg_budget = y.send_cold.ep_seg_budget)
    (epPartial : z.send_cold.ep_partial = y.send_cold.ep_partial) (cb : CB y z)
    (sent : z.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent)
    (resend : z.incarnation.resend = y.incarnation.resend)
    (timing : RoundTiming y z) (mode : z.congestion.repair = y.congestion.repair) : DupFast x z := by
  obtain ⟨b1, b2, b3, b4, b5, b6, oldTiming, oldMode, stillOwed⟩ := h
  refine ⟨budget.trans b1, epPartial.trans b2, b3.trans cb, by rw [sent]; exact b4,
    by rw [resend]; exact b5, fun l => ?_, oldTiming.trans timing, mode.trans oldMode,
    fun partialRepair => resend.trans (stillOwed partialRepair)⟩
  rcases b6 (by rw [← resend]; exact l) with e | e
  · exact Or.inl (by rw [sent, budget]; exact e)
  · exact Or.inr e

/-- A duplicate that retains credit either bypassed duplicate counting on a window
change, or counted below three and carried new SACK information if SACK is on. -/
def DuplicateCredit (x d : conn.Conn B E) (window : U16) (newSack : Bool) : Prop :=
  d.send_cold.limited_credit ≠ 0#u8 →
    (¬ (x.has_rx_ack_window = true ∧ x.last_rx_ack_window = window) ∧
      d.send_cold.limited_credit = x.send_cold.limited_credit) ∨
    ((x.has_rx_ack_window = true ∧ x.last_rx_ack_window = window) ∧
      d.congestion.duplicate_acks.val < 3 ∧ (x.agreed.sack = .Off ∨ newSack = true))

/-- `duplicate`, a duplicate ACK (RFC 5681 section 3.2, RFC 6675 section 5): SND.NXT kept, the
credit and its bit in step (`LimitedMask`), in fast recovery `DupFast`, and a new fast recovery
`Entered`. -/
theorem duplicate_gate (x d : conn.Conn B E) (window : U16) (ece newSack : Bool)
    (hmss : x.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.duplicate iR iM eR eM x window ece newSack = ok d) :
    d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery = .Fast → DupFast x d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → Entered d) ∧
      (d.congestion.recovery ≠ .Fast →
        (iwBit d = iwBit x ∧ d.send_cold.iw_sent = x.send_cold.iw_sent) ∧
        DuplicateCredit x d window newSack) := by
  unfold arrive.Conn.duplicate at h
  obtain ⟨⟨r, fast⟩, hrf, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (fast = true ↔ x.incarnation.congestion.recovery = .Fast) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrf <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrf) <;> simp
  obtain ⟨hr1, hfa⟩ := hr
  subst hr1
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have g1 : ∃ cnt : U64, s1 = { x with incarnation.send_cold.ep_seg_sent := cnt } ∧
      (cnt = x.send_cold.ep_seg_sent ∨
        (cnt = 0#u64 ∧ x.congestion.repair = .Sack ∧
          x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)) := by
    cases fast <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    · exact ⟨x.send_cold.ep_seg_sent, (ok_inj hs1).symm, Or.inl rfl⟩
    · have checked : arrive.Conn.ep_round_check iR iM eR eM x false = ok s1 := hs1
      obtain ⟨shape, kept | ⟨zero, ⟨covered, _⟩ | elapsed⟩⟩ := ep_round_check_reason iR iM eR eM checked
      · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inl kept⟩
      · cases covered
      · exact ⟨s1.send_cold.ep_seg_sent, shape, Or.inr ⟨zero, elapsed⟩⟩
  obtain ⟨cnt, e1, hcnt⟩ := g1
  have fast1 : DupFast x s1 := by
    rw [e1]; exact ⟨rfl, rfl, CB.refl _, hcnt, Iff.rfl, fun l => Or.inr l, ⟨rfl, rfl⟩, rfl, fun _ => rfl⟩
  have s1rec : s1.congestion = x.congestion := by rw [e1]
  have s1next : s1.send.next = x.send.next := by rw [e1]
  have s1lim : LimitedMask x → LimitedMask s1 := fun hl => by rw [e1]; exact hl
  split at h
  · rename_i changedWindow
    obtain ⟨⟨r1, b⟩, hrb, h⟩ := bind_ok_inv h
    have hrb' : r1 = s1.incarnation.congestion.repair ∧
        (b = true ↔ s1.incarnation.congestion.repair = .Sack) := by
      cases hx : s1.incarnation.congestion.repair <;> rw [hx] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
    obtain ⟨hr2, hb⟩ := hrb'
    subst hr2
    simp only [uncurry_apply_pair] at h
    by_cases both : (fast && b) = true
    · simp only [both, ↓reduceIte] at h
      obtain ⟨ff, bb⟩ := (Bool.and_eq_true _ _).mp both
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := sack_recovery_gate iR iM eR eM _ d h
      refine ⟨by rw [a1]; exact s1next,
        fun hl => CB.limited (CB.of_keep a2 (by unfold limBit; rw [a6])) (s1lim hl),
        fun _ => fast1.sack_step iR iM eR eM (hb.mp bb) h, fun nf => absurd (hfa.mp ff) nf, ?_⟩
      intro nf
      exact (nf (a7.trans ((congrArg congestion.Congestion.recovery s1rec).trans
        (hfa.mp ff)))).elim
    · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      refine ⟨s1next, s1lim, fun _ => fast1, fun nf df => absurd (s1rec ▸ df) nf, ?_⟩
      intro _
      rw [e1]
      refine ⟨⟨rfl, rfl⟩, fun _ => Or.inl ⟨?_, rfl⟩⟩
      intro same
      have seen : s1.incarnation.has_rx_ack_window = true := by rw [e1]; exact same.1
      have last : s1.incarnation.last_rx_ack_window = window := by rw [e1]; exact same.2
      simp [seen, last] at changedWindow
  · rename_i sameWindow
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r1, wf⟩, hrw, h⟩ := bind_ok_inv h
    have hr' : r1 = s1.incarnation.congestion.recovery ∧
        (wf = true ↔ s1.incarnation.congestion.recovery = .Fast) := by
      cases hx : s1.incarnation.congestion.recovery <;> rw [hx] at hrw <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrw) <;> simp
    obtain ⟨hr1', hwf⟩ := hr'
    subst hr1'
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨sc, lf⟩, hsl, h⟩ := bind_ok_inv h
    have hsc : sc = s1.send_cold := by
      split at hsl
      · obtain ⟨_, _, hsl⟩ := bind_ok_inv hsl
        exact (Prod.mk.inj (ok_inj hsl)).1.symm
      · exact (Prod.mk.inj (ok_inj hsl)).1.symm
    subst hsc
    simp only [uncurry_apply_pair] at h
    have hmss1 : s1.incarnation.congestion.mss.val ≤ 65535 := by
      have e : s1.incarnation.congestion.mss.val = x.incarnation.congestion.mss.val :=
        congrArg (fun c : congestion.Congestion => c.mss.val) s1rec
      rw [e]; exact hmss
    obtain ⟨⟨c, c1, resend⟩, hcc, h⟩ := bind_ok_inv h
    have hres : (s1.incarnation.congestion.recovery = .Fast → resend ≠ .First) ∧
        (resend = .First → c.duplicate_acks.val = 3 ∧ c.recovery = .Fast) ∧
        (resend ≠ .First → c.recovery = s1.incarnation.congestion.recovery) ∧
        c.repair = s1.incarnation.congestion.repair := by
      split at hcc
      · obtain ⟨⟨cg, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec _ lf s1.incarnation.send.una
            s1.incarnation.send.max hmss1
        rw [hd'] at hd
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hd)
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩, fun e => (hkeep e).2, repair⟩
      · obtain ⟨⟨cg, cb, res⟩, hd, hcc⟩ := bind_ok_inv hcc
        obtain ⟨cg', cb', res', hd', -, -, repair, -, -, hiff, hfirst, hkeep, _⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec _ s1.incarnation.cc.cubic lf
            s1.incarnation.send.una s1.incarnation.send.max hmss1
        rw [hd'] at hd
        have t0 := ok_inj hd
        simp only [Prod.mk.injEq] at t0
        obtain ⟨rfl, rfl, rfl⟩ := t0
        have t := ok_inj hcc
        simp only [Prod.mk.injEq] at t
        obtain ⟨rfl, -, rfl⟩ := t
        exact ⟨fun f e => (hiff.mp e).1 f, fun e => ⟨(hfirst e).2.1, (hfirst e).1⟩, fun e => (hkeep e).2, repair⟩
    obtain ⟨resFast, resThree, resKeep, repair⟩ := hres
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    have hc2' : c2.duplicate_acks = c.duplicate_acks ∧ c2.recovery = c.recovery ∧ c2.repair = c.repair := by
      split at hc2
      · obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        rw [← ok_inj hc2]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj hc2]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
    have h2 : self2.send.next = s1.send.next ∧
        self2.incarnation.resend = s1.incarnation.resend ∧ self2.congestion = c2 ∧
        self2.send_cold.ep_seg_budget = s1.send_cold.ep_seg_budget ∧
        self2.send_cold.ep_seg_sent = s1.send_cold.ep_seg_sent ∧
        self2.send_cold.ep_partial = s1.send_cold.ep_partial ∧
        (LimitedMask s1 → LimitedMask self2) ∧
        (3 ≤ c2.duplicate_acks.val → self2.send_cold.limited_credit = 0#u8) ∧
        (wf = true → CB s1 self2) ∧ RoundTiming s1 self2 ∧
        iwBit self2 = iwBit s1 ∧ self2.send_cold.iw_sent = s1.send_cold.iw_sent ∧
        (self2.send_cold.limited_credit ≠ 0#u8 →
          self2.congestion.duplicate_acks.val < 3 ∧ (s1.agreed.sack = .Off ∨ newSack = true)) := by
      split at hself2
      · unfold conn.Conn.end_limited_credit at hself2
        rw [← ok_inj hself2]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero rfl, fun _ => rfl,
          fun _ => Or.inr rfl, ⟨rfl, rfl⟩, rfl, rfl, fun nonzero => (nonzero rfl).elim⟩
      · rename_i notThree
        obtain ⟨⟨sk, sb⟩, hsack, hself2⟩ := bind_ok_inv hself2
        have sackFields : sk = s1.agreed.sack ∧ (sb = true ↔ s1.agreed.sack = .Off) := by
          cases eq : s1.incarnation.agreed.sack <;> rw [eq] at hsack <;>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsack) <;> simp
        obtain ⟨rfl, sackOff⟩ := sackFields
        simp only [uncurry_apply_pair] at hself2
        obtain ⟨i, _, hself2⟩ := bind_ok_inv hself2
        obtain ⟨⟨i1, sk1, i2⟩, hii, hself2⟩ := bind_ok_inv hself2
        simp only [uncurry_apply_pair] at hself2
        rw [← ok_inj hself2]
        split at hii
        · rename_i cond
          obtain ⟨i3, hi3, hii⟩ := bind_ok_inv hii
          simp only [lift, bind_ok] at hii
          have e := ok_inj hii
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ?_, fun three => absurd three notThree,
            (fun wft => ?_), ⟨rfl, rfl⟩, ?_, rfl, fun _ => ⟨Nat.lt_of_not_ge notThree, ?_⟩⟩
          · change ((s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_LIMITED.val) ≠ 0
            have h16 : conn.COLD_LIMITED.val = 16 := by unfold conn.COLD_LIMITED; decide
            rw [UScalar.val_or, h16]
            intro e
            have := Nat.and_or_distrib_right s1.incarnation.cold_mask.val 16 16
            rw [e] at this
            simp at this
          · rw [wft] at cond
            simp at cond
          · change (s1.incarnation.cold_mask ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val
                = iwBit s1
            have disjoint : conn.COLD_LIMITED.val &&& conn.COLD_IW.val = 0 := by
              unfold conn.COLD_LIMITED conn.COLD_IW
              decide
            rw [UScalar.val_or, Nat.and_or_distrib_right, disjoint, Nat.or_zero]
          · simp only [Bool.and_eq_true, Bool.or_eq_true] at cond
            exact cond.1.1.2.imp sackOff.mp id
        · obtain ⟨b1, hb1, hii⟩ := bind_ok_inv hii
          obtain ⟨i3, hi3, hii⟩ := bind_ok_inv hii
          have e := ok_inj hii
          simp only [Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          split at hi3
          · rename_i keepsCredit
            obtain rfl := ok_inj hi3
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hl => hl.of_eq rfl rfl,
              fun three => absurd three notThree, fun _ => CB.of_keep rfl rfl, ⟨rfl, rfl⟩, rfl, rfl,
              fun _ => ⟨Nat.lt_of_not_ge notThree, by
                simp only [Bool.or_eq_true] at keepsCredit
                refine keepsCredit.imp (fun enabled => ?_) id
                cases setting : s1.incarnation.agreed.sack
                · rfl
                · rw [setting] at hb1
                  have impossible : false = true := (ok_inj hb1).trans enabled
                  cases impossible⟩⟩
          · obtain rfl := ok_inj hi3
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => LimitedMask.of_zero rfl,
              fun three => absurd three notThree, fun _ => Or.inr rfl, ⟨rfl, rfl⟩, rfl, rfl,
              fun nonzero => (nonzero rfl).elim⟩
    obtain ⟨n2, r2e, cg2, bud2, sent2, part2, lim2, zero2, cb2, timing2, iw2, iwSent2, credit2⟩ := h2
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbv : b = true ↔ resend = .First := by
      cases resend <;> simp at hb <;> subst hb <;> simp
    obtain ⟨self3, hself3, h⟩ := bind_ok_inv h
    have h3 : self3.send.next = s1.send.next ∧ (LimitedMask s1 → LimitedMask self3) ∧
        (resend ≠ .First → self3 = self2) ∧
        (resend = .First → wf = false → Entered self3 ∧
          self3.congestion.recovery = c2.recovery) := by
      split at hself3
      · rename_i bt
        have rf : resend = .First := hbv.mp bt
        have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        subst wff
        obtain ⟨self4, h4, hself3⟩ := bind_ok_inv hself3
        obtain ⟨c41, c42, c43, c44, c45, c46, cb4, _, _⟩ := clear_limited_gate iR iM eR eM _ self4 h4
        obtain ⟨self5, h5, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        obtain ⟨d51, d52, d53, d54, d55, d56, d57, d58⟩ := init_budget_gate iR iM eR eM _ self5 _ _ _ h5
        obtain ⟨self6, h6, hself3⟩ := bind_ok_inv hself3
        simp only [Bool.false_eq_true, ↓reduceIte] at h6
        obtain ⟨d61, d62, d63, d64, d65, d66⟩ := cap_successive_loss_gate iR iM eR eM _ self6 _ _ _ h6
        obtain ⟨self7, h7, hself3⟩ := bind_ok_inv hself3
        have k7 : self7.send = self6.send ∧ self7.send_cold = self6.send_cold ∧
            self7.congestion.recovery = self6.congestion.recovery := by
          split at h7
          · obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            simp only [lift, bind_ok] at h7
            obtain ⟨_, _, h7⟩ := bind_ok_inv h7
            rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
          · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨⟨e, b1⟩, _, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        obtain ⟨⟨s', es⟩, hses, hself3⟩ := bind_ok_inv hself3
        simp only [uncurry_apply_pair] at hself3
        have hs' : s' = self7.send := by
          split at hses <;> exact (Prod.mk.inj (ok_inj hses)).1.symm
        subst hs'
        obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ self3 hself3
        have credit2 : self2.send_cold.limited_credit = 0#u8 :=
          zero2 (by rw [hc2'.1, (resThree rf).1])
        have credit4 : self4.send_cold.limited_credit = 0#u8 := by
          rcases cb4 with ⟨e4, -⟩ | e4
          · rw [e4, credit2]
          · exact e4
        have sc7 : self7.send_cold = self6.send_cold := k7.2.1
        refine ⟨?_, fun _ => LimitedMask.of_zero ?_, fun nf => absurd rf nf, fun _ _ => ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
        · show self7.send.next = s1.send.next
          rw [k7.1, d61, d51]
          show self4.send.next = s1.send.next
          rw [c41, n2]
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d63, d55]; exact credit4
        · show self7.send_cold.ep_seg_sent = 0#u64
          rw [sc7, d63]; exact d57
        · show 0 < self7.send_cold.ep_seg_budget.val
          rw [sc7, d63]; exact d56
        · show self7.send_cold.ep_partial = .NotYet
          rw [sc7, d63]; exact d58
        · show self7.send_cold.limited_credit = 0#u8
          rw [sc7, d63, d55]; exact credit4
        · show self7.congestion.recovery = c2.recovery
          rw [k7.2.2, d65, d54]
          show self4.congestion.recovery = c2.recovery
          rw [c43, cg2]
      · rename_i bf
        rw [← ok_inj hself3]
        exact ⟨n2, lim2, fun _ => rfl, fun rf => absurd (hbv.mpr rf) bf⟩
    obtain ⟨n3, lim3, eq3, ent3⟩ := h3
    obtain ⟨⟨r2, b1⟩, hr2, h⟩ := bind_ok_inv h
    have hr2' : r2 = self3.incarnation.congestion.recovery ∧
        (b1 = true ↔ self3.incarnation.congestion.recovery = .Fast) := by
      cases hx : self3.incarnation.congestion.recovery <;> rw [hx] at hr2 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr2) <;> simp
    obtain ⟨hr2e, hFast⟩ := hr2'
    subst hr2e
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨r3, b2⟩, hr3, h⟩ := bind_ok_inv h
    have hr3' : r3 = self3.incarnation.congestion.repair ∧
        (b2 = true ↔ self3.incarnation.congestion.repair = .Sack) := by
      cases hx : self3.incarnation.congestion.repair <;> rw [hx] at hr3 <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr3) <;> simp
    obtain ⟨repairKind, isSack⟩ := hr3'
    subst repairKind
    simp only [uncurry_apply_pair] at h
    have fin : d.send.next = self3.send.next ∧ (LimitedMask self3 → LimitedMask d) ∧
        (∀ y, DupFast y self3 → DupFast y d) ∧ (Entered self3 → Entered d) ∧
        d.congestion.recovery = self3.congestion.recovery ∧ (d.congestion.recovery ≠ .Fast → d = self3) := by
      by_cases both : (b1 && b2) = true
      · simp only [both, ↓reduceIte] at h
        obtain ⟨a1, a2, -, -, -, a6, a7, -⟩ := sack_recovery_gate iR iM eR eM _ d h
        exact ⟨by rw [a1], fun hl => CB.limited (CB.of_keep a2 (by unfold limBit; rw [a6])) hl,
          fun _ hy => hy.sack_step iR iM eR eM (isSack.mp ((Bool.and_eq_true _ _).mp both).2) h, fun he => he.sack_step iR iM eR eM h, a7,
          fun nf => (nf (a7.trans (hFast.mp (by
            simp only [Bool.and_eq_true] at both
            exact both.1)))).elim⟩
      · simp only [both, Bool.false_eq_true, ↓reduceIte] at h
        rw [← ok_inj h]; exact ⟨rfl, id, fun _ hy => hy, id, rfl, fun _ => rfl⟩
    obtain ⟨fn, fl, fd, fe, frec, equal⟩ := fin
    have s1fast : x.incarnation.congestion.recovery = .Fast →
        s1.incarnation.congestion.recovery = .Fast := fun f =>
      (congrArg congestion.Congestion.recovery s1rec).trans f
    refine ⟨fn.trans (n3.trans s1next), fun hl => fl (lim3 (s1lim hl)), (fun xf => ?_),
      (fun xnf df => ?_), ?_⟩
    · have rnf := resFast (s1fast xf)
      apply fd x
      rw [eq3 rnf]
      exact fast1.step bud2 part2 (cb2 (hwf.mpr (s1fast xf))) sent2 r2e timing2
        (by rw [cg2, hc2'.2.2]; exact repair)
    · have s1nf : s1.incarnation.congestion.recovery ≠ .Fast := fun f =>
        xnf ((congrArg congestion.Congestion.recovery s1rec).symm.trans f)
      have f3 : self3.incarnation.congestion.recovery = .Fast := frec.symm.trans df
      by_cases rf : resend = .First
      · have wff : wf = false := by
          cases wf
          · rfl
          · exact absurd (hwf.mp rfl) s1nf
        exact fe (ent3 rf wff).1
      · rw [eq3 rf] at f3
        have : self2.incarnation.congestion.recovery = s1.incarnation.congestion.recovery := by
          rw [show self2.incarnation.congestion = c2 from cg2, hc2'.2.1, resKeep rf]
        exact absurd (this.symm.trans f3) s1nf
    · intro nf
      have notFirst : resend ≠ .First := by
        intro rf
        have notFast : wf = false := by
          cases wf
          · rfl
          · exact absurd rf (resFast (hwf.mp rfl))
        exact nf (frec.trans ((ent3 rf notFast).2.trans
          (hc2'.2.1.trans (resThree rf).2)))
      rw [equal nf, eq3 notFirst]
      refine ⟨by rw [iw2, iwSent2, e1]; exact ⟨rfl, rfl⟩, fun credit => Or.inr ⟨?_, ?_⟩⟩
      · have known : s1.has_rx_ack_window = true ∧ s1.last_rx_ack_window = window := by
          constructor
          · by_contra unseen
            exact sameWindow (Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true unseen)))
          · by_contra different
            exact sameWindow (Bool.or_eq_true_iff.mpr (Or.inr (bne_iff_ne.mpr different)))
        rw [e1] at known
        exact known
      · obtain ⟨counted, sack⟩ := credit2 credit
        rw [e1] at sack
        exact ⟨counted, sack⟩


/-- `enter_sack_recovery` (RFC 6675 section 5): SND.NXT kept, the credit in step with its bit,
and a new fast recovery `Entered` (the credit cleared by `clear_limited_transmit`). -/
theorem enter_sack_gate (x d : conn.Conn B E) (ece adv : Bool)
    (h : arrive.Conn.enter_sack_recovery iR iM eR eM x ece adv = ok d) :
    d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → LimitedMask x →
        Entered d) := by
  unfold arrive.Conn.enter_sack_recovery at h
  obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r = x.incarnation.congestion.recovery ∧
      (b = true ↔ x.incarnation.congestion.recovery = .None) := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> simp
  obtain ⟨hr1, hb⟩ := hr
  subst hr1
  have same : d = x → d.send.next = x.send.next ∧ (LimitedMask x → LimitedMask d) ∧
      (x.congestion.recovery ≠ .Fast → d.congestion.recovery = .Fast → LimitedMask x →
        Entered d) := fun e => by
    subst e; exact ⟨rfl, id, fun nf f => absurd f nf⟩
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact same (ok_inj h).symm
  obtain ⟨i, _, h⟩ := bind_ok_inv h
  split at h
  · exact same (ok_inj h).symm
  split at h
  · exact same (ok_inj h).symm
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  split at h
  · exact same (ok_inj h).symm
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  obtain ⟨flight, _, h⟩ := bind_ok_inv h
  obtain ⟨df, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨c, c1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨c2, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, h1, h⟩ := bind_ok_inv h
  obtain ⟨d11, d12, d13, d14, -, -⟩ := cap_successive_loss_gate iR iM eR eM _ self1 _ _ _ h1
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have k2 : self2.send = self1.send ∧ self2.send_cold = self1.send_cold ∧
      self2.cold_mask = self1.cold_mask := by
    split at h2
    · obtain ⟨_, _, h2⟩ := bind_ok_inv h2
      rw [← ok_inj h2]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj h2]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨self3, h3, h⟩ := bind_ok_inv h
  obtain ⟨c31, -, -, -, -, -, -, _, _⟩ := clear_limited_gate iR iM eR eM _ self3 h3
  obtain ⟨i2, _, h⟩ := bind_ok_inv h
  obtain ⟨self4, h4, h⟩ := bind_ok_inv h
  obtain ⟨d41, d42, d43, d44, d45, d46, d47, d48⟩ := init_budget_gate iR iM eR eM _ self4 _ _ _ h4
  obtain ⟨⟨e, b1⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨es, _, h⟩ := bind_ok_inv h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM _ d h
  have lim2 : LimitedMask x → LimitedMask self2 := fun hl => by
    refine hl.of_eq ?_ ?_
    · rw [k2.2.1, d13]
    · unfold limBit; rw [k2.2.2, d14]
  have zero3 : LimitedMask x → self3.send_cold.limited_credit = 0#u8 := fun hl =>
    clear_limited_zero iR iM eR eM _ self3 (lim2 hl) h3
  refine ⟨?_, fun hl => LimitedMask.of_zero ?_, fun _ _ hl => ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · show self4.send.next = x.send.next
    rw [d41]
    show self3.send.next = x.send.next
    rw [c31, k2.1, d11]
  · show self4.send_cold.limited_credit = 0#u8
    rw [d45]; exact zero3 hl
  · exact d47
  · exact d46
  · exact d48
  · show self4.send_cold.limited_credit = 0#u8
    rw [d45]; exact zero3 hl

/-- A step that leaves SND.NXT, the resend owed, the cold send fields, the `COLD_LIMITED` and `COLD_IW` bits,
and the congestion state as they were (window, timer and mask-summary writes). -/
def SideKeep (x d : conn.Conn B E) : Prop :=
  d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
    d.send_cold = x.send_cold ∧ limBit d = limBit x ∧ d.congestion = x.congestion ∧ iwBit d = iwBit x

theorem SideKeep.trans {x y z : conn.Conn B E} (h1 : SideKeep x y) (h2 : SideKeep y z) :
    SideKeep x z :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem SideKeep.of_refresh {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : SideKeep x d := by
  obtain ⟨_, _, iw⟩ := refresh_gate_iw iR iM eR eM x d h
  obtain ⟨m, rfl, bit⟩ := refresh_gate iR iM eR eM x d h
  exact ⟨rfl, rfl, rfl, bit, rfl, iw⟩

theorem zwp_acked_gate (x d : conn.Conn B E)
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) : SideKeep x d := by
  unfold alive.Conn.zwp_acked at h
  split at h
  · refine SideKeep.trans ?_ (SideKeep.of_refresh iR iM eR eM h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    refine SideKeep.trans ?_ (SideKeep.of_refresh iR iM eR eM h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem update_window_scaled_gate (x d : conn.Conn B E) (position ack window : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x position ack window = ok d) :
    SideKeep x d := by
  unfold arrive.Conn.update_window_scaled at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem take_window_gate (x d : conn.Conn B E) (position una ack window : U64)
    (h : arrive.Conn.take_window iR iM eR eM x position una ack window = ok d) :
    SideKeep x d := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have k := update_window_scaled_gate iR iM eR eM x y _ _ _ hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · refine k.trans (SideKeep.trans ?_ (zwp_acked_gate iR iM eR eM _ d h))
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact k.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact k

theorem handle_ece_gate (x d : conn.Conn B E)
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
      d.send_cold = x.send_cold ∧ limBit d = limBit x ∧ iwBit d = iwBit x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨x1, hx1, h⟩ := bind_ok_inv h
      have k1 : x1.send.next = x.send.next ∧ x1.incarnation.resend = x.incarnation.resend ∧
          x1.send_cold = x.send_cold ∧ limBit x1 = limBit x ∧ iwBit x1 = iwBit x := by
        split at hx1
        · have kk := set_retransmit_keeps iR iM eR eM _ _ _ hx1
          exact ⟨by rw [kk.send], by rw [kk.resend], by rw [kk.cold],
            by unfold limBit; rw [kk.mask],
            congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) kk.mask⟩
        · rw [← ok_inj hx1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      have k := SideKeep.of_refresh iR iM eR eM h
      exact ⟨k.1.trans k1.1, k.2.1.trans k1.2.1, k.2.2.1.trans k1.2.2.1,
        k.2.2.2.1.trans k1.2.2.2.1, k.2.2.2.2.2.trans k1.2.2.2.2⟩
    · obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
      have k := SideKeep.of_refresh iR iM eR eM h
      exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.2⟩

theorem ingest_loop_send (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (insp : Bool) (limit : Usize)
    (last : U64) : ∀ (n : Nat) (i : Usize) (r : assemble.Runs E) (cov l : Bool)
      (out : conn.Sending × assemble.Runs E × Bool × Bool),
      limit.val - i.val = n →
      arrive.Conn.ingest_sack_blocks_loop eR eM s r sack insp limit last cov i l = ok out →
      out.1 = s := by
  intro n
  induction n with
  | zero =>
    intro i r cov l out hn h
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    split at h
    · rename_i lt
      have : i.val < limit.val := lt
      omega
    · rw [← ok_inj h]
  | succ n ih =>
    intro i r cov l out hn h
    rw [arrive.Conn.ingest_sack_blocks_loop] at h
    by_cases lt : i < limit
    · simp only [lt, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨r1, c1, l1⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have lt' : i.val < limit.val := lt
      obtain ⟨i1', hi1', hv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          have := limit.hBounds; scalar_tac))
      rw [hi1'] at hi1
      obtain rfl := ok_inj hi1
      have hone : (1#usize).val = 1 := rfl
      exact ih i1' r1 c1 l1 out (by omega) h
    · simp only [lt, ↓reduceIte] at h
      rw [← ok_inj h]

theorem ingest_gate (x d : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (len : U8) (insp l : Bool)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM x sack len insp = ok (l, d)) :
    d.send.next = x.send.next ∧ d.incarnation.resend = x.incarnation.resend ∧
      d.send_cold = { x.send_cold with ep_seg_sent := d.send_cold.ep_seg_sent } ∧
      (d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ d.send_cold.ep_seg_sent = 0#u64) ∧
      limBit d = limBit x ∧ d.congestion = x.congestion ∧ iwBit d = iwBit x := by
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, r, cov, lr⟩, hloop, h⟩ := bind_ok_inv h
  have hs : s = x.incarnation.send :=
    ingest_loop_send eR eM x.incarnation.send sack insp limit _ _ 0#usize x.sacked false false _
      rfl hloop
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r1, b⟩, hrb, h⟩ := bind_ok_inv h
  have hr : r1 = x.incarnation.congestion.recovery := by
    cases hx : x.incarnation.congestion.recovery <;> rw [hx] at hrb <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;> rfl
  subst hr
  simp only [uncurry_apply_pair] at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  obtain ⟨y2, hy2, h⟩ := bind_ok_inv h
  obtain rfl := (Prod.mk.inj (ok_inj h)).2
  have k := SideKeep.of_refresh iR iM eR eM hy2
  have gy : y.send.next = x.send.next ∧ y.incarnation.resend = x.incarnation.resend ∧
      y.send_cold = { x.send_cold with ep_seg_sent := y.send_cold.ep_seg_sent } ∧
      (y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨ y.send_cold.ep_seg_sent = 0#u64) ∧
      limBit y = limBit x ∧ y.congestion = x.congestion ∧ iwBit y = iwBit x := by
    split at hy
    · obtain ⟨cnt, rfl, hc⟩ := ep_round_check_gate iR iM eR eM _ y _ hy
      exact ⟨rfl, rfl, rfl, hc, rfl, rfl, rfl⟩
    · rw [← ok_inj hy]; exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gy
  refine ⟨k.1.trans g1, k.2.1.trans g2, ?_, by rw [k.2.2.1]; exact g4, k.2.2.2.1.trans g5,
    k.2.2.2.2.1.trans g6, k.2.2.2.2.2.trans g7⟩
  rw [k.2.2.1]; exact g3

/-- A `Go` outcome of `after_ack` changes only the state (FIN-WAIT-2, TIME-WAIT), the timers and
the flags around them. -/
theorem after_ack_go_gate (r c2 : conn.Conn B E)
    (h : arrive.Conn.after_ack iR iM eR eM r = ok (.Go, c2)) :
    c2.send = r.send ∧ c2.incarnation.resend = r.incarnation.resend ∧ c2.send_cold = r.send_cold ∧
      c2.cold_mask = r.cold_mask ∧ c2.congestion = r.congestion ∧ c2.agreed = r.agreed ∧
      (c2.state = r.state ∨ c2.state = .FinWait2 ∨ c2.state = .TimeWait) := by
  obtain ⟨step, c', run, normal, finished⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM r
  rw [h] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  by_cases fin : (match r.incarnation.send.fin with
      | .Sent at' => r.incarnation.send.una.val > at'.val | _ => false)
  · obtain ⟨w1, cl, la, other⟩ := finished fin
    by_cases s1 : r.incarnation.state = .FinWait1
    · obtain ⟨-, off, on⟩ := w1 s1
      cases hi : r.incarnation.idle
      · rw [off hi]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
      · obtain ⟨idl, w, e, -⟩ := on hi
        rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inl rfl)⟩
    by_cases s2 : r.incarnation.state = .Closing
    · obtain ⟨-, tm, e, -⟩ := cl s2
      rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr (Or.inr rfl)⟩
    by_cases s3 : r.incarnation.state = .LastAck
    · exact absurd (la s3).1 (by intro e; cases e)
    · rw [(other s1 s2 s3).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [(normal fin).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

end Steps

end TcpLayerTopAckStageGate

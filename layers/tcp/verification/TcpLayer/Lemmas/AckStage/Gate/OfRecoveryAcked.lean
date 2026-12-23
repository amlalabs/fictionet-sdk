import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.ClearLimitedTransmit
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Lemmas.Congestion.HyStartOnly
import TcpLayer.Effect.Arrive.UpdateWindowScaled

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopAckStageGate

open TcpLayerArrive (ok_inj bind_ok_inv)

/-! # The ACK stage's budget-gate fields (`TcpLayerTopAckStageGate`)

What the ACK stage of `arrive_ack_with` does to the row fields the fast-recovery budget gate
reads (`TcpLayerTopRowRecovery.FastGate`): the resend owed, SND.NXT, the Limited Transmit
credit and its `COLD_LIMITED` mask bit, and the RFC 5681 section 4.3 round budget
(`ep_seg_budget`, `ep_seg_sent`, `ep_partial`). Each lemma reads one native step from its run.
-/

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
structure SackRecoveryGate (x d : conn.Conn B E) : Prop where
  send : d.send = x.send
  credit : d.send_cold.limited_credit = x.send_cold.limited_credit
  budget : d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget
  sent : d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent
  partial_ack : d.send_cold.ep_partial = x.send_cold.ep_partial
  mask : d.cold_mask = x.cold_mask
  recovery : d.congestion.recovery = x.congestion.recovery
  recover : d.congestion.recover = x.congestion.recover
  mode : d.congestion.repair = x.congestion.repair
  first_owed : d.incarnation.resend = .First ↔ x.incarnation.resend = .First
  lost_owed : d.incarnation.resend = .Lost →
    x.send_cold.ep_seg_sent.val < x.send_cold.ep_seg_budget.val

theorem sack_recovery_gate (x d : conn.Conn B E)
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    SackRecoveryGate x d := by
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
  exact {
    send := rfl, credit := rfl, budget := rfl, sent := rfl, partial_ack := rfl,
    mask := rfl, recovery := rfl, recover := rfl, mode := rfl,
    first_owed := resendFacts.1, lost_owed := resendFacts.2 }

/-- The step keeps every row field the gate reads. -/
structure Keeps (x d : conn.Conn B E) : Prop where
  send : d.send = x.send
  resend : d.incarnation.resend = x.incarnation.resend
  cold : d.send_cold = x.send_cold
  mask : d.cold_mask = x.cold_mask
  cong : d.congestion = x.congestion
  clock : d.now = x.now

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

/-- What an RTT sample keeps of the fields the gate reads: all of them but the congestion
state, where HyStart++ (RFC 9406) may change ssthresh and its own state only. -/
structure SampleKeeps (x d : conn.Conn B E) : Prop where
  send : d.send = x.send
  resend : d.incarnation.resend = x.incarnation.resend
  cold : d.send_cold = x.send_cold
  mask : d.cold_mask = x.cold_mask
  cong : TcpLayerCongestionHyStartOnly.HyStartOnly x.congestion d.congestion
  clock : d.now = x.now

theorem SampleKeeps.cb {x d : conn.Conn B E} (h : SampleKeeps x d) : CB x d :=
  Or.inl ⟨by rw [h.cold], by unfold limBit; rw [h.mask]⟩

theorem observe_rtt_keeps (x d : conn.Conn B E) (ob : fictionet_core.rtt.TcpSample) {r : U64}
    (h : arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d)) : SampleKeeps x d := by
  cases (TcpEffect.observe_rtt_effect iR iM eR eM x d ob r).mp h with
  | run => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sample_keeps (x d : conn.Conn B E) (echo : U32) {r : U64}
    (h : arrive.Conn.sample iR iM eR eM x echo = ok (r, d)) : SampleKeeps x d := by
  cases (TcpEffect.sample_effect iR iM eR eM x d echo r).mp h with
  | rejected => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | observed _ _ observe => exact observe_rtt_keeps iR iM eR eM _ _ _ observe

theorem sample_karn_keeps (x d : conn.Conn B E) {r : U64}
    (h : arrive.Conn.sample_karn iR iM eR eM x = ok (r, d)) : SampleKeeps x d := by
  cases (TcpEffect.sample_karn_effect iR iM eR eM x d r).mp h with
  | early => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | observed _ observe =>
    have k := observe_rtt_keeps iR iM eR eM _ _ _ observe
    exact ⟨k.send, k.resend, k.cold, k.mask, k.cong, k.clock⟩

/-- HyStart++'s round step of `sample_from_ack` changes only HyStart++'s state. -/
theorem rounded_keeps (x : conn.Conn B E) (ack : U64) (pass : Bool) :
    SampleKeeps x (TcpEffect.rounded x ack pass) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  unfold TcpEffect.rounded
  split
  · exact TcpLayerCongestionHyStartOnly.hyRound _ _ _
  · exact TcpLayerCongestionHyStartOnly.HyStartOnly.refl _

/-- HyStart++ counting a sample changes only HyStart++'s state. -/
theorem sampled_keeps (y : conn.Conn B E) (pass : Bool) (r : U64) :
    SampleKeeps y (TcpEffect.sampled y pass r) := by
  unfold TcpEffect.sampled
  split
  · exact ⟨rfl, rfl, rfl, rfl, TcpLayerCongestionHyStartOnly.hySampled _ _, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, TcpLayerCongestionHyStartOnly.HyStartOnly.refl _, rfl⟩

theorem SampleKeeps.trans {x y z : conn.Conn B E} (h1 : SampleKeeps x y) (h2 : SampleKeeps y z) :
    SampleKeeps x z :=
  ⟨h2.send.trans h1.send, h2.resend.trans h1.resend, h2.cold.trans h1.cold, h2.mask.trans h1.mask,
    h1.cong.trans h2.cong, h2.clock.trans h1.clock⟩

theorem sample_from_ack_keeps (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) : SampleKeeps x d := by
  cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | timed _ _ _ sample =>
    exact ((rounded_keeps x ack _).trans (sample_karn_keeps iR iM eR eM _ _ sample)).trans
      (sampled_keeps _ _ _)
  | echoed _ _ _ _ sample =>
    exact ((rounded_keeps x ack _).trans (sample_keeps iR iM eR eM _ _ _ sample)).trans
      (sampled_keeps _ _ _)
  | unechoed => exact rounded_keeps x ack _
  | untimed => exact rounded_keeps x ack _

theorem set_retransmit_keeps (x d : conn.Conn B E) (t : U64)
    (h : conn.Conn.set_retransmit iR iM eR eM x t = ok d) : Keeps x d := by
  rewrite [conn.Conn.set_retransmit_eq] at h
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

theorem SampleKeeps.roundTiming {x d : conn.Conn B E} (kept : SampleKeeps x d) : RoundTiming x d :=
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
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  rw [← ok_inj h]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl⟩, rfl⟩
  by_cases on : ((x.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true
  · exact Or.inr (ite_eq_left on)
  · exact Or.inl ⟨ite_eq_right on,
      congrArg (fun mask : U8 => mask.val &&& conn.COLD_LIMITED.val) (ite_eq_right on)⟩

theorem clear_limited_iw (x d : conn.Conn B E)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    iwBit d = iwBit x := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  rw [← ok_inj h]
  change (if ((x.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true then
    x.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED else x.incarnation.cold_mask).val &&&
      conn.COLD_IW.val = iwBit x
  split
  · have preserved : (~~~conn.COLD_LIMITED).val &&& conn.COLD_IW.val = conn.COLD_IW.val := by
      rewrite [conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
      decide
    rw [UScalar.val_and, Nat.and_assoc, preserved]
  · rfl

/-- `recovery_acked`: SND.NXT, the credit, its bit, the budget, the round's count and the
recovery state kept; in fast recovery a partial ACK without SACK records the partial ACK and owes
no lost segment, and with SACK the scoreboard's answer (`sack_recovery_gate`). -/
structure RecoveryAckedGate (x d : conn.Conn B E) : Prop where
  send : d.send = x.send
  credit : d.send_cold.limited_credit = x.send_cold.limited_credit
  mask : d.cold_mask = x.cold_mask
  budget : d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget
  sent : d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent
  recovery : d.congestion.recovery = x.congestion.recovery
  recover : d.congestion.recover = x.congestion.recover
  mode : d.congestion.repair = x.congestion.repair
  without_sack : x.congestion.recovery = .Fast → x.congestion.repair = .Partial →
    d.send_cold.ep_partial = .Seen ∧ d.incarnation.resend ≠ .Lost
  with_sack : x.congestion.recovery = .Fast → x.congestion.repair = .Sack →
    d.send_cold.ep_partial = x.send_cold.ep_partial ∧
    (d.incarnation.resend = .First ↔ x.incarnation.resend = .First) ∧
    (d.incarnation.resend = .Lost →
      x.send_cold.ep_seg_sent.val < x.send_cold.ep_seg_budget.val)

theorem recovery_acked_gate (x d : conn.Conn B E)
    (h : arrive.Conn.recovery_acked iR iM eR eM x = ok d) :
    RecoveryAckedGate x d := by
  obtain ⟨notFast, partialCase, sackCase⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM x d h
  by_cases hf : x.incarnation.congestion.recovery = .Fast
  · by_cases hp : x.incarnation.congestion.repair = .Partial
    · rw [partialCase hf hp]
      refine {
        send := rfl, credit := rfl, mask := rfl, budget := rfl, sent := rfl,
        recovery := rfl, recover := rfl, mode := rfl,
        without_sack := fun _ _ => ⟨rfl, ?_⟩, with_sack := fun _ e => ?_ }
      · dsimp only
        split <;> intro e <;> cases e
      · rw [hp] at e; cases e
    · have hs : x.incarnation.congestion.repair = .Sack := by
        cases r : x.incarnation.congestion.repair
        · exact absurd r hp
        · rfl
      have sackFacts := sack_recovery_gate iR iM eR eM x d (sackCase hf hs)
      exact {
        send := sackFacts.send, credit := sackFacts.credit, mask := sackFacts.mask,
        budget := sackFacts.budget, sent := sackFacts.sent,
        recovery := sackFacts.recovery, recover := sackFacts.recover, mode := sackFacts.mode,
        without_sack := fun _ e => absurd e hp,
        with_sack := fun _ _ => ⟨sackFacts.partial_ack, sackFacts.first_owed, sackFacts.lost_owed⟩ }
  · rw [notFast hf]
    exact {
      send := rfl, credit := rfl, mask := rfl, budget := rfl, sent := rfl,
      recovery := rfl, recover := rfl, mode := rfl,
      without_sack := fun e => absurd e hf, with_sack := fun e => absurd e hf }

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
  have ackFacts := recovery_acked_gate iR iM eR eM y d h
  refine ⟨ackFacts.budget.trans budget, by rw [ackFacts.sent]; exact sent, fun p => ackFacts.without_sack fast (ackFacts.mode ▸ p), fun p => ?_⟩
  obtain ⟨b1, b2, b3⟩ := ackFacts.with_sack fast (ackFacts.mode ▸ p)
  exact ⟨b1.trans epPartial, b2.trans (by rw [resend]), fun l => by rw [ackFacts.budget, ackFacts.sent]; exact b3 l⟩

/-- `clear_limited_transmit` leaves no credit on a row whose credit implies its bit. -/
theorem clear_limited_zero (x d : conn.Conn B E) (hl : LimitedMask x)
    (h : conn.Conn.clear_limited_transmit iR iM eR eM x = ok d) :
    d.send_cold.limited_credit = 0#u8 := by
  rewrite [conn.Conn.clear_limited_transmit_eq] at h
  rw [← ok_inj h]
  change (if ((x.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8) = true then 0#u8 else x.send_cold.limited_credit) = 0#u8
  split
  · rfl
  · rename_i nb
    by_contra c
    apply hl c
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at nb
    have := congrArg UScalar.val nb
    rw [UScalar.val_and] at this
    exact this

/-- The gate's fields include the send state, resend, cold mask, congestion state,
and the round's credit, budget, count, partial-ACK flag and timing. -/
structure GateFields (x d : conn.Conn B E) (ack : U64) : Prop where
  send : d.send = x.send
  /-- Cleared when `ack` reaches SND.MAX, kept otherwise. -/
  resend : d.incarnation.resend = if x.send.max.val ≤ ack.val then .No else x.incarnation.resend
  mask : d.cold_mask = x.cold_mask
  congestion : d.congestion = x.congestion
  credit : d.send_cold.limited_credit = x.send_cold.limited_credit
  budget : d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget
  sent : d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent
  partial_ack : d.send_cold.ep_partial = x.send_cold.ep_partial
  timing : RoundTiming x d

theorem Keeps.fields {x d : conn.Conn B E} {ack : U64} (h : Keeps x d)
    (below : ack.val < x.send.max.val) : GateFields x d ack :=
  { send := h.send, resend := by
      simp only [show ¬ x.send.max.val ≤ ack.val from Nat.not_le.mpr below, ↓reduceIte]
      exact h.resend,
    mask := h.mask, congestion := h.cong,
    credit := by rw [h.cold], budget := by rw [h.cold],
    sent := by rw [h.cold], partial_ack := by rw [h.cold], timing := h.roundTiming }

theorem GateFields.trans {x y z : conn.Conn B E} {ack : U64} (h1 : GateFields x y ack)
    (h2 : GateFields y z ack) : GateFields x z ack :=
  { send := h2.send.trans h1.send,
    resend := by
      rw [h2.resend, h1.send, h1.resend]
      by_cases c : x.send.max.val ≤ ack.val <;> simp [c],
    mask := h2.mask.trans h1.mask, congestion := h2.congestion.trans h1.congestion,
    credit := h2.credit.trans h1.credit, budget := h2.budget.trans h1.budget,
    sent := h2.sent.trans h1.sent, partial_ack := h2.partial_ack.trans h1.partial_ack,
    timing := h1.timing.trans h2.timing }

/-- A `GateFields` step followed by a step that keeps the gate's fields. -/
theorem GateFields.keeps {x y z : conn.Conn B E} {ack : U64} (h1 : GateFields x y ack)
    (h2 : Keeps y z) : GateFields x z ack :=
  { send := h2.send.trans h1.send, resend := h2.resend.trans h1.resend,
    mask := h2.mask.trans h1.mask, congestion := h2.cong.trans h1.congestion,
    credit := by rw [h2.cold]; exact h1.credit, budget := by rw [h2.cold]; exact h1.budget,
    sent := by rw [h2.cold]; exact h1.sent, partial_ack := by rw [h2.cold]; exact h1.partial_ack,
    timing := h1.timing.trans h2.roundTiming }

theorem FastAcked.pre {x y d : conn.Conn B E} (h : FastAcked y d)
    (budget : y.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget)
    (sent : y.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent)
    (epPartial : y.send_cold.ep_partial = x.send_cold.ep_partial)
    (resend : y.incarnation.resend = x.incarnation.resend) : FastAcked x d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans budget, by rw [← sent]; exact h2, h3, fun p => ?_⟩
  obtain ⟨a, b, c⟩ := h4 p
  exact ⟨a.trans epPartial, b.trans (by rw [resend]), c⟩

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
  have hn : (~~~conn.COLD_IW : U8).val = 247 := by rewrite [conn.COLD_IW_eq]; decide
  have h16 : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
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
    have hw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
    change ((y.incarnation.cold_mask &&& ~~~conn.COLD_IW) ||| i4').val &&& conn.COLD_IW.val =
      conn.COLD_IW.val
    rw [UScalar.val_or, UScalar.val_and, hn, hw, Nat.and_or_distrib_right, Nat.and_assoc, shifted]
    simp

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
  obtain ⟨v, hv, hvv⟩ := TcpEffect.max64_exists i1 1#u64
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
structure DupFast (x d : conn.Conn B E) : Prop where
  budget : d.send_cold.ep_seg_budget = x.send_cold.ep_seg_budget
  partial_ack : d.send_cold.ep_partial = x.send_cold.ep_partial
  credit : CB x d
  count : d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent ∨
    (d.send_cold.ep_seg_sent = 0#u64 ∧ x.congestion.repair = .Sack ∧
      x.send_cold.ep_round_until.val < seq.FAR.val ∧ x.send_cold.ep_round_until.val ≤ x.now.val)
  first_owed : d.incarnation.resend = .First ↔ x.incarnation.resend = .First
  lost_owed : d.incarnation.resend = .Lost →
    d.send_cold.ep_seg_sent.val < d.send_cold.ep_seg_budget.val ∨ x.incarnation.resend = .Lost
  timing : RoundTiming x d
  mode : d.congestion.repair = x.congestion.repair
  partial_owed : x.congestion.repair = .Partial → d.incarnation.resend = x.incarnation.resend

theorem DupFast.refl (x : conn.Conn B E) : DupFast x x :=
  { budget := rfl, partial_ack := rfl, credit := CB.refl x, count := Or.inl rfl,
    first_owed := Iff.rfl, lost_owed := Or.inr, timing := { last := rfl, until_ := rfl },
    mode := rfl, partial_owed := fun _ => rfl }

/-- The fresh episode of a loss entry: a fast retransmit owed, a round of at least one segment
with nothing sent, no partial ACK seen and no Limited Transmit credit. -/
structure Entered (d : conn.Conn B E) : Prop where
  first_owed : d.incarnation.resend = .First
  sent_zero : d.send_cold.ep_seg_sent = 0#u64
  budget_positive : 0 < d.send_cold.ep_seg_budget.val
  partial_unseen : d.send_cold.ep_partial = .NotYet
  credit_zero : d.send_cold.limited_credit = 0#u8

/-- The final scoreboard step of `duplicate` on a row in fast recovery with SACK, or nothing. -/
theorem DupFast.sack_step {x y d : conn.Conn B E} (h : DupFast x y)
    (sack : y.congestion.repair = .Sack)
    (run : arrive.Conn.sack_recovery iR iM eR eM y = ok d) : DupFast x d := by
  have sackFacts := sack_recovery_gate iR iM eR eM y d run
  obtain ⟨_, _, _, shape, _⟩ := TcpLayerArrive.sack_recovery_changes iR iM eR eM y d run
  refine {
    budget := sackFacts.budget.trans h.budget, partial_ack := sackFacts.partial_ack.trans h.partial_ack,
    credit := h.credit.trans (CB.of_keep sackFacts.credit (by unfold limBit; rw [sackFacts.mask])),
    count := by rw [sackFacts.sent]; exact h.count, first_owed := sackFacts.first_owed.trans h.first_owed,
    lost_owed := fun lost => Or.inl ?_,
    timing := h.timing.trans { last := by rw [shape], until_ := by rw [shape] },
    mode := sackFacts.mode.trans h.mode, partial_owed := ?_ }
  · rw [sackFacts.budget, sackFacts.sent]; exact sackFacts.lost_owed lost
  · intro partialRepair
    rw [h.mode, partialRepair] at sack
    cases sack

theorem Entered.sack_step {y d : conn.Conn B E} (h : Entered y)
    (run : arrive.Conn.sack_recovery iR iM eR eM y = ok d) : Entered d := by
  have sackFacts := sack_recovery_gate iR iM eR eM y d run
  exact {
    first_owed := sackFacts.first_owed.mpr h.first_owed, sent_zero := sackFacts.sent.trans h.sent_zero,
    budget_positive := by rw [sackFacts.budget]; exact h.budget_positive,
    partial_unseen := sackFacts.partial_ack.trans h.partial_unseen, credit_zero := sackFacts.credit.trans h.credit_zero }

theorem DupFast.step {x y z : conn.Conn B E} (h : DupFast x y)
    (budget : z.send_cold.ep_seg_budget = y.send_cold.ep_seg_budget)
    (epPartial : z.send_cold.ep_partial = y.send_cold.ep_partial) (cb : CB y z)
    (sent : z.send_cold.ep_seg_sent = y.send_cold.ep_seg_sent)
    (resend : z.incarnation.resend = y.incarnation.resend)
    (timing : RoundTiming y z) (mode : z.congestion.repair = y.congestion.repair) : DupFast x z := by
  refine {
    budget := budget.trans h.budget, partial_ack := epPartial.trans h.partial_ack,
    credit := h.credit.trans cb, count := by rw [sent]; exact h.count,
    first_owed := by rw [resend]; exact h.first_owed, lost_owed := fun lost => ?_,
    timing := h.timing.trans timing, mode := mode.trans h.mode,
    partial_owed := fun partialRepair => resend.trans (h.partial_owed partialRepair) }
  rcases h.lost_owed (by rw [← resend]; exact lost) with left | right
  · exact Or.inl (by rw [sent, budget]; exact left)
  · exact Or.inr right

/-- A duplicate that retains credit either bypassed duplicate counting on a window
change, or counted below three and carried new SACK information if SACK is on. -/
def DuplicateCredit (x d : conn.Conn B E) (window : U16) (newSack : Bool) : Prop :=
  d.send_cold.limited_credit ≠ 0#u8 →
    (¬ (x.has_rx_ack_window = true ∧ x.last_rx_ack_window = window) ∧
      d.send_cold.limited_credit = x.send_cold.limited_credit) ∨
    ((x.has_rx_ack_window = true ∧ x.last_rx_ack_window = window) ∧
      d.congestion.duplicate_acks.val < 3 ∧ (x.agreed.sack = .Off ∨ newSack = true))

/-- A step that leaves SND.NXT, the resend owed, the cold send fields, the `COLD_LIMITED` and `COLD_IW` bits,
and the congestion state as they were (window, timer and mask-summary writes). -/
structure SideKeep (x d : conn.Conn B E) : Prop where
  send_next : d.send.next = x.send.next
  resend : d.incarnation.resend = x.incarnation.resend
  send_cold : d.send_cold = x.send_cold
  limited_bit : limBit d = limBit x
  congestion : d.congestion = x.congestion
  initial_window_bit : iwBit d = iwBit x

theorem SideKeep.trans {x y z : conn.Conn B E} (h1 : SideKeep x y) (h2 : SideKeep y z) :
    SideKeep x z :=
  { send_next := h2.send_next.trans h1.send_next, resend := h2.resend.trans h1.resend,
    send_cold := h2.send_cold.trans h1.send_cold, limited_bit := h2.limited_bit.trans h1.limited_bit,
    congestion := h2.congestion.trans h1.congestion,
    initial_window_bit := h2.initial_window_bit.trans h1.initial_window_bit }

theorem update_window_scaled_gate (x d : conn.Conn B E) (position ack window : U64)
    (h : arrive.Conn.update_window_scaled iR iM eR eM x position ack window = ok d) :
    SideKeep x d := by
  rw [TcpEffect.update_window_scaled_eq] at h
  unfold TcpEffect.updateWindowScaled at h
  split at h <;> rw [← ok_inj h] <;>
    exact {
      send_next := rfl, resend := rfl,
      send_cold := rfl, limited_bit := rfl,
      congestion := rfl, initial_window_bit := rfl }

theorem ingest_loop_send (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (insp : Bool) (newUna : U64) (limit : Usize)
    (last : U64) : ∀ (n : Nat) (i : Usize) (r : assemble.Runs E) (cov l : Bool)
      (out : conn.Sending × assemble.Runs E × Bool × Bool),
      limit.val - i.val = n →
      arrive.Conn.ingest_sack_blocks_loop eR eM s r sack insp newUna limit last cov i l = ok out →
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

end Steps
end TcpLayerTopAckStageGate

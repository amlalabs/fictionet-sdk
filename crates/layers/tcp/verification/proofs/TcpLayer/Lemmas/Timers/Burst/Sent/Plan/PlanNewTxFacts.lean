import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! # TcpLayerTopTimersBurstSent: the classification of output.Conn.plan: the facts of every plan and the plan walk -/

theorem plan_ack_quiet {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ⟨rfl, ack_bits_syn_fin⟩

/-- Text below a `sendable_unsent` value is within the window and cwnd from SND.UNA. -/
theorem sendable_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u mss i text : U64)
    (hi : output.Conn.sendable_unsent iR iM eR eM c u mss = ok i) (hle : text.val ≤ i.val) :
    text.val = 0 ∨
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val := by
  rcases TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c u mss i hi with h0 | ⟨h1, _⟩
  · left; omega
  · right; omega

theorem sendable_pick_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (counted : Bool) (u mss i text : U64)
    (hi : (if counted then output.Conn.sendable_counted iR iM eR eM c u mss
      else output.Conn.sendable_unsent iR iM eR eM c u mss) = ok i) (hle : text.val ≤ i.val) :
    text.val = 0 ∨
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val := by
  rcases TcpLayerSegmentOut.sendable_pick_val iR iM eR eM c counted u mss i hi with h0 | ⟨h1, _⟩
  · left; omega
  · right; omega

private theorem fin_flags_kind (flags : U8)
    (hfl : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK) :
    ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true ∧
    ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
  rcases hfl with rfl | rfl <;> (simp only [arrive.SYN_eq, arrive.ACK_eq, arrive.PSH_eq, arrive.FIN_eq]; decide)

/-- An owed acknowledgment goes at `empty_seq` (`plan_ack`). -/
theorem plan_ack_seq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.seq = TcpEffect.emptySeqOf c.incarnation.send := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  rfl

/-- `plan_first` gives a segment only with text or the FIN (output.rs: "With no octet and
no FIN to send again, none"). -/
theorem plan_first_occupies {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    0 < pl.text.val ∨ (pl.flags &&& arrive.FIN) ≠ 0#u8 := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe .. => left; show 0 < (1#u64 : U64).val; decide
  | .planned (keep := hkeep) .. =>
    unfold TcpEffect.planFirstDropped at hkeep
    have hnd := (Bool.or_eq_false_iff.mp hkeep).1
    by_contra hn
    simp only [not_or, not_lt, ne_eq, Decidable.not_not] at hn
    have ht : pl.text = 0#u64 := UScalar.eq_of_val_eq (by have : (0#u64 : U64).val = 0 := rfl; omega)
    simp [ht, hn.2] at hnd

theorem plan_ack_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (_hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (_hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    PlanFacts c pl ∧ PlanNew eR eM c pl := by
  have hq := plan_ack_quiet iR iM eR eM c pl h
  refine ⟨?_, quiet_new c pl hq.1 hq.2⟩
  cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp h with
  | owed hao _ =>
    exact ⟨Or.inl (hiss_una.trans (TcpEffect.una_le_emptySeqOf huna_max)),
      TcpEffect.emptySeqOf_le_max huna_max,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hao, by dsimp only [TcpEffect.ackPlan]; rewrite [arrive.ACK_eq]; decide, rfl⟩)))),
      fun _ below => absurd below (Nat.not_lt.mpr (TcpEffect.una_le_emptySeqOf huna_max))⟩

theorem plan_syn_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hsyn_bit : (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true)
    (h : output.Conn.plan_syn iR iM eR eM c flags = ok (some pl)) :
    PlanFacts c pl ∧ PlanNew eR eM c pl := by
  cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp h with
  | syn heq =>
    have hni : c.incarnation.send.next.val = c.incarnation.send.iss.val := congrArg UScalar.val heq
    refine ⟨⟨Or.inl (by dsimp only; exact le_refl _), le_trans hiss_una huna_max, Or.inl ?_,
      fun hlt _ _ => absurd hlt (by dsimp only; rw [heq]; exact Nat.lt_irrefl _)⟩,
      fun _ => ⟨heq.symm, Or.inl hsyn_bit⟩⟩
    dsimp only; rw [hsyn_bit]; simp only [↓reduceIte]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0]; split <;> constructor <;> omega
  | ack _ h =>
    exact plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max h

/-- At an exhausted window, fallback payload stays below SND.MAX or uses an idle row. -/
private def NonExtendingOrIdle {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val ∨
    c.incarnation.send.max = c.incarnation.send.una

private theorem plan_keepalive_tail_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_ack : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hc_ack : c_ack.incarnation.send = c.incarnation.send ∧ c_ack.incarnation.ack_owed = c.incarnation.ack_owed ∧ c_ack.incarnation.state = c.incarnation.state)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : (do
      let b2 ← match c.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok false
        | conn.KeepAlive.Owed => ok true
      if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
        let i ← c.incarnation.send.next - 1#u64
        ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
      else do
        let o ← output.Conn.plan_ack iR iM eR eM c_ack
        match o with
        | none =>
          if u > 0#u64 then ok output.Planned.Held
          else do
            let waits ← output.Conn.fin_unsent iR iM eR eM c_ack
            if waits then ok output.Planned.Held else ok output.Planned.Nothing
        | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧ NonExtendingOrIdle c pl := by
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  have hb2_iff : b2 = true ↔ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
    cases hka : c.incarnation.keep_alive_owed <;> rw [hka] at hb2 <;> obtain rfl := ok_inj hb2 <;> simp
  split at h
  · rename_i hka
    have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ c.incarnation.send.max = c.incarnation.send.una := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
      exact ⟨hb2_iff.1 hka.1.1, hka.1.2⟩
    have hka_ack : c.incarnation.ack_owed = false := by
      cases hao : c.incarnation.ack_owed
      · rfl
      · simp [hao] at hka
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.incarnation.send.next 1#u64 i1 hi1
    have h1v : (1#u64).val = 1 := rfl
    rw [h1v] at h1le hi1v
    refine ⟨⟨⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩, by dsimp only; omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide,
        ack_bits_syn_fin, hka'.2, hntw⟩))), fun _ _ _ _ => ⟨hka'.1, hntw, hka_ack⟩⟩, quiet_new c _ rfl ack_bits_syn_fin⟩,
      Or.inr hka'.2⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => rw [TcpEffect.held_or_nothing_eq] at h; exact absurd (ok_inj h) TcpEffect.held_or_nothing_ne_segment
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hq := plan_ack_quiet iR iM eR eM c_ack p ho
      have hpf := (plan_ack_facts iR iM eR eM c_ack p
        (by rw [hc_ack.1]; exact hiss_una) (by rw [hc_ack.1]; exact huna_max)
        (by rw [hc_ack.1]; exact hiss_next) (by rw [hc_ack.1]; exact hnext_max) ho).1
      refine ⟨⟨⟨?_, by rw [← hc_ack.1]; exact hpf.seq_le_max, ?_,
        fun _ below => absurd below (by
          rw [plan_ack_seq iR iM eR eM c_ack p ho, hc_ack.1]
          exact Nat.not_lt.mpr (TcpEffect.una_le_emptySeqOf huna_max))⟩, quiet_new c p hq.1 hq.2⟩, Or.inl ?_⟩
      · rcases hpf.seq_ge_una_or_ka with h1 | ⟨h1, h2, h3, _, _⟩
        · exact Or.inl (by rw [← hc_ack.1]; exact h1)
        · obtain rfl := TcpEffect.plan_ack_some _ _ _ _ ho
          refine Or.inl ?_
          dsimp only [TcpEffect.ackPlan]; rw [hc_ack.1]
          exact hiss_una.trans (TcpEffect.una_le_emptySeqOf huna_max)
      · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
        | owed owed _ =>
          have hao : c.incarnation.ack_owed = true := by rw [← hc_ack.2.1]; exact owed
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hao, by dsimp only [TcpEffect.ackPlan]; rewrite [arrive.ACK_eq]; decide, rfl⟩))))
      · rw [hq.1]
        change p.seq.val + 0 ≤ c.incarnation.send.max.val
        rw [Nat.add_zero, ← hc_ack.1]
        exact hpf.seq_le_max

private theorem plan_ecn_hold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧ NonExtendingOrIdle c pl := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨rroom, roomRun, h⟩ := bind_ok_inv h
  obtain ⟨room, expectedRoom, roomVal⟩ := ok_of_spec
    (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
  rw [roomRun] at expectedRoom
  obtain rfl := ok_inj expectedRoom
  have hfb :
      (do
        let b ← output.Conn.fin_goes iR iM eR eM c 0#u64 u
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
            let o ← output.Conn.plan_ack iR iM eR eM c
            match o with
            | none =>
              if u > 0#u64 then ok output.Planned.Held
              else do
                let waits ← output.Conn.fin_unsent iR iM eR eM c
                if waits then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧ NonExtendingOrIdle c pl := by
    intro h0
    obtain ⟨bf, _, h0⟩ := bind_ok_inv h0
    split at h0
    · simp only [lift, bind_ok] at h0
      obtain rfl := output.Planned.Segment.inj (ok_inj h0)
      have hfinb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      have hsynb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        rewrite [arrive.SYN_eq, arrive.ACK_eq, arrive.FIN_eq]; decide
      refine ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_, fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
        fun _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hfinb, hsynb⟩))⟩⟩,
        Or.inl (by exact hnext_max)⟩
      dsimp only; rw [hfinb]; simp
    · exact plan_keepalive_tail_facts iR iM eR eM c c u pl ⟨rfl, rfl, rfl⟩
        hiss_una huna_max hiss_next hnext_max hntw h0
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    split at h
    · rename_i htp
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      have htv : 0 < text.val := htp
      have hbound : c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val := by
        have e1 := TcpEffect.min64_val hi1
        have e2 := TcpEffect.min64_val htext
        rcases sendable_bound iR iM eR eM c u _ i text hi (by omega) with h0 | hb
        · omega
        · exact hb
      have noExtension : c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by
        have fit := TcpEffect.min64_val hi1
        have chosen := TcpEffect.min64_val htext
        omega
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inl ⟨htv, hbound⟩)⟩⟩, Or.inl noExtension⟩)
    · exact hfb h
  · exact hfb h

/-- The initial-window segment gate has been reached outside Fast recovery. -/
def InitialWindowExhausted {B E : Type} (c : conn.Conn B E) : Prop :=
  c.incarnation.congestion.recovery ≠ .Fast ∧
    c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 ∧
    (if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
        c.incarnation.congestion.recovery ≠ .Timeout
      then 1 else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val) ≤
      c.incarnation.send_cold.iw_sent.val

theorem plan_new_tx_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧
      (counted = true → InitialWindowExhausted c → NonExtendingOrIdle c pl) := by
  have tail_facts : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = output.Planned.Segment pl →
      (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧ NonExtendingOrIdle c pl := by
    intro mss tsRoom epHolds out htail heq
    match htail with
    | .persist_probe (fits := fits) (persist_ok := hb1) (persist_guard := hgo) (fits_ok := hfit) (min_ok := hmin) =>
      unfold TcpEffect.planNewTxPersistGuard at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo
      have hreached : seq.reached c.incarnation.timers.persist c.now = ok true ∧
          c.incarnation.send.max = c.incarnation.send.una :=
        ⟨by rw [← hgo.1.1.1.1.2]; exact hb1, hgo.1.1.1.2⟩
      obtain rfl := output.Planned.Segment.inj heq
      by_cases hf : fits > 0#u64
      · simp only [hf, ↓reduceIte]
        have hfv : 0 < fits.val := hf
        have bound : c.incarnation.send.next.val + fits.val ≤ c.incarnation.send.una.val +
            min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val := by
          have least := TcpEffect.min64_val hmin
          have := TcpLayerSegmentOut.fits_val iR iM eR eM c u mss _ hfit
          omega
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega),
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hreached.1, hreached.2, .inr bound⟩)))⟩⟩, Or.inr hreached.2⟩
      · simp only [hf, ↓reduceIte]
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max,
          Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega),
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hreached.1, hreached.2, .inl rfl⟩)))⟩⟩, Or.inr hreached.2⟩
    | .keep_alive (ka_guard := hka) (ka_seq := hi1) .. =>
      unfold TcpEffect.planNewTxKeepAliveGuard at hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
      have hka_owed : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
        cases hko : c.incarnation.keep_alive_owed <;> simp [hko] at hka
        rfl
      have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧
          c.incarnation.send.max = c.incarnation.send.una := ⟨hka_owed, hka.1.2⟩
      have hka_ack : c.incarnation.ack_owed = false := by
        cases hao : c.incarnation.ack_owed
        · rfl
        · simp [hao] at hka
      obtain rfl := output.Planned.Segment.inj heq
      obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.incarnation.send.next 1#u64 _ hi1
      have h1v : (1#u64).val = 1 := rfl
      rw [h1v] at h1le hi1v
      exact ⟨⟨⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩,
        by dsimp only; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl,
          by dsimp only; rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide,
          ack_bits_syn_fin, hka'.2, hntw⟩))),
        fun _ _ _ _ => ⟨hka'.1, hntw, hka_ack⟩⟩, quiet_new c _ rfl ack_bits_syn_fin⟩,
        Or.inr hka'.2⟩
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; rw [e] at ho
      have facts := plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max ho
      refine ⟨facts, Or.inl ?_⟩
      rw [(plan_ack_quiet iR iM eR eM c pl ho).1]
      change pl.seq.val + 0 ≤ c.incarnation.send.max.val
      exact facts.1.seq_le_max
    | .no_ack .. =>
      split at heq <;> cases heq
  have goTx : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM c u counted out →
      out = .Segment pl →
      (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧
        (counted = true → InitialWindowExhausted c → NonExtendingOrIdle c pl) := by
    intro out htx heq
    match htx with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [heq] at hecn
      obtain ⟨facts, bound⟩ :=
        plan_ecn_hold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw hecn
      exact ⟨facts, fun _ _ => bound⟩
    | .send (mss := mss) (tsRoom := tsRoom) (text := text) (fin := fin) (text_run := htrun)
        (emit := hemit) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have htext_c : (text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val) ∧
          (counted = true → InitialWindowExhausted c →
            text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
        match htrun with
        | .no_room .. => exact ⟨Or.inl rfl, fun _ _ => Nat.zero_le _⟩
        | .direct (sendable := i) (sendable_ok := hi) (raw_ok := hraw) .. =>
          have hrawv := TcpEffect.min64_val hraw
          have bound := sendable_pick_bound iR iM eR eM c counted u mss i text hi (by omega)
          refine ⟨bound, fun countedOn ⟨outside, initial, spent⟩ => ?_⟩
          have countedRun := hi
          rw [countedOn] at countedRun
          simp only [↓reduceIte] at countedRun
          obtain ⟨_, _, _, cap⟩ :=
            TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM c u mss i countedRun
          have chosen := cap outside initial spent
          omega
        | .sack_cwnd_full .. => exact ⟨Or.inl rfl, fun _ _ => Nat.zero_le _⟩
        | .sack_capped (sendable := i) (raw := raw) (sendable_ok := hi) (raw_ok := hraw)
            (capped_ok := hcap) .. =>
          have hrawv := TcpEffect.min64_val hraw
          have hcapv := TcpEffect.min64_val hcap
          have bound := sendable_pick_bound iR iM eR eM c counted u mss i text hi (by omega)
          refine ⟨bound, fun countedOn ⟨outside, initial, spent⟩ => ?_⟩
          have countedRun := hi
          rw [countedOn] at countedRun
          simp only [↓reduceIte] at countedRun
          obtain ⟨_, _, _, cap⟩ :=
            TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM c u mss i countedRun
          have chosen := cap outside initial spent
          omega
      obtain ⟨htext_b, htext_count⟩ := htext_c
      have keepsMax (countedOn : counted = true) (spent : InitialWindowExhausted c) :
          c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by
        have cap := htext_count countedOn spent
        omega
      cases fin with
      | true =>
        let flags : U8 := if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK
        have hflk : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
          dsimp only [flags]
          split <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
          (fin_flags_kind flags hflk).1
        have hfl_eq : TcpEffect.planNewTxFlags u text true = flags ||| arrive.FIN := rfl
        simp only [hfl_eq]
        refine ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_,
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩, fun _ => ⟨rfl, ?kind⟩⟩,
          fun countedOn spent => Or.inl (keepsMax countedOn spent)⟩
        case kind =>
          by_cases htp : 0 < text.val
          · exact Or.inr (Or.inl ⟨htp, htext_b.resolve_left (Nat.pos_iff_ne_zero.mp htp)⟩)
          · have z : (0#u64 : U64).val = 0 := rfl
            exact Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by dsimp only; omega), hfb,
              (fin_flags_kind flags hflk).2⟩))
        dsimp only; rw [hfb]; simp; omega
      | false =>
        have ht_pos : 0 < text.val := hemit.resolve_right (fun e => by cases e)
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega),
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩,
          fun countedOn spent => Or.inl (keepsMax countedOn spent)⟩
    | .zero_text (tail_run := htail) .. =>
      obtain ⟨facts, bound⟩ := tail_facts htail heq
      exact ⟨facts, fun _ _ => bound⟩
    | .held_by_ep (tail_run := htail) .. =>
      obtain ⟨facts, bound⟩ := tail_facts htail heq
      exact ⟨facts, fun _ _ => bound⟩
  exact goTx _ ((TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp h) rfl

theorem plan_new_text_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (htext_b : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
      c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val)
    (h : output.Conn.plan_new_text iR iM eR eM c u text = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧
      (text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val →
        NonExtendingOrIdle c pl) := by
  have keepsMax (room : text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) :
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by omega
  have haux : ∀ out, TcpEffect.PlanNewTextRun iR iM eR eM c u text out →
      out = output.Planned.Segment pl →
      (PlanFacts c pl ∧ PlanNew eR eM c pl) ∧
        (text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val →
          NonExtendingOrIdle c pl) := by
    intro out hrun heq
    match hrun with
    | .segment (fg := fin) (send_seg := htf) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      cases fin with
      | true =>
        let flags : U8 := if (text > 0#u64) && (text >= u) then arrive.ACK ||| arrive.PSH else arrive.ACK
        have hflk : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
          dsimp only [flags]
          split <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
          (fin_flags_kind flags hflk).1
        have hfl_eq : TcpEffect.planNewTextFlags u text true = flags ||| arrive.FIN := rfl
        simp only [hfl_eq]
        refine ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_,
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩, fun _ => ⟨rfl, ?kind⟩⟩,
          fun room => Or.inl (keepsMax room)⟩
        case kind =>
          by_cases htp : 0 < text.val
          · exact Or.inr (Or.inl ⟨htp, htext_b.resolve_left (Nat.pos_iff_ne_zero.mp htp)⟩)
          · have z : (0#u64 : U64).val = 0 := rfl
            exact Or.inr (Or.inr (Or.inl ⟨UScalar.eq_of_val_eq (by dsimp only; omega), hfb,
              (fin_flags_kind flags hflk).2⟩))
        dsimp only; rw [hfb]; simp; omega
      | false =>
        have ht_pos : 0 < text.val := by
          rcases Bool.or_eq_true_iff.mp htf with h1 | h2
          · exact of_decide_eq_true h1
          · cases h2
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega),
          fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩,
          fun room => Or.inl (keepsMax room)⟩
    | .persist (fits := fits) (persist_ok := h2) (persist_guard := hgo) (fits_ok := hfit) .. =>
      unfold TcpEffect.planNewTextPersistGuard at hgo
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo
      have hreached : seq.reached c.incarnation.timers.persist c.now = ok true ∧
          c.incarnation.send.max = c.incarnation.send.una :=
        ⟨by rw [← hgo.1.1.1]; exact h2, hgo.1.1.2⟩
      obtain rfl := output.Planned.Segment.inj heq
      by_cases hf : fits > 0#u64
      · simp only [hf, ↓reduceIte]
        have : 0 < fits.val := hf
        have bound := (TcpLayerSegmentOut.fits_val iR iM eR eM c u _ fits hfit).resolve_right (by omega)
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hreached.1, hreached.2, .inr bound⟩)))⟩⟩, fun _ => Or.inr hreached.2⟩
      · simp only [hf, ↓reduceIte]
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨hreached.1, hreached.2, .inl rfl⟩)))⟩⟩, fun _ => Or.inr hreached.2⟩
    | .keep_alive (ka_guard := hka) (ka_seq := hi1) .. =>
      unfold TcpEffect.planNewTextKeepAliveGuard at hka
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
      have hka_owed : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
        cases hko : c.incarnation.keep_alive_owed <;> simp [hko] at hka
        rfl
      have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧
          c.incarnation.send.max = c.incarnation.send.una := ⟨hka_owed, hka.1.2⟩
      have hka_ack : c.incarnation.ack_owed = false := by
        cases hao : c.incarnation.ack_owed
        · rfl
        · simp [hao] at hka
      obtain rfl := output.Planned.Segment.inj heq
      obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.incarnation.send.next 1#u64 _ hi1
      have h1v : (1#u64).val = 1 := rfl
      rw [h1v] at h1le hi1v
      refine ⟨⟨⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩, by dsimp only; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; rewrite [arrive.ACK_eq, arrive.FIN_eq]; decide,
          ack_bits_syn_fin, hka'.2, hntw⟩))), fun _ _ _ _ => ⟨hka'.1, hntw, hka_ack⟩⟩, quiet_new c _ rfl ack_bits_syn_fin⟩, fun _ => Or.inr hka'.2⟩
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; rw [e] at ho
      have facts := plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max ho
      refine ⟨facts, fun _ => Or.inl ?_⟩
      rw [(plan_ack_quiet iR iM eR eM c pl ho).1]
      change pl.seq.val + 0 ≤ c.incarnation.send.max.val
      exact facts.1.seq_le_max
    | .no_ack .. =>
      split at heq <;> cases heq
  exact haux _ ((TcpEffect.plan_new_text_effect iR iM eR eM c u text (.Segment pl)).mp h) rfl

/-- If an initial-window plan reaches fresh sequence space after the segment gate, it
takes the idle persist path or uses a Limited Transmit credit with room in the pipe. -/
def PlanRespectsInitialWindow {B E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 → InitialWindowExhausted c →
    NonExtendingOrIdle c pl ∨
      (pl.seq = c.incarnation.send.next ∧ TcpLayerSegmentOut.LimitedTransmitPlan c pl ∧
        TcpEffect.LimitedTransmitRoomRun eR eM c true)

theorem plan_initial_of_quiet {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {pl : output.Plan}
    (atMost : pl.seq.val ≤ c.incarnation.send.max.val) (empty : pl.text = 0#u64) :
    PlanRespectsInitialWindow eR eM c pl := by
  intro _ _
  left; left
  rw [empty]
  exact atMost

/-- A row whose SYN has not gone (SND.NXT = ISS) plans its SYN, at ISS: `plan_syn` in
SYN-SENT, and the <SYN,ACK> first in SYN-RECEIVED and every synchronized state
(`plan_syn_received`, `plan_open`). -/
theorem plan_unsent_syn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hni : c.incarnation.send.next = c.incarnation.send.iss)
    (hntw : c.incarnation.state ≠ .TimeWait) :
    pl.flags.val.testBit 1 = true ∧ pl.seq = c.incarnation.send.iss := by
  have syn_case : ∀ fl : U8, fl.val.testBit 1 = true → ∀ p,
      output.Conn.plan_syn iR iM eR eM c fl = ok (some p) →
      p.flags.val.testBit 1 = true ∧ p.seq = c.incarnation.send.iss := by
    intro fl hfl p hp
    cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp hp with
    | syn _ =>
      exact ⟨hfl, rfl⟩
    | ack hne _ =>
      exact absurd hni hne
  have segOf : ∀ {o : Option output.Plan}, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun seg => TcpEffect.segment_or_nothing_segment.mp seg
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack state ho h =>
    cases segOf h
    rcases state with hst | hst | hst
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp ho with
      | owed _ state => exact (state (by simp [TcpEffect.BeforeSync, hst])).elim
    · exact absurd hst hntw
  | syn _ ho h =>
    cases segOf h
    exact syn_case _ (by rewrite [arrive.SYN_eq]; decide) pl ho
  | synReceived _ h =>
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact syn_case _ (by rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide) pl ho
    | fin hne _ _ => exact absurd hni hne
    | ack hne _ _ _ => exact absurd hni hne
  | opened _ h =>
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp h with
    | syn _ ho h =>
      cases segOf h
      exact syn_case _ (by rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide) pl ho
    | owed hne _ _ => exact absurd hni hne
    | pathRetry hne _ _ _ _ => exact absurd hni hne
    | pathRetryAck hne _ _ _ _ _ => exact absurd hni hne
    | fresh hne _ _ _ => exact absurd hni hne

#print axioms plan_unsent_syn

end TcpLayerTopTimersBurstSent

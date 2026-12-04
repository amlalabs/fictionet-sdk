import TcpLayer.Lemmas.Timers.Burst.Rows
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
/-! # TcpLayerTopTimersBurstSent: the classification of output.Conn.plan: the facts of every plan and the plan walk -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

theorem plan_ack_quiet {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); exact ⟨rfl, ack_bits_syn_fin⟩
  · cases (ok_inj h)

/-- Text below a `sendable_unsent` value is within the window and cwnd from SND.UNA. -/
private theorem sendable_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u mss i text : U64)
    (hi : output.Conn.sendable_unsent iR iM eR eM c u mss = ok i) (hle : text.val ≤ i.val) :
    text.val = 0 ∨
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
  rcases TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c u mss i hi with h0 | ⟨h1, _⟩
  · left; omega
  · right; omega

private theorem sendable_pick_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (counted : Bool) (u mss i text : U64)
    (hi : (if counted then output.Conn.sendable_counted iR iM eR eM c u mss
      else output.Conn.sendable_unsent iR iM eR eM c u mss) = ok i) (hle : text.val ≤ i.val) :
    text.val = 0 ∨
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
  rcases TcpLayerSegmentOut.sendable_pick_val iR iM eR eM c counted u mss i hi with h0 | ⟨h1, _⟩
  · left; omega
  · right; omega

private theorem fin_flags_kind (flags : U8)
    (hfl : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK) :
    ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true ∧
    ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
  rcases hfl with rfl | rfl <;> (simp only [arrive.SYN, arrive.ACK, arrive.PSH, arrive.FIN]; decide)

/-- An owed acknowledgment goes at SND.MAX (`plan_ack`). -/
theorem plan_ack_seq_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.seq = c.incarnation.send.max := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); rfl
  · cases (ok_inj h)

/-- `plan_first` gives a segment only with text or the FIN (output.rs: "With no octet and
no FIN to send again, none"). -/
private theorem plan_first_occupies {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) :
    0 < pl.text.val ∨ (pl.flags &&& arrive.FIN) ≠ 0#u8 := by
  unfold output.Conn.plan_first at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    left; show 0 < (1#u64 : U64).val; decide
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨p, -, h⟩ := bind_ok_inv h
  split at h
  · cases ok_inj h
  · rename_i hc
    obtain rfl := Option.some.inj (ok_inj h)
    by_contra hn
    apply hc
    simp only [not_or, not_lt, ne_eq, Decidable.not_not] at hn
    have ht : p.text = 0#u64 := UScalar.eq_of_val_eq (by have : (0#u64 : U64).val = 0 := rfl; omega)
    simp [ht, hn.2]

theorem plan_ack_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (_hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (_hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    PlanFacts c pl ∧ PlanNew c pl := by
  have hq := plan_ack_quiet iR iM eR eM c pl h
  refine ⟨?_, quiet_new c pl hq.1 hq.2⟩
  unfold output.Conn.plan_ack at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    have hao : c.incarnation.ack_owed = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨Or.inl (le_trans hiss_una huna_max), le_refl _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hao, by dsimp only; unfold arrive.ACK; decide, rfl⟩))),
      fun hlt _ _ => absurd hlt (by dsimp only; omega)⟩
  · cases (ok_inj h)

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
    PlanFacts c pl ∧ PlanNew c pl := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i heq
    obtain rfl := Option.some.inj (ok_inj h)
    have hni : c.incarnation.send.next.val = c.incarnation.send.iss.val := congrArg UScalar.val heq
    refine ⟨⟨Or.inl (by dsimp only; exact le_refl _), le_trans hiss_una huna_max, Or.inl ?_,
      fun hlt _ _ => absurd hlt (by dsimp only; rw [heq]; exact Nat.lt_irrefl _)⟩,
      fun _ => ⟨heq.symm, Or.inl hsyn_bit⟩⟩
    dsimp only; rw [hsyn_bit]; simp only [↓reduceIte]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0]; split <;> constructor <;> omega
  · exact plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max h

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
        | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
        | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ NonExtendingOrIdle c pl := by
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
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
        ack_bits_syn_fin, hka'.2, hntw⟩))), fun _ _ _ => ⟨hka'.1, hntw, hka_ack⟩⟩, quiet_new c _ rfl ack_bits_syn_fin⟩,
      Or.inr hka'.2⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hq := plan_ack_quiet iR iM eR eM c_ack p ho
      have hpf := (plan_ack_facts iR iM eR eM c_ack p
        (by rw [hc_ack.1]; exact hiss_una) (by rw [hc_ack.1]; exact huna_max)
        (by rw [hc_ack.1]; exact hiss_next) (by rw [hc_ack.1]; exact hnext_max) ho).1
      refine ⟨⟨⟨?_, by rw [← hc_ack.1]; exact hpf.seq_le_max, ?_,
        fun hlt _ _ => absurd hlt (by rw [plan_ack_seq_max iR iM eR eM c_ack p ho, hc_ack.1]; omega)⟩, quiet_new c p hq.1 hq.2⟩, Or.inl ?_⟩
      · rcases hpf.seq_ge_una_or_ka with h1 | ⟨h1, h2, h3, _, _⟩
        · exact Or.inl (by rw [← hc_ack.1]; exact h1)
        · unfold output.Conn.plan_ack at ho
          obtain ⟨_, _, ho⟩ := bind_ok_inv ho
          split at ho
          · obtain rfl := Option.some.inj (ok_inj ho)
            exact Or.inl (by dsimp only; rw [hc_ack.1]; exact le_trans hiss_una huna_max)
          · cases ok_inj ho
      · unfold output.Conn.plan_ack at ho
        obtain ⟨_, _, ho⟩ := bind_ok_inv ho
        split at ho
        · rename_i hac
          have hao : c.incarnation.ack_owed = true := by rw [← hc_ack.2.1]; simp only [Bool.and_eq_true] at hac; exact hac.1
          obtain rfl := Option.some.inj (ok_inj ho)
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hao, by dsimp only; unfold arrive.ACK; decide, rfl⟩)))
        · cases ok_inj ho
      · rw [hq.1]
        change p.seq.val + 0 ≤ c.incarnation.send.max.val
        rw [Nat.add_zero, ← hc_ack.1]
        exact hpf.seq_le_max

private theorem plan_persist_tail_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_ack : conn.Conn B E) (u mss ts_room : U64) (gate : Bool) (pl : output.Plan)
    (hc_ack : c_ack.incarnation.send = c.incarnation.send ∧ c_ack.incarnation.ack_owed = c.incarnation.ack_owed ∧ c_ack.incarnation.state = c.incarnation.state)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : (do
      let b1 ← seq.reached c.incarnation.timers.persist c.now
      if ((((gate && b1) && (c.incarnation.send.max = c.incarnation.send.una)) && (u > 0#u64)) &&
          (mss > 0#u64)) && (ts_room > 0#u64) then do
        let i ← output.Conn.fits iR iM eR eM c_ack u mss
        let fits ← seq.min64 i ts_room
        let i1 ← lift (arrive.ACK ||| arrive.PSH)
        if fits > 0#u64 then
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := fits, flags := i1 })
        else
          ok (output.Planned.Segment { seq := c.incarnation.send.next, text := 1#u64, flags := i1 })
      else do
        let b2 ← match c.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok false
          | conn.KeepAlive.Owed => ok true
        if (b2 && (c.incarnation.send.max = c.incarnation.send.una)) && (¬ c.incarnation.ack_owed) then do
          let i ← c.incarnation.send.next - 1#u64
          ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
        else do
          let o ← output.Conn.plan_ack iR iM eR eM c_ack
          match o with
          | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
          | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ NonExtendingOrIdle c pl := by
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  split at h
  · rename_i hgo
    have hreached : seq.reached c.incarnation.timers.persist c.now = ok true ∧
        c.incarnation.send.max = c.incarnation.send.una := by
      have hb : b1 = true := by
        simp only [Bool.and_eq_true] at hgo; exact hgo.1.1.1.1.2
      refine ⟨by rw [← hb]; exact hb1, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo; exact hgo.1.1.1.2
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨fits, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hf
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hfv : 0 < fits.val := hf
      exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
        fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩, Or.inr hreached.2⟩
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
        fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩, Or.inr hreached.2⟩
  · exact plan_keepalive_tail_facts iR iM eR eM c c_ack u pl hc_ack
      hiss_una huna_max hiss_next hnext_max hntw h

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
    (PlanFacts c pl ∧ PlanNew c pl) ∧ NonExtendingOrIdle c pl := by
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
            | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      (PlanFacts c pl ∧ PlanNew c pl) ∧ NonExtendingOrIdle c pl := by
    intro h0
    obtain ⟨bf, _, h0⟩ := bind_ok_inv h0
    split at h0
    · simp only [lift, bind_ok] at h0
      obtain rfl := output.Planned.Segment.inj (ok_inj h0)
      have hfinb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        unfold arrive.SYN arrive.ACK arrive.FIN; decide
      have hsynb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        unfold arrive.SYN arrive.ACK arrive.FIN; decide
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
          c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
        have e1 := TcpLayerScoreboard.min64_val hi1
        have e2 := TcpLayerScoreboard.min64_val htext
        rcases sendable_bound iR iM eR eM c u _ i text hi (by omega) with h0 | hb
        · omega
        · exact hb
      have noExtension : c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by
        have fit := TcpLayerScoreboard.min64_val hi1
        have chosen := TcpLayerScoreboard.min64_val htext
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

private theorem plan_new_tx_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧
      (counted = true → InitialWindowExhausted c → NonExtendingOrIdle c pl) := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · obtain ⟨facts, bound⟩ :=
      plan_ecn_hold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw h
    exact ⟨facts, fun _ _ => bound⟩
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, recoveryRun, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have recovery : r = c.incarnation.congestion.recovery := by
      cases mode : c.incarnation.congestion.recovery <;> rw [mode] at recoveryRun <;>
        exact (Prod.mk.inj (ok_inj recoveryRun)).1.symm
    have sameRow : { c with incarnation.congestion.recovery := r } = c := by rw [recovery]
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, hs_eq, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_c : s = c.incarnation.send ∧ (text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) ∧
          (counted = true → InitialWindowExhausted c →
            text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
        split at hs_eq
        · obtain ⟨i, hi, hs_eq⟩ := bind_ok_inv hs_eq
          obtain ⟨raw, hraw, hs_eq⟩ := bind_ok_inv hs_eq
          obtain ⟨⟨_, _⟩, _, hs_eq⟩ := bind_ok_inv hs_eq; simp only [uncurry_apply_pair] at hs_eq
          obtain ⟨⟨s1, t1⟩, hs1, hs_eq⟩ := bind_ok_inv hs_eq; simp only [uncurry_apply_pair] at hs_eq
          have hrawv := TcpLayerScoreboard.min64_val hraw
          have hs1_c : s1 = c.incarnation.send ∧ t1.val ≤ raw.val := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              simp only [lift, bind_ok] at hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
              obtain ⟨t2, ht2, hs1⟩ := bind_ok_inv hs1
              have bounded : t2.val ≤ raw.val := by
                split at ht2
                · obtain rfl := ok_inj ht2
                  exact Nat.zero_le _
                · have hv := TcpLayerScoreboard.min64_val ht2
                  omega
              obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
              subst e1 e2
              exact ⟨rfl, bounded⟩
            · obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
              subst e1 e2
              exact ⟨rfl, le_refl _⟩
          obtain ⟨e1, e23⟩ := Prod.mk.inj (ok_inj hs_eq)
          obtain ⟨-, e3⟩ := Prod.mk.inj e23
          subst e1 e3
          have bound := sendable_pick_bound iR iM eR eM
            { c with incarnation.congestion := { c.incarnation.congestion with recovery := r } }
            counted u mss i t1 hi (by omega)
          refine ⟨hs1_c.1, bound, fun countedOn ⟨outside, initial, spent⟩ => ?_⟩
          have countedRun := hi
          rw [sameRow, countedOn] at countedRun
          simp only [↓reduceIte] at countedRun
          obtain ⟨_, _, _, cap⟩ :=
            TcpLayerSegmentOut.sendable_counted_bounds iR iM eR eM c u mss i countedRun
          have chosen := cap outside initial spent
          omega
        · obtain ⟨e1, e23⟩ := Prod.mk.inj (ok_inj hs_eq)
          obtain ⟨-, e3⟩ := Prod.mk.inj e23
          subst e1 e3
          exact ⟨rfl, Or.inl rfl, fun _ _ => Nat.zero_le _⟩
      obtain ⟨hs_c, htext_b, htext_count⟩ := hs_c
      have keepsMax (countedOn : counted = true) (spent : InitialWindowExhausted c) :
          c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by
        have cap := htext_count countedOn spent
        omega
      rw [hs_c] at h
      obtain ⟨fin, _, h⟩ := bind_ok_inv h
      split at h
      · rename_i htf
        obtain ⟨flags, hfl, h⟩ := bind_ok_inv h
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h
          have hflk : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
            split at hfl <;> (obtain rfl := ok_inj hfl; first | exact Or.inl rfl | exact Or.inr rfl)
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
            (fin_flags_kind flags hflk).1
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
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have ht_pos : 0 < text.val := by
            simp only [Bool.or_false, decide_eq_true_eq] at htf; exact htf
          exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega),
            fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
            fun _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩,
            fun countedOn spent => Or.inl (keepsMax countedOn spent)⟩
      · obtain ⟨facts, bound⟩ := plan_persist_tail_facts iR iM eR eM c
          { c with incarnation.congestion := { c.incarnation.congestion with recovery := r, repair := r1 } } u mss ts_room
          (!((in_fast && hold))) pl
          ⟨rfl, rfl, rfl⟩ hiss_una huna_max hiss_next hnext_max hntw h
        exact ⟨facts, fun _ _ => bound⟩

    · obtain ⟨facts, bound⟩ := plan_persist_tail_facts iR iM eR eM c
        { c with incarnation.congestion := { c.incarnation.congestion with recovery := r } } u mss ts_room
        (!((in_fast && hold))) pl
        ⟨rfl, rfl, rfl⟩ hiss_una huna_max hiss_next hnext_max hntw h
      exact ⟨facts, fun _ _ => bound⟩

private theorem plan_new_text_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u text : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (htext_b : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
      c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val)
    (h : output.Conn.plan_new_text iR iM eR eM c u text = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧
      (text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val →
        NonExtendingOrIdle c pl) := by
  have keepsMax (room : text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) :
      c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val := by omega
  unfold output.Conn.plan_new_text at h
  obtain ⟨fin, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i htf
    obtain ⟨flags, hfl, h⟩ := bind_ok_inv h
    cases fin with
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      have hflk : flags = arrive.ACK ||| arrive.PSH ∨ flags = arrive.ACK := by
        split at hfl <;> (obtain rfl := ok_inj hfl; first | exact Or.inl rfl | exact Or.inr rfl)
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true :=
        (fin_flags_kind flags hflk).1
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
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have ht_pos : 0 < text.val := by
        rcases Bool.or_eq_true_iff.mp htf with h1 | h2
        · exact of_decide_eq_true h1
        · cases h2
      exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega),
        fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
        fun _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩,
        fun room => Or.inl (keepsMax room)⟩
  · obtain ⟨b2, h2, h⟩ := bind_ok_inv h
    split at h
    · rename_i hgo
      simp only [lift, bind_ok] at h
      have hreached : seq.reached c.incarnation.timers.persist c.now = ok true ∧
          c.incarnation.send.max = c.incarnation.send.una := by
        have h' : b2 = true := by
          simp only [Bool.and_eq_true] at hgo; exact hgo.1.1.1
        refine ⟨by rw [← h']; exact h2, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgo; exact hgo.1.1.2
      obtain ⟨fits, _, h⟩ := bind_ok_inv h
      split at h
      · rename_i hf; obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have : 0 < fits.val := hf
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩, fun _ => Or.inr hreached.2⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega), fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
          fun _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩, fun _ => Or.inr hreached.2⟩
    · obtain ⟨b3, h3, h⟩ := bind_ok_inv h
      have h3_iff : b3 = true ↔ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
        cases hka : c.incarnation.keep_alive_owed <;> rw [hka] at h3 <;> obtain rfl := ok_inj h3 <;> simp
      split at h
      · rename_i hka
        have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ c.incarnation.send.max = c.incarnation.send.una := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
          exact ⟨h3_iff.1 hka.1.1, hka.1.2⟩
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
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
            ack_bits_syn_fin, hka'.2, hntw⟩))), fun _ _ _ => ⟨hka'.1, hntw, hka_ack⟩⟩, quiet_new c _ rfl ack_bits_syn_fin⟩, fun _ => Or.inr hka'.2⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have facts := plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho
          refine ⟨facts, fun _ => Or.inl ?_⟩
          rw [(plan_ack_quiet iR iM eR eM c p ho).1]
          change p.seq.val + 0 ≤ c.incarnation.send.max.val
          exact facts.1.seq_le_max

/-- If an initial-window plan reaches fresh sequence space after the segment gate, it
takes the idle persist path or uses a Limited Transmit credit. -/
def PlanRespectsInitialWindow {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (c.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 → InitialWindowExhausted c →
    NonExtendingOrIdle c pl ∨
      (pl.seq = c.incarnation.send.next ∧ TcpLayerSegmentOut.LimitedTransmitPlan c pl)

theorem plan_initial_of_quiet {B E : Type} {c : conn.Conn B E} {pl : output.Plan}
    (atMost : pl.seq.val ≤ c.incarnation.send.max.val) (empty : pl.text = 0#u64) :
    PlanRespectsInitialWindow c pl := by
  intro _ _
  left; left
  rw [empty]
  exact atMost

private theorem plan_new_cold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (hcold : (c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, limitedRun, h⟩ := bind_ok_inv h
  cases limited with
  | some selected =>
    have same := output.Planned.Segment.inj (ok_inj h)
    subst pl
    obtain ⟨bounds, atNext, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u selected limitedRun
    have positive : 0 < selected.text.val := by
      obtain ⟨_, _, _, _, positive, _, _, _, _⟩ := bounds
      exact positive
    refine ⟨⟨⟨Or.inl (by rw [atNext]; exact hiss_next), by rw [atNext]; exact hnext_max, Or.inl ?_,
      fun hlt _ _ => absurd hlt (by rw [atNext]; exact Nat.lt_irrefl _)⟩,
      fun _ => ⟨atNext, Or.inr (Or.inr (Or.inr (Or.inr ⟨bounds, hcold⟩)))⟩⟩,
      fun _ _ => Or.inr ⟨atNext, bounds⟩⟩
    rw [atNext]
    constructor <;> omega
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨facts, limit⟩ := plan_new_tx_facts iR iM eR eM c u true pl
          hiss_una huna_max hiss_next hnext_max hntw h
        exact ⟨facts, fun _ exhausted => Or.inl (limit rfl exhausted)⟩
      · obtain ⟨⟨a, text⟩, ha, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have ha_eq : a = c.incarnation.agreed := by
          split at ha
          · obtain ⟨_, _, ha⟩ := bind_ok_inv ha
            exact (Prod.mk.inj (ok_inj ha)).1.symm
          · exact (Prod.mk.inj (ok_inj ha)).1.symm
        rw [ha_eq] at h
        have ⟨textBound, countBound⟩ :
            (text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
              c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) ∧
            (InitialWindowExhausted c →
              text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
          split at ha
          · obtain ⟨t, counted, ha⟩ := bind_ok_inv ha
            obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            have bounds := sendable_pick_bound iR iM eR eM c true u c.incarnation.agreed.send_mss t t
              (by simpa only [↓reduceIte] using counted) (Nat.le_refl _)
            obtain ⟨_, _, _, cap⟩ := TcpLayerSegmentOut.sendable_counted_bounds
              iR iM eR eM c u c.incarnation.agreed.send_mss t counted
            exact ⟨bounds, fun ⟨outside, initial, spent⟩ => cap outside initial spent⟩
          · obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            exact ⟨Or.inl rfl, fun _ => Nat.zero_le _⟩
        obtain ⟨facts, limit⟩ := plan_new_text_facts iR iM eR eM c u text pl
          hiss_una huna_max hiss_next hnext_max hntw textBound h
        exact ⟨facts, fun _ exhausted => Or.inl (limit (countBound exhausted))⟩
    · rename_i initialOff
      refine ⟨(plan_new_tx_facts iR iM eR eM c u false pl
        hiss_una huna_max hiss_next hnext_max hntw h).1, ?_⟩
      intro initialOn _
      exact (initialOff (bne_iff_ne.mpr initialOn)).elim

theorem plan_new_counted_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  have hbody : ∀ c' : conn.Conn B E, c' = c →
      (do
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (c'.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c' u
        else do
          let (a, text) ← if u > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c'.incarnation.agreed.send_mss
              ok (c'.incarnation.agreed, text1)
            else ok (c'.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) = ok (.Segment pl) →
      (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · rename_i hcold
      exact plan_new_cold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw
        (bne_iff_ne.mp hcold) hb
    · rename_i coldOff
      obtain ⟨⟨a, text⟩, ha, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have ha_eq : a = c.incarnation.agreed := by
        split at ha
        · obtain ⟨_, _, ha⟩ := bind_ok_inv ha; exact (Prod.mk.inj (ok_inj ha)).1.symm
        · exact (Prod.mk.inj (ok_inj ha)).1.symm
      have htext_b : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
        split at ha
        · obtain ⟨t1, ht1, ha⟩ := bind_ok_inv ha
          obtain ⟨-, e2⟩ := Prod.mk.inj (ok_inj ha)
          subst e2
          exact sendable_bound iR iM eR eM c u _ t1 t1 ht1 (le_refl _)
        · obtain ⟨-, e2⟩ := Prod.mk.inj (ok_inj ha)
          subst e2
          exact Or.inl rfl
      have hca : ({ c with incarnation.agreed := a } : conn.Conn B E) = c := by rw [ha_eq]
      rw [hca] at hb
      refine ⟨(plan_new_text_facts iR iM eR eM c u text pl
        hiss_una huna_max hiss_next hnext_max hntw htext_b hb).1, ?_⟩
      intro initialOn _
      have masked : c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) |||
          conn.COLD_LIMITED) = 0#u8 := by
        by_contra nonzero
        exact coldOff (bne_iff_ne.mpr nonzero)
      apply (initialOn ?_).elim
      have bit : ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
          conn.COLD_IW.val = conn.COLD_IW.val := by
        unfold conn.COLD_TX conn.COLD_IW conn.COLD_LIMITED
        decide
      have zero := congrArg UScalar.val masked
      rw [UScalar.val_and] at zero
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, ← bit, ← Nat.and_assoc, zero]
      exact Nat.zero_and _
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.incarnation.send.fin := by
      cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.incarnation.keep_alive_owed := by
      cases ho : c.incarnation.keep_alive_owed <;> rw [ho] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [ho_eq, hf_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have facts := plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho
        exact ⟨facts, plan_initial_of_quiet facts.1.seq_le_max
          (plan_ack_quiet iR iM eR eM c p ho).1⟩
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

theorem plan_new_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanNew c pl :=
  (plan_new_counted_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max hntw h).1

/-- One walk of `output.Conn.plan` for `PlanFacts` and `PlanCursor`. -/
private theorem plan_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanAtMax c pl := by
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · -- Closed
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- Listen
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- SynSent
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c arrive.SYN p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
        (by unfold arrive.SYN arrive.FIN; decide) ho
  · -- SynReceived
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      have hc_eq : { c with incarnation.send := { c.incarnation.send with fin := f } } = c := by rw [hf_eq]
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          refine ⟨⟨Or.inl (hiss_next hft), hnext_max hft, Or.inl ?_, fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
            fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩⟩
          dsimp only
          rw [this]; simp
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by rw [hst]; intro hc; cases hc
    have hns : c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived := by
      rw [hst]; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [Bool.false_eq_true, ↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.First } = c := by cases c; simp_all
          rw [hc2] at hop
          have hok := TcpLayerSegmentOut.plan_first_ok iR iM eR eM c p hop
          have hle_m : p.seq.val ≤ c.incarnation.send.max.val := by
            rcases hok.2.2.2 with h1 | h1
            · rw [h1]; exact huna_max hft
            · omega
          exact ⟨⟨Or.inl (le_trans (hiss hft) hok.1), hle_m, Or.inr (Or.inl hres),
            fun _ ht hf => absurd (plan_first_occupies iR iM eR eM c p hop) (by rw [ht]; simp [hf])⟩,
            fun _ hd => by
              rcases hd with hno | ⟨hpos, hsm⟩
              · rw [hres] at hno; cases hno
              · exfalso
                have e := congrArg UScalar.val hsm
                have := hok.2.1
                omega⟩
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          obtain ⟨lw, hap, hle_max⟩ := hlost hft hns hres
          have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c p hop hap hle_max
          have hrxt_lt : c.incarnation.send_cold.rxt.val < p.seq.val + p.text.val ∧ 0 < p.text.val := by
            unfold output.Conn.plan_lost at hop
            obtain ⟨frm, hfrm, hop⟩ := bind_ok_inv hop
            have hfrm_v : frm.val = max c.incarnation.send.una.val c.incarnation.send_cold.rxt.val := by
              unfold seq.max64 at hfrm
              split at hfrm
              · rename_i hlt; obtain rfl := ok_inj hfrm
                have hlt' : c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hlt; omega
              · rename_i hge; obtain rfl := ok_inj hfrm
                have hge' : ¬ c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hge; omega
            obtain ⟨edge, _, hop⟩ := bind_ok_inv hop
            obtain ⟨⟨hs, he⟩, hhole, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
            split at hop
            · cases ok_inj hop
            · obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨text, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              split at hop
              · cases ok_inj hop
              · rename_i hpos_txt
                obtain ⟨p1, hp1, hop⟩ := bind_ok_inv hop
                obtain rfl := Option.some.inj (ok_inj hop)
                have hpa := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p1 hp1
                have hfb : frm.val ≤ hs.val := by
                  unfold assemble.Runs.first_hole at hhole
                  obtain ⟨sl, _, hhole⟩ := bind_ok_inv hhole
                  exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole).1
                have ht_pos : 0 < text.val := by
                  have hne : text ≠ 0#u64 := fun h0 => hpos_txt (by simp [h0])
                  have h0v : (0#u64 : U64).val = 0 := rfl
                  by_contra hle; apply hne; apply UScalar.eq_of_val_eq; omega
                rw [hpa.1, hpa.2]; exact ⟨by omega, ht_pos⟩
          simp only [conn.Conn.send, conn.Conn.agreed] at hpl
          exact ⟨⟨Or.inl (le_trans (hiss hft) hpl.1), by omega, Or.inr (Or.inr (Or.inl ⟨hres, hrxt_lt.1, le_of_lt hpl.2.1⟩)),
            fun _ ht _ => absurd hrxt_lt.2 (by rw [ht]; exact Nat.lt_irrefl 0)⟩,
            fun _ hd => by
              rcases hd with hno | ⟨_, hsm⟩
              · rw [hres] at hno; cases hno
              · exfalso
                have e := congrArg UScalar.val hsm
                have := hpl.2.1
                omega⟩)
  · -- TimeWait
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho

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
    unfold output.Conn.plan_syn at hp
    split at hp
    · obtain rfl := Option.some.inj (ok_inj hp); exact ⟨hfl, rfl⟩
    · rename_i hne; exact absurd hni hne
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact syn_case _ (by unfold arrive.SYN; decide) p ho
  · unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact syn_case _ (by unfold arrive.SYN arrive.ACK; decide) p ho
    · rename_i hne; exact absurd hni hne
  any_goals (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact syn_case _ (by unfold arrive.SYN arrive.ACK; decide) p ho
    · rename_i hne; exact absurd hni hne)
  exact absurd hst hntw

theorem plan_gives_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl :=
  (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).1

/-- **The planner side of a send** (`output.Conn.plan`): with no resend owed, a planned
segment that uses sequence space starts at SND.NXT and is a SYN, window-bounded text, a FIN
alone, or a persist probe (`PlanKind`). -/
theorem plan_gives_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanCursor c pl :=
  fun noResend occupied =>
    (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2 occupied
      (Or.inl noResend)

/-- **A planned segment with text at SND.MAX** (`output.Conn.plan`), whatever resend is owed,
starts at SND.NXT and is a SYN, window-bounded text, a FIN alone, a persist probe or Limited
Transmit (`PlanKind`): a resend owed plans its segment below SND.MAX (`plan_first_ok`,
`plan_lost_within`) or falls back to `plan_new`. -/
theorem plan_text_at_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (positive : 0 < pl.text.val) (atMax : pl.seq = c.incarnation.send.max) :
    pl.seq = c.incarnation.send.next ∧ PlanKind c pl :=
  (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2
    (Or.inl positive) (Or.inr ⟨positive, atMax⟩)

/-- **Where an occupying planned segment starts** (`output.Conn.plan`): at SND.NXT, or it is the
segment `plan_first` gives with the first segment owed again, or the one `plan_lost` gives with the
lost segments owed again. -/
theorem plan_owed_origin {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq = c.incarnation.send.next ∨
      (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) := by
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · -- Closed
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- Listen
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- SynSent
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl ((plan_syn_facts iR iM eR eM c arrive.SYN p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.FIN; decide) ho).2 occ).1
  · -- SynReceived
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho).2 occ).1
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      have hc_eq : { c with incarnation.send := { c.incarnation.send with fin := f } } = c := by rw [hf_eq]
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          exact Or.inl rfl
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by rw [hst]; intro hc; cases hc
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho).2 occ).1
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl ((plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [Bool.false_eq_true, ↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.First } = c := by cases c; simp_all
          rw [hc2] at hop
          exact Or.inr (Or.inl ⟨rfl, hop⟩)
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl ((plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          exact Or.inr (Or.inr ⟨rfl, hop⟩))
  · -- TimeWait
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1

#print axioms plan_owed_origin

#print axioms plan_gives_facts

#print axioms plan_unsent_syn

#print axioms plan_gives_cursor

#print axioms plan_text_at_max

end TcpLayerTopTimersBurstSent

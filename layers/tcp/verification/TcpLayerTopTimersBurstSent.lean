import TcpLayerTopTimersBurstRows
import TcpLayerTopTimersEmitSent

/-!
# Phase 4 (`TcpLayerTopTimersBurstSent`): `sent_burst_lt`, `offer_burst_le`, `choose_len_burst_le`

Proves:
- `PlanProgress`: exact 5-way progress classification of `output.Conn.plan c = ok (.Segment pl)`
- `sent_burst_lt`: `output.Conn.sent c built now = ok c1 → rowBurstLt now c c1`
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_burst_le`: host `burst`
  never increases during `Tcp.choose_len` (when every row satisfies `BurstRowWf`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-! ## Helper bit & arithmetic lemmas -/

private theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  rw [core.num.U64.saturating_add_val_eq, Nat.min_comm]
  simp [U64.max]

private theorem timerReached_of_not (t clk : U64) (h : ¬ (t.val < seq.FAR.val ∧ t.val ≤ clk.val)) :
    timerReached t clk = 0 := by
  unfold timerReached; simp [h]

private theorem timerReached_far (clk : U64) : timerReached seq.FAR clk = 0 := by
  unfold timerReached; simp

private theorem timerReached_sat_add_pos (now d : U64) (hd : 0 < d.val) :
    timerReached (core.num.U64.saturating_add now d) now = 0 := by
  apply timerReached_of_not
  rw [sat_add_val, far_val]
  have hmax : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  intro ⟨h1, h2⟩
  omega

private theorem timerReached_mono_ge (t1 t2 clk : U64) (hle : t1.val ≤ t2.val) :
    timerReached t2 clk ≤ timerReached t1 clk := by
  unfold timerReached
  split
  · rename_i h2
    have h1 : t1.val < seq.FAR.val ∧ t1.val ≤ clk.val := ⟨by omega, by omega⟩
    simp [h1]
  · exact Nat.zero_le _

private theorem rto_ms_val' {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (rto : U64)
    (h : conn.Conn.rto_ms iR iM eR eM c = ok rto) :
    rto.val = min c.incarnation.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hrv : r.val = c.incarnation.rtt.rto.val := by
    have hsp := RttProofs.tcp_rto_spec c.incarnation.rtt
    rw [hr] at hsp
    simpa [RttProofs.tcp] using hsp
  simp only [lift, bind_ok] at h
  have hfar128 : (UScalar.cast UScalarTy.U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]
    have hlt : seq.FAR.val < 2 ^ UScalarTy.U128.numBits := by
      rw [far_val]; decide
    exact Nat.mod_eq_of_lt hlt
  split at h
  · rename_i hgt; obtain rfl := ok_inj h
    have : seq.FAR.val < r.val := by rw [← hfar128]; exact hgt
    omega
  · rename_i hle; obtain rfl := ok_inj h
    have hlev : r.val ≤ seq.FAR.val := by
      have : ¬ (UScalar.cast UScalarTy.U128 seq.FAR).val < r.val := hle
      rw [hfar128] at this; omega
    rw [UScalar.cast_val_eq]
    have hlt64 : r.val < 2 ^ UScalarTy.U64.numBits := by
      have hf : seq.FAR.val = 18446744073709551615 := far_val
      have h2 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt64, hrv]; omega

private theorem add_ok_val64 (a b c : U64) (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

private theorem sub_ok_val64 (a b c : U64) (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val :=
  sub_ok a b c h

private theorem from_u64_bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

private theorem syn_fin_bits_syn : ((arrive.SYN : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.SYN := by
  unfold arrive.SYN arrive.FIN; decide

private theorem syn_ack_bits_syn : (((arrive.SYN ||| arrive.ACK) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.SYN := by
  unfold arrive.SYN arrive.ACK arrive.FIN; decide

private theorem fin_ack_bits_fin : (((arrive.FIN ||| arrive.ACK) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  unfold arrive.SYN arrive.ACK arrive.FIN; decide

private theorem ack_bits_syn_fin : ((arrive.ACK : U8) &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  unfold arrive.SYN arrive.ACK arrive.FIN; decide

private theorem ack_psh_bits_syn_fin : (((arrive.ACK ||| arrive.PSH) : U8) &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  unfold arrive.SYN arrive.ACK arrive.PSH arrive.FIN; decide

private theorem ack_psh_fin_bits_fin :
    ((((arrive.ACK ||| arrive.PSH) ||| arrive.FIN) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  unfold arrive.SYN arrive.ACK arrive.PSH arrive.FIN; decide

private theorem syn_fin_nonzero_has_bit (flags : U8)
    (hne : (flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true ∨
    (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
  by_contra h
  have h1 : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = 0#u8 := by
    by_contra h1; apply h; left; simpa [bne_iff_ne] using h1
  have h2 : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) = 0#u8 := by
    by_contra h2; apply h; right; simpa [bne_iff_ne] using h2
  apply hne; apply UScalar.eq_of_val_eq
  have hbv : (flags &&& (arrive.SYN ||| arrive.FIN)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq; intro k hk
    have hs1 := congrArg (fun x : BitVec 8 => x[k]) (congrArg UScalar.bv h1)
    have hf1 := congrArg (fun x : BitVec 8 => x[k]) (congrArg UScalar.bv h2)
    have hs_k : ∀ m : Fin 8, arrive.SYN.bv[m.val]'(m.isLt) = decide (m.val = 1) := by
      unfold arrive.SYN; decide
    have hf_k : ∀ m : Fin 8, arrive.FIN.bv[m.val]'(m.isLt) = decide (m.val = 0) := by
      unfold arrive.FIN; decide
    simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or] at hs1 hf1 ⊢
    rw [hs_k ⟨k, hk⟩, hf_k ⟨k, hk⟩] at hs1 hf1 ⊢
    have h0k : (0#u8).bv[k] = false := by
      have h0 : ∀ m : Fin 8, (0#u8).bv[m.val]'(m.isLt) = false := by decide
      exact h0 ⟨k, hk⟩
    have h0k' : (0#8 : BitVec 8)[k] = false := by simp
    rw [h0k] at hs1 hf1; rw [h0k']
    by_cases hk0 : k = 0
    · subst hk0; simpa using hf1
    · by_cases hk1 : k = 1
      · subst hk1; simpa using hs1
      · simp [hk0, hk1]
  exact congrArg BitVec.toNat hbv

private theorem ack_fin_bits_fin :
    (((arrive.ACK ||| arrive.FIN) : U8) &&& (arrive.SYN ||| arrive.FIN)) = arrive.FIN := by
  unfold arrive.SYN arrive.ACK arrive.FIN; decide

/-! ## 1. `PlanFacts` classification of `output.Conn.plan` -/

/-- Exact progress property of a planned segment `pl` on row `c`:
at least one strictly decreasing component in `output.Conn.sent` (`send.next`,
`resend`, `keep_alive_owed`, or `ack_owed`). -/
structure PlanFacts {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop where
  seq_ge_una_or_ka :
    c.incarnation.send.iss.val ≤ pl.seq.val ∨
    (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text = 0#u64 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧
      c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ c.incarnation.send.max = c.incarnation.send.una)
  seq_le_max : pl.seq.val ≤ c.incarnation.send.max.val
  progress :
    let syn := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0
    let fin := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0
    let endPos := pl.seq.val + pl.text.val + syn + fin
    (c.incarnation.send.next.val < endPos ∧ pl.seq.val < endPos) ∨
    (c.incarnation.resend = conn.Resend.First) ∨
    (c.incarnation.resend = conn.Resend.Lost ∧ c.incarnation.send_cold.rxt.val < pl.seq.val + pl.text.val ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val) ∨
    (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ pl.seq.val < c.incarnation.send.next.val ∧
      pl.text = 0#u64 ∧ (pl.flags &&& arrive.FIN) = 0#u8 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ c.incarnation.send.max = c.incarnation.send.una ∧
      c.incarnation.state ≠ .TimeWait) ∨
    (c.incarnation.ack_owed = true ∧ (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧ pl.text = 0#u64)

theorem PlanFacts.at_clock {B E : Type} {row : conn.Conn B E} {plan : output.Plan}
    (facts : PlanFacts row plan) (clock : U64) : PlanFacts (rowAtClock clock row) plan :=
  ⟨facts.seq_ge_una_or_ka, facts.seq_le_max, facts.progress⟩

/-- The source kind of an occupying segment that `output.Conn.plan` gives
(`layers/tcp/src/output.rs`): a SYN; new or rewound text taken by `sendable_unsent`,
which lies within the send window and cwnd from SND.UNA; a FIN alone (`fin_goes` has no
window check); a persist probe (`reached(persist, now)`, `plan_new` and
`plan_new_cold`, which may go at SND.WND = 0); or Limited Transmit. -/
def PlanKind {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true ∨
  (0 < pl.text.val ∧
    c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) ∨
  (pl.text = 0#u64 ∧ (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true ∧
    (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false) ∨
  seq.reached c.incarnation.timers.persist c.now = ok true ∨
  TcpLayerSegmentOut.LimitedTransmitPlan c pl

/-- The planner side of a send: with no resend owed, a planned segment that uses
sequence space starts at SND.NXT and has one of the `PlanKind` sources. -/
def PlanCursor {B E : Type} (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  c.incarnation.resend = .No → (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    pl.seq = c.incarnation.send.next ∧ PlanKind c pl

theorem PlanCursor.at_clock {B E : Type} {row : conn.Conn B E} {plan : output.Plan}
    (cursor : PlanCursor row plan) (clock : U64) : PlanCursor (rowAtClock clock row) plan := by
  intro noResend occupied
  obtain ⟨start, kind⟩ := cursor noResend occupied
  refine ⟨start, ?_⟩
  rcases kind with syn | text | fin | reached | limited
  · exact Or.inl syn
  · exact Or.inr (Or.inl text)
  · exact Or.inr (Or.inr (Or.inl fin))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simp only [seq.reached, Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq,
      UScalar.le_equiv, UScalar.lt_equiv] at reached ⊢
    exact ⟨reached.1.trans (rowAtClock_mono clock row), reached.2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr limited)))

private theorem quiet_cursor {B E : Type} (c : conn.Conn B E) (pl : output.Plan)
    (ht : pl.text = 0#u64) (hf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) :
    PlanCursor c pl := by
  intro _ hocc
  rw [ht, hf] at hocc
  have z : (0#u64 : U64).val = 0 := rfl
  rcases hocc with h | h
  · rw [z] at h; exact absurd h (Nat.lt_irrefl 0)
  · exact absurd rfl h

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

theorem plan_ack_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (_hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (_hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    PlanFacts c pl ∧ PlanCursor c pl := by
  have hq := plan_ack_quiet iR iM eR eM c pl h
  refine ⟨?_, quiet_cursor c pl hq.1 hq.2⟩
  unfold output.Conn.plan_ack at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    have hao : c.incarnation.ack_owed = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
    obtain rfl := Option.some.inj (ok_inj h)
    exact ⟨Or.inl (le_trans hiss_una huna_max), le_refl _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨hao, by dsimp only; unfold arrive.ACK; decide, rfl⟩)))⟩
  · cases (ok_inj h)

private theorem plan_syn_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hsyn_bit : (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true)
    (h : output.Conn.plan_syn iR iM eR eM c flags = ok (some pl)) :
    PlanFacts c pl ∧ PlanCursor c pl := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i heq
    obtain rfl := Option.some.inj (ok_inj h)
    have hni : c.incarnation.send.next.val = c.incarnation.send.iss.val := congrArg UScalar.val heq
    refine ⟨⟨Or.inl (by dsimp only; exact le_refl _), le_trans hiss_una huna_max, Or.inl ?_⟩,
      fun _ _ => ⟨heq.symm, Or.inl hsyn_bit⟩⟩
    dsimp only; rw [hsyn_bit]; simp only [↓reduceIte]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0]; split <;> constructor <;> omega
  · exact plan_ack_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max h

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
    PlanFacts c pl ∧ PlanCursor c pl := by
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  have hb2_iff : b2 = true ↔ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
    cases hka : c.incarnation.keep_alive_owed <;> rw [hka] at hb2 <;> obtain rfl := ok_inj hb2 <;> simp
  split at h
  · rename_i hka
    have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ c.incarnation.send.max = c.incarnation.send.una := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
      exact ⟨hb2_iff.1 hka.1.1, hka.1.2⟩
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain rfl := output.Planned.Segment.inj (ok_inj h)
    obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.incarnation.send.next 1#u64 i1 hi1
    have h1v : (1#u64).val = 1 := rfl
    rw [h1v] at h1le hi1v
    refine ⟨⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩, by dsimp only; omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
        ack_bits_syn_fin, hka'.2, hntw⟩)))⟩, quiet_cursor c _ rfl ack_bits_syn_fin⟩
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hq := plan_ack_quiet iR iM eR eM c_ack p ho
      have hpf := (plan_ack_facts iR iM eR eM c_ack p
        (by rw [hc_ack.1]; exact hiss_una) (by rw [hc_ack.1]; exact huna_max)
        (by rw [hc_ack.1]; exact hiss_next) (by rw [hc_ack.1]; exact hnext_max) ho).1
      refine ⟨⟨?_, by rw [← hc_ack.1]; exact hpf.seq_le_max, ?_⟩, quiet_cursor c p hq.1 hq.2⟩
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
    PlanFacts c pl ∧ PlanCursor c pl := by
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  split at h
  · rename_i hgo
    have hreached : seq.reached c.incarnation.timers.persist c.now = ok true := by
      have hb : b1 = true := by
        simp only [Bool.and_eq_true] at hgo; exact hgo.1.1.1.1.2
      rw [← hb]; exact hb1
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨fits, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hf
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hfv : 0 < fits.val := hf
      exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega)⟩,
        fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega)⟩,
        fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩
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
    PlanFacts c pl ∧ PlanCursor c pl := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨rroom, _, h⟩ := bind_ok_inv h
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
      PlanFacts c pl ∧ PlanCursor c pl := by
    intro h0
    obtain ⟨bf, _, h0⟩ := bind_ok_inv h0
    split at h0
    · simp only [lift, bind_ok] at h0
      obtain rfl := output.Planned.Segment.inj (ok_inj h0)
      have hfinb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        unfold arrive.SYN arrive.ACK arrive.FIN; decide
      have hsynb : ((((arrive.ACK ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        unfold arrive.SYN arrive.ACK arrive.FIN; decide
      refine ⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_⟩,
        fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, hfinb, hsynb⟩))⟩⟩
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
      split at h <;>
        (obtain rfl := output.Planned.Segment.inj (ok_inj h)
         exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega)⟩,
          fun _ _ => ⟨rfl, Or.inr (Or.inl ⟨htv, hbound⟩)⟩⟩)
    · exact hfb h
  · exact hfb h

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
    PlanFacts c pl ∧ PlanCursor c pl := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact plan_ecn_hold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨hold, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨s, r1, text⟩, hs_eq, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_c : s = c.incarnation.send ∧ (text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) := by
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
          exact ⟨hs1_c.1, bound⟩
        · obtain ⟨e1, e23⟩ := Prod.mk.inj (ok_inj hs_eq)
          obtain ⟨-, e3⟩ := Prod.mk.inj e23
          subst e1 e3
          exact ⟨rfl, Or.inl rfl⟩
      obtain ⟨hs_c, htext_b⟩ := hs_c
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
          refine ⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_⟩, fun _ _ => ⟨rfl, ?kind⟩⟩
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
          exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega)⟩,
            fun _ _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩
      · exact plan_persist_tail_facts iR iM eR eM c
          { c with incarnation.congestion := { c.incarnation.congestion with recovery := r, repair := r1 } } u mss ts_room
          (!((in_fast && hold))) pl
          ⟨rfl, rfl, rfl⟩ hiss_una huna_max hiss_next hnext_max hntw h

    · exact plan_persist_tail_facts iR iM eR eM c
        { c with incarnation.congestion := { c.incarnation.congestion with recovery := r } } u mss ts_room
        (!((in_fast && hold))) pl
        ⟨rfl, rfl, rfl⟩ hiss_una huna_max hiss_next hnext_max hntw h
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
    PlanFacts c pl ∧ PlanCursor c pl := by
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
      refine ⟨⟨Or.inl hiss_next, hnext_max, Or.inl ?_⟩, fun _ _ => ⟨rfl, ?kind⟩⟩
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
      exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega)⟩,
        fun _ _ => ⟨rfl, Or.inr (Or.inl ⟨ht_pos, htext_b.resolve_left (by omega)⟩)⟩⟩
  · obtain ⟨b2, h2, h⟩ := bind_ok_inv h
    split at h
    · rename_i hgo
      simp only [lift, bind_ok] at h
      have hreached : seq.reached c.incarnation.timers.persist c.now = ok true := by
        have h' : b2 = true := by
          simp only [Bool.and_eq_true] at hgo; exact hgo.1.1.1
        rw [← h']; exact h2
      obtain ⟨fits, _, h⟩ := bind_ok_inv h
      split at h
      · rename_i hf; obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have : 0 < fits.val := hf
        exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; constructor <;> omega)⟩,
          fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact ⟨⟨Or.inl hiss_next, hnext_max, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; constructor <;> omega)⟩,
          fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl hreached)))⟩⟩
    · obtain ⟨b3, h3, h⟩ := bind_ok_inv h
      have h3_iff : b3 = true ↔ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed := by
        cases hka : c.incarnation.keep_alive_owed <;> rw [hka] at h3 <;> obtain rfl := ok_inj h3 <;> simp
      split at h
      · rename_i hka
        have hka' : c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ c.incarnation.send.max = c.incarnation.send.una := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
          exact ⟨h3_iff.1 hka.1.1, hka.1.2⟩
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.incarnation.send.next 1#u64 i1 hi1
        have h1v : (1#u64).val = 1 := rfl
        rw [h1v] at h1le hi1v
        refine ⟨⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩, by dsimp only; omega,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
            ack_bits_syn_fin, hka'.2, hntw⟩)))⟩, quiet_cursor c _ rfl ack_bits_syn_fin⟩
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho

private theorem plan_new_cold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanCursor c pl := by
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
    refine ⟨⟨Or.inl (by rw [atNext]; exact hiss_next), by rw [atNext]; exact hnext_max, Or.inl ?_⟩,
      fun _ _ => ⟨atNext, Or.inr (Or.inr (Or.inr (Or.inr bounds)))⟩⟩
    rw [atNext]
    constructor <;> omega
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact plan_new_tx_facts iR iM eR eM c u true pl hiss_una huna_max hiss_next hnext_max hntw h
      · obtain ⟨⟨a, text⟩, ha, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have ha_eq : a = c.incarnation.agreed := by
          split at ha
          · obtain ⟨_, _, ha⟩ := bind_ok_inv ha
            exact (Prod.mk.inj (ok_inj ha)).1.symm
          · exact (Prod.mk.inj (ok_inj ha)).1.symm
        rw [ha_eq] at h
        have textBound : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
            c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
          split at ha
          · obtain ⟨t, counted, ha⟩ := bind_ok_inv ha
            obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            exact sendable_pick_bound iR iM eR eM c true u c.incarnation.agreed.send_mss t t
              (by simpa only [↓reduceIte] using counted) (Nat.le_refl _)
          · obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            exact Or.inl rfl
        exact plan_new_text_facts iR iM eR eM c u text pl hiss_una huna_max hiss_next hnext_max hntw textBound h
    · exact plan_new_tx_facts iR iM eR eM c u false pl hiss_una huna_max hiss_next hnext_max hntw h

private theorem plan_new_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanCursor c pl := by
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
      PlanFacts c pl ∧ PlanCursor c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact plan_new_cold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw hb
    · obtain ⟨⟨a, text⟩, ha, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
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
      exact plan_new_text_facts iR iM eR eM c u text pl hiss_una huna_max hiss_next hnext_max hntw htext_b hb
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
        exact plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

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
    PlanFacts c pl ∧ PlanCursor c pl := by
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
      exact plan_syn_facts iR iM eR eM c arrive.SYN p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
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
        exact plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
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
          refine ⟨⟨Or.inl (hiss_next hft), hnext_max hft, Or.inl ?_⟩,
            fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩⟩
          dsimp only
          rw [this]; simp
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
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
        exact plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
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
          exact ⟨⟨Or.inl (le_trans (hiss hft) hok.1), hle_m, Or.inr (Or.inl hres)⟩,
            fun hno _ => by rw [hres] at hno; cases hno⟩
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          obtain ⟨lw, hap, hle_max⟩ := hlost hft hns hres
          have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c p hop hap hle_max
          have hrxt_lt : c.incarnation.send_cold.rxt.val < p.seq.val + p.text.val := by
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
                rw [hpa.1, hpa.2]; omega
          simp only [conn.Conn.send, conn.Conn.agreed] at hpl
          exact ⟨⟨Or.inl (le_trans (hiss hft) hpl.1), by omega, Or.inr (Or.inr (Or.inl ⟨hres, hrxt_lt, le_of_lt hpl.2.1⟩))⟩,
            fun hno _ => by rw [hres] at hno; cases hno⟩)
  · -- TimeWait
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho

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
  (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2

/-! ## 2. `output.Conn.sent` strictly decreases `rowBurstLt` -/

private theorem after_fin_sent_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : output.Conn.after_fin_sent iR iM eR eM c = ok c') :
    c' = { c with incarnation.state := c'.incarnation.state, reopen := c'.reopen } ∧
    (c'.incarnation.state = c.incarnation.state ∨
     (c.incarnation.state = .SynReceived ∧ c'.incarnation.state = .FinWait1) ∨
     (c.incarnation.state = .Established ∧ c'.incarnation.state = .FinWait1) ∨
     (c.incarnation.state = .CloseWait ∧ c'.incarnation.state = .LastAck)) ∧
    (c'.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ c'.reopen.from_tw = false)) := by
  have selected := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM c
  rw [selected] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, ?_, ?_⟩
  · cases hst : c.incarnation.state <;> simp [hst]
  · cases hst : c.incarnation.state <;> simp [hst]
    cases htw : c.reopen.from_tw <;> simp [htw]

private theorem sent_karn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sq en pm now : U64)
    (h : output.Conn.sent_karn iR iM eR eM c sq en pm now = ok c') :
    c' = { c with incarnation.karn := c'.incarnation.karn } := by
  unfold output.Conn.sent_karn at h
  split at h
  · obtain rfl := ok_inj h; rfl
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs_eq : s = c.incarnation.agreed.stamps := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    split at h <;> (obtain rfl := ok_inj h; rw [hs_eq])

private theorem sent_cold_tail_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (h : TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM c pl pm endSeq now = ok c') :
    c' = { c with
      incarnation.cold_mask := c'.incarnation.cold_mask, incarnation.probe_answered := c'.incarnation.probe_answered,
      incarnation.retrans := c'.incarnation.retrans, incarnation.ecn := c'.incarnation.ecn, incarnation.send_cold := c'.incarnation.send_cold } ∧
    c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
    (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.incarnation.probe_answered = c.incarnation.probe_answered ∨
      (c.incarnation.probe_answered = conn.Answered.Yes ∧ c'.incarnation.probe_answered = conn.Answered.No)) ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.retrans.first_handoff = c.retrans.first_handoff ∧
    c'.ecn.timer_hold = c.ecn.timer_hold := by
  unfold TcpLayerTopTimersEmitSent.sentColdTail at h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  have hs1_f : self1 = { c with incarnation.probe_answered := self1.incarnation.probe_answered, incarnation.retrans := self1.incarnation.retrans } ∧
      (self1.incarnation.probe_answered = c.incarnation.probe_answered ∨
        (c.incarnation.probe_answered = conn.Answered.Yes ∧ self1.incarnation.probe_answered = conn.Answered.No)) ∧
      self1.retrans.first_handoff = c.retrans.first_handoff := by
    split at hs1
    · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
      obtain rfl := ok_inj hs1
      split
      · exact ⟨rfl, Or.inl rfl, rfl⟩
      · dsimp only
        split
        · refine ⟨rfl, ?_, rfl⟩
          cases c.incarnation.probe_answered
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
        · exact ⟨rfl, Or.inl rfl, rfl⟩
    · obtain rfl := ok_inj hs1; exact ⟨rfl, Or.inl rfl, rfl⟩
  obtain ⟨⟨e, b⟩, heb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have he_eq : e = self1.incarnation.agreed.ecn := by
    cases he : self1.incarnation.agreed.ecn <;> rw [he] at heb <;> exact (Prod.mk.inj (ok_inj heb)).1.symm
  simp only [lift, bind_ok] at h
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  have hs2_f : self2 = { self1 with incarnation.cold_mask := self2.incarnation.cold_mask, incarnation.ecn := self2.incarnation.ecn } ∧
      (self2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      self2.ecn.timer_hold = self1.ecn.timer_hold := by
    split at hs2
    · obtain ⟨mask, run, deferred⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM _
      rw [run] at hs2
      obtain rfl := ok_inj hs2
      exact ⟨by rw [he_eq], deferred, rfl⟩
    · obtain rfl := ok_inj hs2; exact ⟨by rw [he_eq], rfl, rfl⟩
  obtain ⟨⟨r, b1⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr_eq : r = self2.incarnation.congestion.recovery := by
    cases hr0 : self2.incarnation.congestion.recovery <;> rw [hr0] at hr <;> exact (Prod.mk.inj (ok_inj hr)).1.symm
  obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
    self2.incarnation.send_cold self2.incarnation.send.una pl.seq pm endSeq self2.incarnation.send.window (pl.flags &&& arrive.SYN) b1
  rw [timedRun, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
  have hsc_fields : sc.rxt = self2.incarnation.send_cold.rxt ∧ sc.iw_sent = self2.incarnation.send_cold.iw_sent := by
    have timedFields : timed.rxt = self2.incarnation.send_cold.rxt ∧ timed.iw_sent = self2.incarnation.send_cold.iw_sent := by
      rw [timedFrame]
      exact ⟨rfl, rfl⟩
    split at hsc <;> (obtain rfl := ok_inj hsc; exact timedFields)
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, _⟩, hs, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = self2.incarnation.agreed.stamps := by
    cases hs0 : self2.incarnation.agreed.stamps <;> rw [hs0] at hs <;> exact (Prod.mk.inj (ok_inj hs)).1.symm
  have hfin : c' = { self2 with incarnation.send_cold := c'.incarnation.send_cold } ∧ c'.incarnation.send_cold.rxt = sc.rxt ∧ c'.incarnation.send_cold.iw_sent = sc.iw_sent := by
    split at h
    · split at h
      · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
      · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
    · obtain rfl := ok_inj h; exact ⟨by rw [hs_eq, hr_eq], rfl, rfl⟩
  refine ⟨by rw [hfin.1, hs2_f.1, hs1_f.1], by rw [hfin.2.1, hsc_fields.1, hs2_f.1, hs1_f.1],
    by rw [hfin.1, hs2_f.2.1, hs1_f.1], by rw [hfin.1, hs2_f.1]; exact hs1_f.2.1,
    by rw [hfin.2.2, hsc_fields.2, hs2_f.1, hs1_f.1],
    by rw [hfin.1, hs2_f.1]; exact hs1_f.2.2,
    by rw [hfin.1, hs2_f.2.2, hs1_f.1]⟩

private theorem sent_cold_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c' = { c with
      incarnation.cold_mask := c'.incarnation.cold_mask, incarnation.probe_answered := c'.incarnation.probe_answered,
      incarnation.retrans := c'.incarnation.retrans, incarnation.ecn := c'.incarnation.ecn, incarnation.send_cold := c'.incarnation.send_cold } ∧
    c'.incarnation.send_cold.rxt = c.incarnation.send_cold.rxt ∧
    (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c'.incarnation.probe_answered = c.incarnation.probe_answered ∨
      (c.incarnation.probe_answered = conn.Answered.Yes ∧ c'.incarnation.probe_answered = conn.Answered.No)) ∧
    c'.retrans.first_handoff = c.retrans.first_handoff ∧
    c'.ecn.timer_hold = c.ecn.timer_hold := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
      exact ⟨h1, h2, h3, h4, marker, hold⟩
  · obtain ⟨h1, h2, h3, h4, _, marker, hold⟩ := sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now h
    exact ⟨h1, h2, h3, h4, marker, hold⟩

private theorem sent_cold_count {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (run : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.send_cold.iw_sent =
      if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
      then (TcpLayerTopTimersEmitSent.scIW c pl pm endSeq).iw_sent
      else c.incarnation.send_cold.iw_sent := by
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at run
  split at run
  · rw [ite_eq_left (by assumption)]
    split at run
    · obtain rfl := ok_inj run
      rfl
    · exact (sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now run).2.2.2.2.1
  · rw [ite_eq_right (by assumption)]
    exact (sent_cold_tail_fields iR iM eR eM _ c' pl pm endSeq now run).2.2.2.2.1

private theorem scIW_count_congr {B E : Type} (c d : conn.Conn B E)
    (pl : output.Plan) (prevMax endSeq : U64)
    (same : c.incarnation.send_cold.iw_sent = d.incarnation.send_cold.iw_sent) :
    (TcpLayerTopTimersEmitSent.scIW c pl prevMax endSeq).iw_sent =
      (TcpLayerTopTimersEmitSent.scIW d pl prevMax endSeq).iw_sent := by
  unfold TcpLayerTopTimersEmitSent.scIW
  split <;> simp only [same]

private theorem offer_window_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

private theorem offered_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (f : U16)
    (h : arrive.Conn.offered iR iM eR eM c f = ok c') :
    c' = { c with incarnation.recv := c'.incarnation.recv } := by
  unfold arrive.Conn.offered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

private theorem burst_fields_congr {B E : Type} (now : U64) (a b : conn.Conn B E)
    (h1 : a.incarnation.probe_answered = b.incarnation.probe_answered) (h2 : a.reset = b.reset)
    (h3 : a.incarnation.state = b.incarnation.state) (h4 : a.incarnation.cold_mask = b.incarnation.cold_mask)
    (h5 : a.reopen = b.reopen) (h6 : a.incarnation.timers.time_wait = b.incarnation.timers.time_wait)
    (h7 : a.incarnation.timers.idle = b.incarnation.timers.idle) (h8 : a.incarnation.timers.retransmit = b.incarnation.timers.retransmit)
    (h9 : a.incarnation.timers.ack = b.incarnation.timers.ack) (h10 : a.incarnation.isn = b.incarnation.isn) (h11 : a.incarnation.send = b.incarnation.send)
    (h12 : a.incarnation.resend = b.incarnation.resend) (h13 : a.incarnation.send_cold = b.incarnation.send_cold)
    (h14 : a.incarnation.keep_alive_owed = b.incarnation.keep_alive_owed) (h15 : a.incarnation.ack_owed = b.incarnation.ack_owed)
    (sameFarTimeWait : a.incarnation.tw_at_far = b.incarnation.tw_at_far) :
    probeAnsBit a = probeAnsBit b ∧ tickingCount now a = tickingCount now b ∧
    resetBit a = resetBit b ∧ rowSendProgress a = rowSendProgress b := by
  refine ⟨by unfold probeAnsBit; rw [h1, h5], by unfold tickingCount; rw [h3, h4, sameFarTimeWait, h6, h7, h8, h9],
    by unfold resetBit; rw [h2], ?_⟩
  unfold rowSendProgress synUnsentBit resendRank; simp only [h3, h4, h10, h11, h12, h13, h14, h15]

private abbrev SentTup (B E : Type) : Type :=
    conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 ×
    U8 × Bool × U16 × U64 × U64 × conn.Ends × U64 × Usize × conn.Agreed ×
    U64 × U64 × U64 × U64 × U64 × U64 × conn.Sending ×
    conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp × fictionet_core.rtt.TcpConfig ×
    conn.Opened × conn.Isn × U8 × conn.Answered ×
    U64 × U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
    conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState ×
    conn.SendCold × conn.RecvCold × conn.Cc × Bool × Option conn.RecoveryExit × conn.Settings ×
    Bool × Bool × U64 × conn.Bound × conn.Reset × U64 × conn.Reports × conn.ReopenState ×
    assemble.Runs E × ring.Ring B × ring.Ring B × assemble.Runs E × Bool

private def tupToConn {B E : Type} : SentTup B E → conn.Conn B E
  | (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, rttConfig, opened, isn, probesUnanswered, probeAnswered,
    lastHeard, keepAliveFrom, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, twAtFar, recoveryExit, settings,
    owes, changed, now, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, _) =>
    { incarnation := {
        state, ack_owed := ackOwed, idle, resend, keep_alive_owed := keepAliveOwed,
        ts_recent := tsRecent, cold_mask := coldMask, has_rx_ack_window := hasRxAckWindow,
        last_rx_ack_window := lastRxAckWindow, last_ack_sent := lastAckSent, last_send := lastSend,
        ends, tx_base_sum := txBaseSum, tx_max_len := txMaxLen, agreed,
        timers := { retransmit, persist, time_wait := timeWait, ack, idle := idleTimer, wake },
        send, recv, congestion, rtt, rtt_config := rttConfig, opened, isn,
        probes_unanswered := probesUnanswered, probe_answered := probeAnswered,
        last_heard := lastHeard, keep_alive_from := keepAliveFrom, outstanding_since := outstandingSince,
        keep_alive_at := keepAliveAt, user_timeout_at := userTimeoutAt, soft_error := softError,
        retrans, karn, challenge, ecn, send_cold := sendCold, recv_cold := recvCold, cc, tw_at_far := twAtFar },
      recovery_exit := recoveryExit, settings, owes, changed, now, bound, reset, generation, reports, reopen, sacked,
      send_buffer := sendBuffer, recv_buffer := recvBuffer, early }

/-- The translated step of `output.Conn.sent` before final timer settlement. -/
private def sentTupStep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool) :
    Result (SentTup B E) :=
    if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (prev_max = self5.incarnation.send.una)))) ||
      (((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
      (plan.seq < prev_max))
    then
      do
      let rto ←
        conn.Conn.rto_ms iR
          iM eR
          eM
          self5
      let (s4, b9, i27, r10, ka1, i28, i29, b10, i30, i31, i32, e1, i33, i34,
        a2, «at», i35, i36, i37, i38, i39, s5, r11, c2, t1, tc1, o2, i40,
        i41, a3, i42, i43, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3,
        b11, rexB, s6, b12, b13, i47, b14, r12, i48, r13, rs1, r14, r15, r16, r17,
        tc_in2) ←
        if plan.text > 0#u64
        then
          do
          let i49 ←
            seq.max64 self5.incarnation.send_cold.largest_flight_segment
              plan.text
          let i50 ← lift (conn.COLD_TX ||| conn.COLD_IW)
          let i51 ← lift (i50 ||| conn.COLD_LIMITED)
          let i52 ← lift (self5.incarnation.cold_mask &&& i51)
          let self6 ←
            if i52 != 0#u8
            then
              output.Conn.sent_cold iR
                iM eR
                eM
                {
                  self5
                    with
                    incarnation :=
                      {
                        self5.incarnation
                          with
                          send_cold :=
                            {
                              self5.incarnation.send_cold
                                with
                                largest_flight_segment := i49
                            }
                      }
                } plan prev_max end1 now
            else
              ok
                {
                  self5
                    with
                    incarnation :=
                      {
                        self5.incarnation
                          with
                          send_cold :=
                            {
                              self5.incarnation.send_cold
                                with
                                largest_flight_segment := i49
                            }
                      }
                }
          let (i53, b15) ←
            if self6.incarnation.timers.persist != seq.FAR
            then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc_in)
          ok (self6.incarnation.state, self6.incarnation.ack_owed,
            self6.incarnation.idle, self6.incarnation.resend,
            self6.incarnation.keep_alive_owed, self6.incarnation.ts_recent,
            self6.incarnation.cold_mask, self6.incarnation.has_rx_ack_window,
            self6.incarnation.last_rx_ack_window,
            self6.incarnation.last_ack_sent, now, self6.incarnation.ends,
            self6.incarnation.tx_base_sum, self6.incarnation.tx_max_len,
            self6.incarnation.agreed, self6.incarnation.timers.retransmit, i53,
            self6.incarnation.timers.time_wait, self6.incarnation.timers.ack,
            self6.incarnation.timers.idle, self6.incarnation.timers.wake,
            self6.incarnation.send, self6.incarnation.recv,
            self6.incarnation.congestion, self6.incarnation.rtt,
            self6.incarnation.rtt_config, self6.incarnation.opened,
            self6.incarnation.isn, self6.incarnation.probes_unanswered,
            self6.incarnation.probe_answered, self6.incarnation.last_heard,
            self6.incarnation.keep_alive_from,
            self6.incarnation.outstanding_since,
            self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
            self6.incarnation.soft_error, self6.incarnation.retrans,
            self6.incarnation.karn, self6.incarnation.challenge,
            self6.incarnation.ecn, self6.incarnation.send_cold,
            self6.incarnation.recv_cold, self6.incarnation.cc,
            self6.incarnation.tw_at_far, self6.recovery_exit, self6.settings, self6.owes,
            self6.changed, self6.now, self6.bound, self6.reset,
            self6.generation, self6.reports, self6.reopen, self6.sacked,
            self6.send_buffer, self6.recv_buffer, self6.early, b15)
        else
          ok (self5.incarnation.state, self5.incarnation.ack_owed,
            self5.incarnation.idle, self5.incarnation.resend,
            self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
            self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
            self5.incarnation.last_rx_ack_window,
            self5.incarnation.last_ack_sent, self5.incarnation.last_send,
            self5.incarnation.ends, self5.incarnation.tx_base_sum,
            self5.incarnation.tx_max_len, self5.incarnation.agreed,
            self5.incarnation.timers.retransmit,
            self5.incarnation.timers.persist,
            self5.incarnation.timers.time_wait, self5.incarnation.timers.ack,
            self5.incarnation.timers.idle, self5.incarnation.timers.wake,
            self5.incarnation.send, self5.incarnation.recv,
            self5.incarnation.congestion,
            self5.incarnation.rtt, self5.incarnation.rtt_config,
            self5.incarnation.opened, self5.incarnation.isn,
            self5.incarnation.probes_unanswered,
            self5.incarnation.probe_answered, self5.incarnation.last_heard,
            self5.incarnation.keep_alive_from,
            self5.incarnation.outstanding_since,
            self5.incarnation.keep_alive_at, self5.incarnation.user_timeout_at,
            self5.incarnation.soft_error, self5.incarnation.retrans,
            self5.incarnation.karn, self5.incarnation.challenge,
            self5.incarnation.ecn, self5.incarnation.send_cold,
            self5.incarnation.recv_cold, self5.incarnation.cc,
            self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings, self5.owes,
            self5.changed, self5.now, self5.bound, self5.reset,
            self5.generation, self5.reports, self5.reopen, self5.sacked,
            self5.send_buffer, self5.recv_buffer, self5.early, tc_in)
      let (i49, rl2, es2, b15) ←
        if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit =
          seq.FAR) || (prev_max = self5.incarnation.send.una))
        then
          do
          let (fh, first_deferred) ←
            match rl1.first_handoff with
            | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
            | conn.FirstHandoff.Deferred =>
              ok (conn.FirstHandoff.Deferred, true)
          let (i50, i51, fh1, b16, es3) ←
            if first_deferred
            then
              do
              let fh2 ←
                if end1 > prev_max
                then ok conn.FirstHandoff.None
                else ok fh
              ok (rl1.una_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
            else
              do
              let (i52, i53, b17) ←
                if («at» = seq.FAR) || es1.timer_hold
                then ok (now, 0#u8, false)
                else ok (rl1.una_since, rl1.retransmissions, rl1.r1_advised)
              ok (i52, i53, fh, b17, es1)
          let (es4, at1) ←
            if first_deferred
            then
              do
              let i52 ←
                if es3.timer_hold
                then ok «at»
                else ok (core.num.U64.saturating_add now rto)
              ok (es3, i52)
            else
              do
              let at2 ← lift (core.num.U64.saturating_add now rto)
              ok (es3, at2)
          let (i52, b17) ←
            if ((«at» = seq.FAR) && (¬ es4.timer_hold)) || (at1 > «at»)
            then ok (at1, true)
            else ok («at», tc_in2)
          ok (i52,
            {
              rl1
                with
                una_since := i50,
                retransmissions := i51,
                first_handoff := fh1,
                r1_advised := b16
            }, es4, b17)
        else
          do
          let (i50, b16) ←
            if ((end1 != plan.seq) && (plan.seq =
              self5.incarnation.send.una)) && (plan.seq <
              prev_max)
            then
              do
              let at1 ← lift (core.num.U64.saturating_add now rto)
              if at1 > «at»
              then ok (at1, true)
              else ok («at», tc_in2)
            else ok («at», tc_in2)
          ok (i50, rl1, es1, b16)
      ok (s4, b9, i27, r10, ka1, i28, i29, b10, i30, i31, i32, e1, i33, i34,
        a2, i49, i35, i36, i37, i38, i39, s5, r11, c2, t1, tc1, o2, i40, i41,
        a3, i42, i43, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, b11, rexB,
        s6, b12, b13, i47, b14, r12, i48, r13, rs1, r14, r15, r16, r17, b15)
    else
      ok (self5.incarnation.state, self5.incarnation.ack_owed,
        self5.incarnation.idle, self5.incarnation.resend,
        self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
        self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
        self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
        self5.incarnation.last_send, self5.incarnation.ends,
        self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
        self5.incarnation.agreed, self5.incarnation.timers.retransmit,
        self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
        self5.incarnation.timers.ack, self5.incarnation.timers.idle,
        self5.incarnation.timers.wake, self5.incarnation.send,
        self5.incarnation.recv,
        self5.incarnation.congestion,
        self5.incarnation.rtt, self5.incarnation.rtt_config,
        self5.incarnation.opened, self5.incarnation.isn,
        self5.incarnation.probes_unanswered, self5.incarnation.probe_answered,
        self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
        self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
        self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
        self5.incarnation.retrans, self5.incarnation.karn,
        self5.incarnation.challenge, self5.incarnation.ecn,
        self5.incarnation.send_cold, self5.incarnation.recv_cold,
        self5.incarnation.cc, self5.incarnation.tw_at_far, self5.recovery_exit, self5.settings,
        self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
        self5.generation, self5.reports, self5.reopen, self5.sacked,
        self5.send_buffer, self5.recv_buffer, self5.early, tc_in)

private theorem sent_tup_facts_with_timer {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (hrto : 1000 ≤ self5.incarnation.rtt.rto.val)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    (let cp := tupToConn tup
    cp.incarnation.state = self5.incarnation.state ∧ cp.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    cp.incarnation.resend = self5.incarnation.resend ∧ cp.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    cp.incarnation.send = self5.incarnation.send ∧ cp.incarnation.rtt = self5.incarnation.rtt ∧ cp.incarnation.isn = self5.incarnation.isn ∧
    cp.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
    (cp.incarnation.probe_answered = self5.incarnation.probe_answered ∨
      (self5.incarnation.probe_answered = conn.Answered.Yes ∧ cp.incarnation.probe_answered = conn.Answered.No)) ∧
    cp.reset = self5.reset ∧ cp.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
    cp.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ cp.incarnation.last_heard = self5.incarnation.last_heard ∧
    cp.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ cp.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
    cp.reopen = self5.reopen ∧ cp.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    (cp.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
      cp.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ cp.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    cp.incarnation.timers.idle = self5.incarnation.timers.idle ∧
    (cp.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached cp.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now) ∧
    (let cp := tupToConn tup
     (cp.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∨
       cp.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
     (end1 ≠ plan.seq → self5.incarnation.timers.retransmit = seq.FAR →
       self5.ecn.timer_hold = false →
       cp.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
     (self5.ecn.timer_hold = true →
       self5.timers.retransmit.val ≤ cp.timers.retransmit.val) ∧
     (self5.incarnation.timers.retransmit ≠ seq.FAR →
       self5.incarnation.timers.retransmit.val ≤ cp.incarnation.timers.retransmit.val) ∧
     (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
       self5.incarnation.send.una.val ≤ prev_max.val →
       (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
         plan.seq.val < prev_max.val) →
       cp.incarnation.timers.retransmit ≠ seq.FAR →
       min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
         cp.incarnation.timers.retransmit.val)) ∧
    (tupToConn tup).send_cold.iw_sent = if plan.text > 0#u64 then
       if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
         if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
         then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
         else self5.incarnation.send_cold.iw_sent
       else self5.incarnation.send_cold.iw_sent
     else self5.incarnation.send_cold.iw_sent := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨rto, hrto_eq, htup⟩ := bind_ok_inv htup
    have hrto_pos : 0 < rto.val := by
      have hv := rto_ms_val' iR iM eR eM self5 rto hrto_eq
      have hfar : 1000 ≤ seq.FAR.val := by rw [far_val]; decide
      omega
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have htup2_f :
        let c2 := tupToConn tup2
        c2.incarnation.state = self5.incarnation.state ∧ c2.incarnation.ack_owed = self5.incarnation.ack_owed ∧ c2.incarnation.resend = self5.incarnation.resend ∧
        c2.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧ c2.incarnation.send = self5.incarnation.send ∧ c2.incarnation.rtt = self5.incarnation.rtt ∧
        c2.incarnation.isn = self5.incarnation.isn ∧ c2.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
        (c2.incarnation.probe_answered = self5.incarnation.probe_answered ∨
          (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c2.incarnation.probe_answered = conn.Answered.No)) ∧
        c2.reset = self5.reset ∧
        c2.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧ c2.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧
        c2.incarnation.last_heard = self5.incarnation.last_heard ∧ c2.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧
        c2.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧ c2.reopen = self5.reopen ∧
        c2.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧ c2.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
        (c2.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
          c2.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c2.incarnation.timers.ack = self5.incarnation.timers.ack ∧
        c2.incarnation.timers.idle = self5.incarnation.timers.idle ∧
        (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (c2.incarnation.send_cold.iw_sent = if plan.text > 0#u64 then
       if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
         if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
         then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
         else self5.incarnation.send_cold.iw_sent
       else self5.incarnation.send_cold.iw_sent
     else self5.incarnation.send_cold.iw_sent) ∧
        c2.retrans.first_handoff = self5.retrans.first_handoff ∧
        c2.ecn.timer_hold = self5.ecn.timer_hold := by
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have hs6_f : self6_t = { self5 with
              incarnation.cold_mask := self6_t.incarnation.cold_mask, incarnation.probe_answered := self6_t.incarnation.probe_answered,
              incarnation.retrans := self6_t.incarnation.retrans, incarnation.ecn := self6_t.incarnation.ecn, incarnation.send_cold := self6_t.incarnation.send_cold } ∧
            self6_t.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
            (self6_t.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (self6_t.incarnation.probe_answered = self5.incarnation.probe_answered ∨
              (self5.incarnation.probe_answered = conn.Answered.Yes ∧ self6_t.incarnation.probe_answered = conn.Answered.No)) ∧
            self6_t.retrans.first_handoff = self5.retrans.first_handoff ∧
            self6_t.ecn.timer_hold = self5.ecn.timer_hold := by
          split at hs6_t
          · exact sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6_t plan prev_max end1 now hs6_t
          · obtain rfl := ok_inj hs6_t; exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
        have hs6_count : self6_t.incarnation.send_cold.iw_sent =
            if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
              if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
              then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
              else self5.incarnation.send_cold.iw_sent
            else self5.incarnation.send_cold.iw_sent := by
          split at hs6_t
          · rw [ite_eq_left (by assumption)]
            exact (sent_cold_count iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest }
              self6_t plan prev_max end1 now hs6_t).trans (by
                split
                · exact scIW_count_congr _ _ plan prev_max end1 rfl
                · rfl)
          · rw [ite_eq_right (by assumption)]
            obtain rfl := ok_inj hs6_t
            rfl
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        refine ⟨by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], hs6_f.2.2.2.1,
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], hs6_f.2.1, by rw [hs6_f.1],
          ⟨by rw [hs6_f.1], by rw [hs6_f.1]⟩,
          by rw [hs6_f.1], by rw [hs6_f.1],
          hs6_f.2.2.1, by
            rw [ite_eq_left (by assumption)]
            exact hs6_count,
          hs6_f.2.2.2.2.1,
          hs6_f.2.2.2.2.2⟩
      · obtain rfl := ok_inj htup2
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, by rw [ite_eq_right (by assumption)]; rfl, rfl, rfl⟩
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      i39_t, _, _, _, _, _, s4_t, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, rl1_t, _, _, es1_t, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨i56, rl2, es2, b12⟩, hi56, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    obtain rfl := ok_inj htup
    dsimp only [tupToConn] at htup2_f ⊢
    have inner_timer : i39_t = self5.incarnation.timers.retransmit :=
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have allocated : (core.num.U64.saturating_add now rto).val =
        min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max := by
      rw [sat_add_val, rto_ms_val' iR iM eR eM self5 rto hrto_eq]
    have innerHold : es1_t.timer_hold = self5.ecn.timer_hold :=
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have timerPick :
        (i56 = self5.timers.retransmit ∨ i56 = core.num.U64.saturating_add now rto) ∧
        (end1 ≠ plan.seq → self5.timers.retransmit = seq.FAR →
          self5.ecn.timer_hold = false →
          i56 = core.num.U64.saturating_add now rto) ∧
        (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ i56.val) ∧
        (self5.incarnation.timers.retransmit ≠ seq.FAR →
          self5.incarnation.timers.retransmit.val ≤ i56.val) ∧
        (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
          self5.incarnation.send.una.val ≤ prev_max.val →
          (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            plan.seq.val < prev_max.val) →
          i56 ≠ seq.FAR → (core.num.U64.saturating_add now rto).val ≤ i56.val) := by
      have innerMarker : rl1_t.first_handoff = self5.retrans.first_handoff :=
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      split at hi56
      · rename_i armedCond
        obtain ⟨⟨fh, deferred⟩, handoff, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨⟨origin, count, marker, r1, hold⟩, clock, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨⟨ecn, deadline⟩, select, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨⟨value, _⟩, write, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hi56)
        have holdRead : hold = es1_t := by
          cases deferred <;> simp only [Bool.false_eq_true, ↓reduceIte] at clock <;>
            split at clock <;> simp only [bind_ok] at clock <;>
            exact (congrArg (fun fields => fields.2.2.2.2) (ok_inj clock)).symm
        have ecnRead : ecn.timer_hold = self5.ecn.timer_hold := by
          have selectedEcn : ecn = hold := by
            cases deferred with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
              exact (Prod.mk.inj (ok_inj select)).1.symm
            | true =>
              simp only [↓reduceIte] at select
              split at select <;> simp only [bind_ok] at select <;>
                exact (Prod.mk.inj (ok_inj select)).1.symm
          rw [selectedEcn, holdRead, innerHold]
        have selected : (deadline = i39_t ∨ deadline = core.num.U64.saturating_add now rto) ∧
            (self5.ecn.timer_hold = false →
              deadline = core.num.U64.saturating_add now rto) := by
          cases observed : rl1_t.first_handoff <;> simp [observed] at handoff
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
            have eq := (Prod.mk.inj (ok_inj select)).2
            exact ⟨Or.inr eq.symm, fun _ => eq.symm⟩
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [↓reduceIte] at select
            split at select
            · rename_i held
              simp only [bind_ok] at select
              have eq := (Prod.mk.inj (ok_inj select)).2
              exact ⟨Or.inl eq.symm, fun notHeld =>
                Bool.noConfusion (notHeld.symm.trans (innerHold.symm.trans (holdRead ▸ held)))⟩
            · simp only [bind_ok] at select
              have eq := (Prod.mk.inj (ok_inj select)).2
              exact ⟨Or.inr eq.symm, fun _ => eq.symm⟩
        -- The deadline is now plus the RTO except for a deferred first segment under the hold.
        have selectedHeld : deadline = core.num.U64.saturating_add now rto ∨
            (deadline = i39_t ∧ self5.ecn.timer_hold = true ∧
              self5.retrans.first_handoff = .Deferred) := by
          cases observed : rl1_t.first_handoff <;> simp [observed] at handoff
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
            exact Or.inl (Prod.mk.inj (ok_inj select)).2.symm
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [↓reduceIte] at select
            split at select
            · rename_i held
              simp only [bind_ok] at select
              exact Or.inr ⟨(Prod.mk.inj (ok_inj select)).2.symm,
                innerHold.symm.trans (holdRead ▸ held), innerMarker.symm.trans observed⟩
            · simp only [bind_ok] at select
              exact Or.inl (Prod.mk.inj (ok_inj select)).2.symm
        -- A deferred first segment under the hold rearms only a stopped timer here.
        have heldFar : end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
            (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
              plan.seq.val < prev_max.val) →
            self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            i39_t = seq.FAR := by
          intro _ atUna guard held deferredMark
          have lt := guard held deferredMark
          have armed := armedCond
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at armed
          rcases armed.2 with far | same
          · rw [inner_timer]; exact far
          · exfalso; rw [same, ← atUna] at lt; exact Nat.lt_irrefl _ lt
        split at write
        · rename_i update
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj write)
          refine ⟨selected.1.imp (·.trans inner_timer) id, fun _ _ => selected.2, ?_, ?_, ?_⟩
          · intro held
            have heldEcn : ecn.timer_hold = true := ecnRead.trans held
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', heldEcn, Bool.true_eq_false, and_false, false_or] at update
            rw [← inner_timer]
            exact Nat.le_of_lt (update.resolve_left (fun h => h.2 trivial))
          · intro armedOld
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at update
            rcases update with ⟨far, _⟩ | later
            · exact absurd (inner_timer.symm.trans far) armedOld
            · rw [← inner_timer]; exact Nat.le_of_lt later
          · intro occ atUna _ guard notFar
            rcases selectedHeld with now_rto | ⟨kept, held, deferredMark⟩
            · rw [now_rto]
            · exfalso
              have far := heldFar occ atUna guard held deferredMark
              exact notFar (kept.trans far)
        · rename_i noUpdate
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj write)
          refine ⟨Or.inl inner_timer, fun _ far notHeld => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
          · simp [inner_timer, far, ecnRead, notHeld] at noUpdate
          · rw [inner_timer]
          · rw [inner_timer]
          · intro occ atUna _ guard notFar
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', not_or, not_and, not_lt] at noUpdate
            rcases selectedHeld with now_rto | ⟨_, held, deferredMark⟩
            · rw [← now_rto]; exact noUpdate.2
            · exact absurd (heldFar occ atUna guard held deferredMark) notFar
      · rename_i noArm
        obtain ⟨⟨i50, b16⟩, hfast, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        have h1 : i50 = i56 := (Prod.mk.inj (ok_inj hi56)).1
        rw [← h1]
        -- the head-retransmission rearm: the later of the old deadline and now + RTO
        have hpick : (i50 = i39_t ∨ i50 = core.num.U64.saturating_add now rto) ∧
            i39_t.val ≤ i50.val := by
          split at hfast
          · simp only [lift, bind_ok] at hfast
            split at hfast
            · rename_i later
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact ⟨Or.inr rfl, Nat.le_of_lt later⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact ⟨Or.inl rfl, Nat.le_refl _⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
            exact ⟨Or.inl rfl, Nat.le_refl _⟩
        refine ⟨hpick.1.imp (·.trans inner_timer) id, fun occupied far _ => ?_, fun _ => ?_,
          fun _ => ?_, ?_⟩
        · simp [bne_iff_ne.mpr occupied, far] at noArm
        · rw [← inner_timer]; exact hpick.2
        · rw [← inner_timer]; exact hpick.2
        · intro occ atUna below _ _
          -- No rearm: the timer runs and SND.MAX was past SND.UNA, so this is the head resend.
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
            not_and, not_or] at noArm
          have notSame := (noArm occ).2
          have head : plan.seq.val < prev_max.val := by
            rw [atUna]
            have : self5.incarnation.send.una.val ≠ prev_max.val := fun e =>
              notSame (UScalar.eq_of_val_eq e.symm)
            omega
          split at hfast
          · simp only [lift, bind_ok] at hfast
            split at hfast
            · rename_i later
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact Nat.le_refl _
            · rename_i notLater
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact Nat.le_of_not_lt notLater
          · rename_i notHead
            exfalso; apply notHead
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
            exact ⟨⟨occ, atUna⟩, head⟩
    have timer_info :
        (i56 = self5.timers.retransmit ∨ i56.val =
          min (now.val + min self5.rtt.rto.val seq.FAR.val) U64.max) ∧
        (end1 ≠ plan.seq → self5.timers.retransmit = seq.FAR →
          self5.ecn.timer_hold = false →
          i56.val = min (now.val + min self5.rtt.rto.val seq.FAR.val) U64.max) ∧
        (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ i56.val) ∧
        (self5.incarnation.timers.retransmit ≠ seq.FAR →
          self5.incarnation.timers.retransmit.val ≤ i56.val) ∧
        (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
          self5.incarnation.send.una.val ≤ prev_max.val →
          (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            plan.seq.val < prev_max.val) →
          i56 ≠ seq.FAR →
          min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤ i56.val) :=
      ⟨timerPick.1.imp id (fun next => (congrArg UScalar.val next).trans allocated),
        (fun occupied far allowed => (congrArg UScalar.val (timerPick.2.1 occupied far allowed)).trans allocated),
        timerPick.2.2.1, timerPick.2.2.2.1,
        fun occ atUna below guard notFar => by
          rw [← allocated]; exact timerPick.2.2.2.2 occ atUna below guard notFar⟩
    have hi56_le : timerReached i56 now ≤ timerReached self5.incarnation.timers.retransmit now := by
      rcases timerPick.1 with kept | updated
      · rw [kept]
      · rw [updated, timerReached_sat_add_pos now rto hrto_pos]
        exact Nat.zero_le _
    exact ⟨⟨htup2_f.1, htup2_f.2.1, htup2_f.2.2.1, htup2_f.2.2.2.1,
      by cases s4_t; exact htup2_f.2.2.2.2.1,
      htup2_f.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hi56_le⟩, timer_info, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain rfl := ok_inj htup
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl⟩, rfl, rfl, rfl, le_refl _⟩, ⟨Or.inl rfl, ?_, fun _ => le_rfl, fun _ => le_rfl, ?_⟩, ?_⟩
    · rename_i no_step
      intro occupies was_far _
      simp [bne_iff_ne.mpr occupies, was_far] at no_step
    · rename_i no_step
      intro occ atUna below _ _
      exfalso; apply no_step
      by_cases same : prev_max = self5.incarnation.send.una
      · simp [bne_iff_ne.mpr occ, same]
      · have head : self5.incarnation.send.una < prev_max := by
          have : self5.incarnation.send.una.val ≠ prev_max.val := fun e =>
            same (UScalar.eq_of_val_eq e.symm)
          show self5.incarnation.send.una.val < prev_max.val
          omega
        have occ' : ¬ (end1.val = self5.incarnation.send.una.val) := fun e =>
          occ (by rw [atUna]; exact UScalar.eq_of_val_eq e)
        simp [atUna, head, occ']
    · rename_i no_step
      have no_text : ¬ plan.text > 0#u64 := by
        intro text
        apply no_step
        simp only [text, decide_true, Bool.true_or]
      rw [ite_eq_right no_text]
      rfl

/-- An armed SYN send preserves the existing retry clock and count
even when the native first-handoff marker is consumed by this send. -/
private theorem sent_tup_keeps_armed_stall {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (armed : row.incarnation.timers.retransmit ≠ seq.FAR)
    (unheld : row.incarnation.ecn.timer_hold = false)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).retrans.una_since = row.retrans.una_since ∧
      (tupToConn tuple).retrans.retransmissions = row.retrans.retransmissions := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  simp only [noText, noMore, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
  split at run
  · rename_i armRun
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    simp only [bind_ok, uncurry_apply_pair, armRun, ↓reduceIte, armed, unheld, decide_false,
      Bool.false_or, Bool.false_eq_true, lift] at run
    obtain ⟨⟨deadline, retrans, ecn, changed⟩, selected, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    change retrans.una_since = row.retrans.una_since ∧ retrans.retransmissions = row.retrans.retransmissions
    cases marker : row.retrans.first_handoff
    all_goals
      simp only [marker, bind_ok, uncurry_apply_pair, armed, unheld, decide_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, lift] at selected
      repeat' (split at selected <;> (try simp only [bind_ok, uncurry_apply_pair, lift] at selected))
      all_goals
        have eq := (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).1
        rw [← eq]
        exact ⟨rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl⟩

/-- An unarmed control send initializes the native retry clock and count. -/
private theorem sent_tup_starts_wire_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (occupied : endSeq ≠ plan.seq) (unarmed : row.incarnation.timers.retransmit = seq.FAR)
    (fresh : row.retrans.first_handoff = .None)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.retrans.una_since = now ∧
      (tupToConn tuple).incarnation.retrans.retransmissions = 0#u8 := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  have usesSpace : (endSeq != plan.seq) = true := bne_iff_ne.mpr occupied
  simp only [noText, noMore, usesSpace, unarmed, fresh, decide_false, decide_true,
    Bool.false_or, Bool.true_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    lift, bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, _, result⟩ := bind_ok_inv run
  split at result <;>
    (simp only [bind_ok, uncurry_apply_pair] at result; obtain rfl := ok_inj result; exact ⟨rfl, rfl⟩)

/-! ### The sender cursor through the steps of `output.Conn.sent` -/

private theorem cold_tx_ne_iff (m : U8) :
    ((m &&& conn.COLD_TX) != 0#u8) = true ↔ (m.val &&& conn.COLD_TX.val) ≠ 0 := by
  rw [bne_iff_ne]
  constructor
  · intro hne hv
    exact hne (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact hv))
  · intro hne he
    exact hne (by rw [← UScalar.val_and, he]; rfl)

/-- `Conn::resent` keeps the recovery phase and the timer resend end. -/
private theorem resent_cursor_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (start text prevMax : U64)
    (h : output.Conn.resent iR iM eR eM c start text prevMax = ok c') :
    c'.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
    c'.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
    c'.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  unfold output.Conn.resent at h
  split at h
  · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    split at h
    · obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h <;> (obtain rfl := ok_inj h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- `Conn::arm_idle` keeps the congestion state. -/
private theorem arm_idle_congestion {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : alive.Conn.arm_idle iR iM eR eM row = ok row') :
    row'.congestion = row.incarnation.congestion := by
  unfold alive.Conn.arm_idle at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

/-- The timer resend end `Conn::sent_cold` leaves (`layers/tcp/src/output.rs`, `sent_cold`). -/
private theorem sent_cold_end {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (tx : row.incarnation.cold_mask &&& conn.COLD_TX ≠ 0#u8)
    (h : output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now = ok row') :
    row'.send_cold.timer_resent_end.val =
      TcpLayerTopTimersEmitSent.timerResentEndAfter row.incarnation.send_cold row.incarnation.send.una plan.seq prevMax endSeq
        row.incarnation.send.window (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
  exact TcpLayerTopTimersEmitSent.sent_cold_timer_end iR iM eR eM row row' plan prevMax endSeq now tx h

private abbrev textColdTail (mask : U8) : Prop :=
  ((mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true ∧
    ¬ (mask &&& conn.COLD_IW ≠ 0#u8 ∧ mask &&& conn.COLD_TX = 0#u8)

theorem textColdTail_of_tx (mask : U8)
    (tx : (mask.val &&& conn.COLD_TX.val) ≠ 0) : textColdTail mask := by
  have txBit := bne_iff_ne.mp ((cold_tx_ne_iff mask).mpr tx)
  refine ⟨bne_iff_ne.mpr fun zero => txBit ?_, fun quiet => txBit quiet.2⟩
  have project : (mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) &&&
      conn.COLD_TX = mask &&& conn.COLD_TX := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_and, UScalar.val_or, Nat.and_assoc]
    have bits : ((conn.COLD_TX.val ||| conn.COLD_IW.val) ||| conn.COLD_LIMITED.val) &&&
        conn.COLD_TX.val = conn.COLD_TX.val := by
      unfold conn.COLD_TX conn.COLD_IW conn.COLD_LIMITED
      decide
    rw [bits]
  rw [← project, zero]
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, show (0#u8 : U8).val = 0 from rfl, Nat.zero_and]

/-- The resend cursor and the timer resend end after the `plan.text > 0` block of
`output.Conn.sent`, including Limited Transmit and the initial-window early return. -/
private theorem sent_tup_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    let cp := tupToConn tup
    cp.incarnation.congestion.recovery = self5.incarnation.congestion.recovery ∧ cp.incarnation.send = self5.incarnation.send ∧
    cp.incarnation.resend = self5.incarnation.resend ∧ (plan.text = 0#u64 → cp.incarnation.cold_mask = self5.incarnation.cold_mask) ∧
    cp.incarnation.send_cold.timer_resent_end.val =
      (if 0 < plan.text.val ∧ textColdTail self5.incarnation.cold_mask then
        TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una plan.seq prev_max
          end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
          (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
      else self5.incarnation.send_cold.timer_resent_end.val) := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨_, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have htup2_c :
        let c2 := tupToConn tup2
        c2.incarnation.congestion.recovery = self5.incarnation.congestion.recovery ∧ c2.incarnation.send = self5.incarnation.send ∧
        c2.incarnation.resend = self5.incarnation.resend ∧ (plan.text = 0#u64 → c2.incarnation.cold_mask = self5.incarnation.cold_mask) ∧
        c2.incarnation.send_cold.timer_resent_end.val =
          (if 0 < plan.text.val ∧ textColdTail self5.incarnation.cold_mask then
            TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una plan.seq
              prev_max end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
              (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
          else self5.incarnation.send_cold.timer_resent_end.val) := by
      split at htup2
      · rename_i hpos
        have hpos' : 0 < plan.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
        obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        let before := { self5 with incarnation.send_cold.largest_flight_segment := largest }
        have hs6 : self6_t.incarnation.congestion = self5.incarnation.congestion ∧ self6_t.incarnation.send = self5.incarnation.send ∧
            self6_t.incarnation.resend = self5.incarnation.resend ∧
            self6_t.incarnation.send_cold.timer_resent_end.val =
              (if textColdTail self5.incarnation.cold_mask then
                TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una plan.seq
                  prev_max end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
                  (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
              else self5.incarnation.send_cold.timer_resent_end.val) := by
          split at hs6_t
          · rename_i entered
            have frame := (sent_cold_fields iR iM eR eM before self6_t plan prev_max end1 now hs6_t).1
            refine ⟨by rw [frame], by rw [frame], by rw [frame], ?_⟩
            have tail := TcpLayerTopTimersEmitSent.sent_cold_timer_end_readback iR iM eR eM
              before self6_t plan prev_max end1 now hs6_t
            have frontier : before.incarnation.send_cold.timer_resent_end.val =
                self5.incarnation.send_cold.timer_resent_end.val := rfl
            rw [TcpLayerTopTimersEmitSent.timerResentEndAfter_congr frontier] at tail
            change _ = (if self5.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
                self5.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 then
              self5.incarnation.send_cold.timer_resent_end.val
            else TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold
              self5.incarnation.send.una plan.seq prev_max end1 self5.incarnation.send.window
              (plan.flags &&& arrive.SYN)
              (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)) at tail
            by_cases early : self5.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
                self5.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
            · rw [ite_eq_right (fun live => live.2 early)]
              rw [ite_eq_left early] at tail
              exact tail
            · rw [ite_eq_left ⟨entered, early⟩]
              rw [ite_eq_right early] at tail
              exact tail
          · rename_i skipped
            obtain rfl := ok_inj hs6_t
            rw [ite_eq_right (fun live => skipped live.1)]
            exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        refine ⟨by rw [hs6.1], hs6.2.1, hs6.2.2.1,
          fun h0 => absurd hpos' (by simp [h0]), ?_⟩
        rw [hs6.2.2.2]
        by_cases htx : textColdTail self5.incarnation.cold_mask
        · rw [ite_eq_left htx, ite_eq_left ⟨hpos', htx⟩]
        · rw [ite_eq_right htx, ite_eq_right (fun hc => htx hc.2)]
      · rename_i hnpos
        have hnpos' : ¬ 0 < plan.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
        obtain rfl := ok_inj htup2
        exact ⟨rfl, rfl, rfl, fun _ => rfl, (ite_eq_right (fun hc => hnpos' hc.1)).symm⟩
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, s4_t, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨_, _, _, _⟩, _, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    obtain rfl := ok_inj htup
    dsimp only [tupToConn] at htup2_c ⊢
    exact ⟨htup2_c.1, by cases s4_t; exact htup2_c.2.1, htup2_c.2.2.1, htup2_c.2.2.2.1,
      htup2_c.2.2.2.2⟩
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp => hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj htup
    exact ⟨rfl, rfl, rfl, fun _ => rfl, (ite_eq_right (fun hc => hnpos hc.1)).symm⟩

open Classical in
private theorem utDeadline_noncl {B E : Type} (row : conn.Conn B E)
    (hums : row.settings.user_timeout_ms ≠ seq.FAR)
    (hncl : row.incarnation.state ≠ .Closed) (hnli : row.incarnation.state ≠ .Listen) (hntw : row.incarnation.state ≠ .TimeWait) :
    utDeadline row =
      if row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
         row.incarnation.send.iss.val < row.incarnation.send.una.val
      then seq.FAR.val
      else if row.incarnation.send.una.val < row.incarnation.send.max.val then
        min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
      else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
        max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
          (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  unfold utDeadline
  rw [ite_eq_right hums]
  cases h : row.incarnation.state
  · exact absurd h hncl
  · exact absurd h hnli
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd h hntw

open Classical in
private theorem sent_idle_deadline_step {B E : Type}
    (c c_pre6 : conn.Conn B E) (now : U64)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hidle : IdleDeadlineOk c)
    (hiss : c_pre6.incarnation.send.iss = c.incarnation.send.iss)
    (huna : c_pre6.incarnation.send.una = c.incarnation.send.una)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hmax_ge : c.incarnation.send.max.val ≤ c_pre6.incarnation.send.max.val)
    (hwin : c_pre6.incarnation.send.window = c.incarnation.send.window)
    (hrtt : c_pre6.incarnation.rtt = c.incarnation.rtt)
    (hpa : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered)
    (hkms : c_pre6.settings.keep_alive_ms = c.settings.keep_alive_ms)
    (hums : c_pre6.settings.user_timeout_ms = c.settings.user_timeout_ms)
    (hlh : c_pre6.incarnation.last_heard = c.incarnation.last_heard)
    (hst : c_pre6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ c_pre6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ c_pre6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ c_pre6.incarnation.state = .LastAck))
    (hos : (c.incarnation.send.una.val < c.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
      (c.incarnation.send.max.val ≤ c.incarnation.send.una.val → c.incarnation.send.una.val < c_pre6.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = now))
    (hka_case :
      (c_pre6.incarnation.keep_alive_from = now ∧ 0 < c_pre6.incarnation.probes_unanswered.val) ∨
      (c_pre6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ c_pre6.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        c_pre6.incarnation.probes_unanswered = c.incarnation.probes_unanswered))
    (hreach : min (kaDeadline c_pre6) (utDeadline c_pre6) < seq.FAR.val ∧
      min (kaDeadline c_pre6) (utDeadline c_pre6) ≤ now.val) :
    c.incarnation.timers.idle.val ≤ min (kaDeadline c_pre6) (utDeadline c_pre6) := by
  have hnow_lt : now.val < seq.FAR.val ∨ now.val = seq.FAR.val := by
    have : now.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
    omega
  have hrto_min : 1000 ≤ min c.incarnation.rtt.rto.val seq.FAR.val := by
    have : 1000 ≤ seq.FAR.val := by rw [far_val]; decide
    omega
  have hka_elig_imp : (match c.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false →
      (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false := by
    intro h
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hcl_iff : c_pre6.incarnation.state = .Closed ↔ c.incarnation.state = .Closed := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hli_iff : c_pre6.incarnation.state = .Listen ↔ c.incarnation.state = .Listen := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have htw_iff : c_pre6.incarnation.state = .TimeWait ↔ c.incarnation.state = .TimeWait := by
    rcases hst with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  -- Show both `kaDeadline c_pre6` and `utDeadline c_pre6` satisfy `> now ∨ = FAR ∨ ≥ old`.
  have hka_ok : now.val < kaDeadline c_pre6 ∨ kaDeadline c_pre6 = seq.FAR.val ∨
      kaDeadline c ≤ kaDeadline c_pre6 := by
    rcases hka_case with ⟨hkaf, hpr⟩ | ⟨hkao, hkaf, hpr⟩
    · by_cases h1 : c.settings.keep_alive_ms = seq.FAR ∨
          (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
          c_pre6.incarnation.send.max ≠ c_pre6.incarnation.send.una ∨ c_pre6.incarnation.keep_alive_owed = conn.KeepAlive.Owed
      · have heq : kaDeadline c_pre6 = seq.FAR.val := by
          unfold kaDeadline; rw [hkms]; dsimp only; split_ifs <;> first | rfl | contradiction
        exact Or.inr (Or.inl heq)
      · have heq : kaDeadline c_pre6 =
            max (min (now.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                (min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val) := by
          unfold kaDeadline; rw [hkms, hkaf, hrtt]; dsimp only; split_ifs <;> first | rfl | contradiction
        rw [heq]
        have hntw_c : c.incarnation.state ≠ .TimeWait := by
          intro htw; apply h1; right; left
          have htw6 := htw_iff.mpr htw; rw [htw6]
        rcases hka_ms hntw_c with hfar | hpos
        · exact absurd (Or.inl hfar) h1
        · rcases hnow_lt with hlt | heq'
          · left; omega
          · right; left; omega
    · right; right
      by_cases h1 : c.settings.keep_alive_ms = seq.FAR ∨
          (match c_pre6.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
          c_pre6.incarnation.send.max ≠ c_pre6.incarnation.send.una ∨ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed
      · have heq : kaDeadline c_pre6 = seq.FAR.val := by
          unfold kaDeadline; rw [hkms, hkao]; dsimp only; split_ifs <;> first | rfl | contradiction
        rw [heq]
        unfold kaDeadline; dsimp only
        split_ifs <;> omega
      · have h2 : ¬ (c.settings.keep_alive_ms = seq.FAR ∨
            (match c.incarnation.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
            c.incarnation.send.max ≠ c.incarnation.send.una ∨ c.incarnation.keep_alive_owed = conn.KeepAlive.Owed) := by
          rintro (a | a | a | a)
          · exact h1 (Or.inl a)
          · exact h1 (Or.inr (Or.inl (hka_elig_imp a)))
          · apply h1; right; right; left
            intro heq; apply a; apply UScalar.eq_of_val_eq
            have h' := congrArg UScalar.val heq; rw [huna] at h'
            omega
          · exact h1 (Or.inr (Or.inr (Or.inr a)))
        have heq1 : kaDeadline c_pre6 =
            (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val) := by
          unfold kaDeadline; rw [hkms, hkao, hkaf, hpr, hrtt]; dsimp only; split_ifs <;> first | rfl | contradiction
        have heq2 : kaDeadline c =
            (if 0 < c.incarnation.probes_unanswered.val then
              max (min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val)
                  (min (c.incarnation.keep_alive_from.val + min c.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
            else min (c.incarnation.keep_alive_from.val + c.settings.keep_alive_ms.val) seq.FAR.val) := by
          unfold kaDeadline; dsimp only; split_ifs <;> first | rfl | contradiction
        rw [heq1, heq2]
  have hut_ok : now.val < utDeadline c_pre6 ∨ utDeadline c_pre6 = seq.FAR.val ∨
      utDeadline c ≤ utDeadline c_pre6 := by
    by_cases hums_eq : c.settings.user_timeout_ms = seq.FAR
    · right; left; unfold utDeadline; rw [hums, ite_eq_left hums_eq]
    · by_cases hcl : c_pre6.incarnation.state = .Closed
      · right; left; unfold utDeadline; rw [hums, hcl, ite_eq_right hums_eq]
      · by_cases hli : c_pre6.incarnation.state = .Listen
        · right; left; unfold utDeadline; rw [hums, hli, ite_eq_right hums_eq]
        · by_cases htw : c_pre6.incarnation.state = .TimeWait
          · right; left; unfold utDeadline; rw [hums, htw, ite_eq_right hums_eq]
          · have hncl_c : c.incarnation.state ≠ .Closed := fun h => hcl (hcl_iff.mpr h)
            have hnli_c : c.incarnation.state ≠ .Listen := fun h => hli (hli_iff.mpr h)
            have hntw_c : c.incarnation.state ≠ .TimeWait := fun h => htw (htw_iff.mpr h)
            have hup := utDeadline_noncl c_pre6 (by rw [hums]; exact hums_eq) hcl hli htw
            have huc := utDeadline_noncl c hums_eq hncl_c hnli_c hntw_c
            rw [hwin, hpa, hiss, huna, hums, hkms, hlh, hrtt] at hup
            by_cases hzp : c.incarnation.send.window = 0#u64 ∧ c.incarnation.probe_answered = conn.Answered.Yes ∧
                c.incarnation.send.iss.val < c.incarnation.send.una.val
            · rw [ite_eq_left hzp] at hup; exact Or.inr (Or.inl hup)
            · rw [ite_eq_right hzp] at hup huc
              by_cases hgt : c.incarnation.send.una.val < c_pre6.incarnation.send.max.val
              · rw [ite_eq_left hgt] at hup
                by_cases hcm : c.incarnation.send.una.val < c.incarnation.send.max.val
                · rw [ite_eq_left hcm] at huc
                  right; right; rw [hup, huc, hos.1 hcm]
                · rw [hos.2 (by omega) hgt] at hup
                  rw [hup]
                  rcases hut_ms hntw_c with hfar | hpos
                  · exact absurd hfar hums_eq
                  · rcases hnow_lt with hlt | heq
                    · left; omega
                    · right; left; omega
              · rw [ite_eq_right hgt] at hup
                have hcm_f : ¬ (c.incarnation.send.una.val < c.incarnation.send.max.val) := by omega
                rw [ite_eq_right hcm_f] at huc
                by_cases hka2 : c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c_pre6.incarnation.probes_unanswered.val
                · rw [ite_eq_left hka2] at hup
                  rcases hka_case with ⟨hkaf, _⟩ | ⟨_, hkaf, hpr⟩
                  · rw [hkaf] at hup
                    rw [hup]
                    rcases hnow_lt with hlt | heq
                    · left; omega
                    · right; left; omega
                  · rw [hkaf] at hup
                    have hka2_c : c.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.incarnation.probes_unanswered.val := by
                      rw [← hpr]; exact hka2
                    rw [ite_eq_left hka2_c] at huc
                    right; right; rw [hup, huc]
                · rw [ite_eq_right hka2] at hup; exact Or.inr (Or.inl hup)
  rw [hidle.1]
  have h1 := hidle.2.1
  have h2 := hidle.2.2.1
  rcases hka_ok with hk | hk | hk <;> rcases hut_ok with hu | hu | hu
  all_goals omega

private theorem synUnsentBit_le_sent {B E : Type} (c self6 : conn.Conn B E)
    (hisn : self6.incarnation.isn = c.incarnation.isn) (hiss : self6.incarnation.send.iss = c.incarnation.send.iss)
    (hiss_max : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (hmax_ge : c.incarnation.send.max.val ≤ self6.incarnation.send.max.val)
    (hst : self6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self6.incarnation.state = .LastAck)) :
    synUnsentBit self6 ≤ synUnsentBit c := by
  unfold synUnsentBit
  rw [hisn, hiss]
  cases c.incarnation.isn with
  | Seated => exact le_refl _
  | Due =>
    cases hst6 : self6.incarnation.state <;> try exact Nat.zero_le _
    all_goals (
      have hc_st : c.incarnation.state = self6.incarnation.state := by
        rcases hst with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h.symm
        all_goals (rw [h2] at hst6; cases hst6)
      rw [hc_st, hst6]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2; apply UScalar.eq_of_val_eq
        have heq := congrArg UScalar.val h1; omega
      · exact Nat.zero_le _
      · exact le_refl _)

private theorem rowSendProgress_lt_of_same_next {B E : Type} (c self6 : conn.Conn B E)
    (hsyn : synUnsentBit self6 ≤ synUnsentBit c)
    (hnx : self6.incarnation.send.next.val = c.incarnation.send.next.val)
    (hres : resendRank self6 ≤ resendRank c)
    (hka : (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ≤
           (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0))
    (hao : (if self6.incarnation.ack_owed = true then 1 else 0) ≤ (if c.incarnation.ack_owed = true then 1 else 0))
    (hlt : resendRank self6 < resendRank c ∨
           (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) <
             (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ∨
           (if self6.incarnation.ack_owed = true then 1 else 0) < (if c.incarnation.ack_owed = true then 1 else 0)) :
    rowSendProgress self6 < rowSendProgress c := by
  unfold rowSendProgress; rw [hnx]
  have h1 : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
      synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn
  cases hka1 : c.incarnation.keep_alive_owed <;> cases hka2 : self6.incarnation.keep_alive_owed <;>
    cases hao1 : c.incarnation.ack_owed <;> cases hao2 : self6.incarnation.ack_owed <;>
    simp only [hka1, hka2, hao1, hao2] at hka hao hlt ⊢ <;> omega

private def SendResendFrame {B E : Type} (before after : conn.Conn B E) (plan : output.Plan) : Prop :=
  (after.incarnation.resend = before.incarnation.resend ∧ after.incarnation.send_cold.rxt = before.incarnation.send_cold.rxt ∧
    before.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK) ∨
  ((before.incarnation.resend = .No → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .First → after.incarnation.resend = .No) ∧
    (before.incarnation.resend = .Lost → after.incarnation.resend = .No ∨
      (after.incarnation.resend = .Lost ∧ plan.text ≠ 0#u64 ∧
        (before.incarnation.send_cold.rxt.val < plan.seq.val + plan.text.val →
          after.incarnation.send_cold.rxt.val = plan.seq.val + plan.text.val))))

private theorem sent_final_progress {B E : Type}
    (now : U64) (c self6 c1 : conn.Conn B E) (built : output.Built)
    (next1 max1 end1 : U64) (syn_fin : U8)
    (hsyn_fin : syn_fin = (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)))
    (hnext_lt : c.incarnation.send.next.val < seq.LIMIT.val)
    (hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (htail_eq : probeAnsBit c1 = probeAnsBit self6 ∧ tickingCount now c1 = tickingCount now self6 ∧
      resetBit c1 = resetBit self6 ∧ rowSendProgress c1 = rowSendProgress self6)
    (hpa_eq : self6.incarnation.probe_answered = c.incarnation.probe_answered)
    (hcm_eq : (self6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (htw_eq : self6.incarnation.timers.time_wait = c.incarnation.timers.time_wait)
    (hreo_eq : self6.reopen = c.reopen)
    (htw_far_eq : self6.incarnation.tw_at_far = c.incarnation.tw_at_far)
    (hst_rel : self6.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self6.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self6.incarnation.state = .LastAck))
    (f_ret : timerReached self6.incarnation.timers.retransmit now ≤ timerReached c.incarnation.timers.retransmit now)
    (f_id : timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now)
    (hack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self6.incarnation.ack_owed = false ∧ self6.incarnation.timers.ack = seq.FAR)
    (hack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self6.incarnation.ack_owed = c.incarnation.ack_owed ∧ self6.incarnation.timers.ack = c.incarnation.timers.ack)
    (hrst_f : self6.reset = c.reset)
    (hisn_f : self6.incarnation.isn = c.incarnation.isn)
    (hiss_f : self6.incarnation.send.iss = c.incarnation.send.iss)
    (hmax_f : self6.incarnation.send.max = max1)
    (hnext_f : self6.incarnation.send.next = next1)
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hnext1_v : next1.val =
      if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val)
    (hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if (syn_fin &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if (syn_fin &&& arrive.FIN) != 0#u8 then 1 else 0))
    (resendFrame : SendResendFrame c self6 built.plan)
    (hka_disj : self6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self6.incarnation.keep_alive_owed = conn.KeepAlive.No))
    (hka_clear : c.incarnation.idle = .On →
      built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8 →
      self6.incarnation.keep_alive_owed = conn.KeepAlive.No) :
    rowBurstLt now c c1 := by
  have hpa_final : probeAnsBit c1 = probeAnsBit c := by
    rw [htail_eq.1]; simp [probeAnsBit, hpa_eq, hreo_eq]
  have htc_le : tickingCount now c1 ≤ tickingCount now c := by
    rw [htail_eq.2.1]
    unfold tickingCount
    rw [hcm_eq]
    split
    · exact le_refl _
    · have htw_far_le : (match self6.incarnation.state with
          | .TimeWait => if self6.incarnation.timers.time_wait = seq.FAR ∧ self6.incarnation.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) ≤
          (match c.incarnation.state with
          | .TimeWait => if c.incarnation.timers.time_wait = seq.FAR ∧ c.incarnation.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) := by
        rw [htw_eq, htw_far_eq]
        rcases hst_rel with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h]
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
      have hack_le : timerReached self6.incarnation.timers.ack now ≤ timerReached c.incarnation.timers.ack now := by
        by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
        · rw [(hack_f hfl).2]
        · rw [(hack_t hfl).2, timerReached_far]; exact Nat.zero_le _
      have hlive_le : (match self6.incarnation.state with | conn.State.Closed => 0 | _ => 1) ≤
          (match c.incarnation.state with | conn.State.Closed => 0 | _ => 1) := by
        rcases hst_rel with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h]
        · rw [h1, h2]
        · rw [h1, h2]
        · rw [h1, h2]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by rw [htw_eq]) htw_far_le) f_id) f_ret) hack_le) hlive_le
  by_cases htc_lt : tickingCount now c1 < tickingCount now c
  · exact Or.inr ⟨hpa_final, Or.inl htc_lt⟩
  have htc_eq : tickingCount now c1 = tickingCount now c := Nat.le_antisymm htc_le (Nat.not_lt.mp htc_lt)
  have hrst_eq : resetBit c1 = resetBit c := by rw [htail_eq.2.2.1]; unfold resetBit; rw [hrst_f]
  refine Or.inr ⟨hpa_final, Or.inr ⟨htc_eq, Or.inr ⟨hrst_eq, ?_⟩⟩⟩
  rw [htail_eq.2.2.2]
  have hsyn_le : synUnsentBit self6 ≤ synUnsentBit c :=
    synUnsentBit_le_sent c self6 hisn_f hiss_f (le_trans hiss_next hnext_max)
      (by rw [hmax_f, hmax1_v]; exact Nat.le_max_right _ _) hst_rel
  have hao6_le : (if self6.incarnation.ack_owed = true then 1 else 0) ≤ (if c.incarnation.ack_owed = true then 1 else 0) := by
    by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
    · rw [(hack_f hfl).1]
    · rw [(hack_t hfl).1]; simp
  have hkao6_le : (match self6.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) ≤
      (match c.incarnation.keep_alive_owed with | .Owed => 2 | .No => 0) := by
    rcases hka_disj with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; decide
  by_cases hnx_gt : c.incarnation.send.next.val < next1.val
  · exact TcpLayerTopTimersBurstRows.rowSendProgress_lt_of_next_lt c self6 hsyn_le
      (by rw [hnext_f, Nat.min_eq_left (le_of_lt hnext_lt)]; exact lt_min hnx_gt hnext_lt)
  have hnx_eq : self6.incarnation.send.next.val = c.incarnation.send.next.val := by
    rw [hnext_f]
    refine Nat.le_antisymm (Nat.not_lt.mp hnx_gt) ?_
    rw [hnext1_v]
    split
    · exact le_rfl
    · exact Nat.le_max_right _ _
  rcases resendFrame with ⟨kept, cursor, owed, ack⟩ | ⟨hres_no, hres_first, hres_lost⟩
  · have keptRank : resendRank self6 = resendRank c := by
      unfold resendRank
      rw [kept, cursor]
    have cleared : self6.incarnation.ack_owed = false := (hack_t (by rw [ack]; unfold arrive.ACK; decide)).1
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_eq keptRank)
      hkao6_le hao6_le (Or.inr (Or.inr (by rw [cleared, owed]; decide)))
  rcases hpf.progress with ⟨hend_gt, occupies⟩ | hfirst | ⟨hlost, hrxt_lt, hend_le⟩ | ⟨hka_ow, hsq_lt, htx0, hfin0, _, _, hntw⟩ | ⟨hao_t, hack_ne, htx0⟩
  · exfalso
    rw [← hsyn_fin] at hend_gt occupies
    have hlt1 : c.incarnation.send.next.val < end1.val := by rw [hend1_v]; exact hend_gt
    have used : end1 ≠ built.plan.seq := by
      intro same
      have diff : built.plan.seq.val < end1.val := by rw [hend1_v]; exact occupies
      rw [same] at diff
      exact Nat.lt_irrefl _ diff
    have hle1 : end1.val ≤ next1.val := by
      rw [hnext1_v, ite_eq_right used]
      exact Nat.le_max_left _ _
    exact hnx_gt (lt_of_lt_of_le hlt1 hle1)
  · have hrr : resendRank self6 < resendRank c := by unfold resendRank; rw [hres_first hfirst, hfirst]; simp
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_lt hrr) hkao6_le hao6_le (Or.inl hrr)
  · have hrr : resendRank self6 < resendRank c := by
      rcases hres_lost hlost with hno | ⟨hlo, _, hrxt_eq⟩
      · unfold resendRank; rw [hno, hlost]; simp
      · unfold resendRank; rw [hlo, hlost, hrxt_eq hrxt_lt]; dsimp only; omega
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq (le_of_lt hrr) hkao6_le hao6_le (Or.inl hrr)
  · have hon : c.incarnation.idle = .On := hidle.2.2.2 hntw hka_ow
    have hkao_no : self6.incarnation.keep_alive_owed = .No := hka_clear hon ⟨hsq_lt, htx0, hfin0⟩
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.incarnation.resend with
      | No => unfold resendRank; rw [hres_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres_first hc_r, hc_r]; simp
      | Lost =>
        rcases hres_lost hc_r with hno | ⟨_, hne0, _⟩
        · unfold resendRank; rw [hno, hc_r]; simp
        · exact absurd htx0 hne0
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq hrr_le hkao6_le hao6_le
      (Or.inr (Or.inl (by rw [hkao_no, hka_ow]; decide)))
  · have hao_f : self6.incarnation.ack_owed = false := (hack_t hack_ne).1
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.incarnation.resend with
      | No => unfold resendRank; rw [hres_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres_first hc_r, hc_r]; simp
      | Lost =>
        rcases hres_lost hc_r with hno | ⟨_, hne0, _⟩
        · unfold resendRank; rw [hno, hc_r]; simp
        · exact absurd htx0 hne0
    exact rowSendProgress_lt_of_same_next c self6 hsyn_le hnx_eq hrr_le hkao6_le hao6_le
      (Or.inr (Or.inr (by rw [hao_f, hao_t]; decide)))

/-- The tail of `output.Conn.sent` (timer settle, Nagle, `owes`) changes only `owes` and the timers. -/
private theorem sent_tail_shape {B E : Type}
    (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    c1 = { self7 with owes := c1.owes } ∧ self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
    self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧ self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
    self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧ self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
  have hs7_f : self7 = { self6 with incarnation.timers := self7.incarnation.timers } ∧
      self7.incarnation.timers.time_wait = self6.incarnation.timers.time_wait ∧
      self7.incarnation.timers.idle = self6.incarnation.timers.idle ∧
      self7.incarnation.timers.retransmit = self6.incarnation.timers.retransmit ∧
      self7.incarnation.timers.ack = self6.incarnation.timers.ack := by
    split at hs7
    · obtain ⟨t1, ht1, hs7⟩ := bind_ok_inv hs7; obtain rfl := ok_inj hs7
      unfold conn.Timers.settle at ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := bind_ok_inv ht1
      obtain rfl := ok_inj ht1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain rfl := ok_inj hs7; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs8_eq : self8 = self7 := by
    split at hs8
    · obtain ⟨⟨n1, _⟩, hn1, hs8⟩ := bind_ok_inv hs8; simp only [uncurry_apply_pair] at hs8
      have hn1_eq : n1 = self7.settings.nagle := by
        cases hn : self7.settings.nagle <;> rw [hn] at hn1 <;> exact (Prod.mk.inj (ok_inj hn1)).1.symm
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs8); rw [hn1_eq]
    · exact (Prod.mk.inj (ok_inj hs8)).1.symm
  obtain ⟨⟨f1, _⟩, hf1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hf1_eq : f1 = self8.incarnation.send.fin := by
    cases hf : self8.incarnation.send.fin <;> rw [hf] at hf1 <;> exact (Prod.mk.inj (ok_inj hf1)).1.symm
  obtain ⟨⟨r6, _⟩, hr6, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr6_eq : r6 = self8.incarnation.resend := by
    cases hr : self8.incarnation.resend <;> rw [hr] at hr6 <;> exact (Prod.mk.inj (ok_inj hr6)).1.symm
  obtain ⟨⟨ka1, _⟩, hka1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hka1_eq : ka1 = self8.incarnation.keep_alive_owed := by
    cases hk : self8.incarnation.keep_alive_owed <;> rw [hk] at hka1 <;> exact (Prod.mk.inj (ok_inj hka1)).1.symm
  obtain ⟨⟨r7, _⟩, hr7, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr7_eq : r7 = self8.reset := by
    cases hr : self8.reset <;> rw [hr] at hr7 <;> exact (Prod.mk.inj (ok_inj hr7)).1.symm
  have hc1_eq : c1 = { self7 with owes := c1.owes } := by
    split at h <;> (obtain rfl := ok_inj h; rw [hr6_eq, hka1_eq, hf1_eq, hr7_eq, hs8_eq])
  exact ⟨hc1_eq, hs7_f⟩

private theorem sent_tail_burst_eq {B E : Type}
    (now : U64) (self6 self7 self8 c1 : conn.Conn B E) (tc2 b_mt : Bool) (unsent_v : U64)
    (hs7 : (if tc2 then do
        let t1 ← conn.Timers.settle self6.incarnation.timers
        ok { self6 with incarnation.timers := t1 }
      else ok self6) = ok self7)
    (hs8 : (if unsent_v > 0#u64 then do
        let (n1, b8) ← match self7.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self7.incarnation.timers.persist self7.now
        ok ({ self7 with settings.nagle := n1 }, (((unsent_v >= self7.incarnation.agreed.send_mss) || b8) || (self7.incarnation.send.next = self7.incarnation.send.una)) || b9)
      else ok (self7, false)) = ok (self8, b_mt))
    (h : (do
      let (f1, b8) ← match self8.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self8.incarnation.send.fin, false)
      let (r6, b9) ← match self8.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self8.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r7, b11) ← match self8.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self8.reset, false)
      if ((((((¬ self8.incarnation.ack_owed) && (¬ b_mt)) && b8) && b9) && (¬ b10)) && b11) && (self8.incarnation.send.next != self8.incarnation.send.iss)
      then ok { self8 with owes := false, incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }
      else ok { self8 with incarnation.resend := r6, incarnation.keep_alive_owed := ka1, incarnation.send := { self8.incarnation.send with fin := f1 }, reset := r7 }) = ok c1) :
    probeAnsBit c1 = probeAnsBit self6 ∧
    tickingCount now c1 = tickingCount now self6 ∧
    resetBit c1 = resetBit self6 ∧
    rowSendProgress c1 = rowSendProgress self6 := by
  obtain ⟨hc1_eq, hs7_e, h_tw, h_id, h_re, h_ack⟩ :=
    sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  exact burst_fields_congr now c1 self6
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e, h_tw]) (by rw [hc1_eq, hs7_e, h_id])
    (by rw [hc1_eq, hs7_e, h_re]) (by rw [hc1_eq, hs7_e, h_ack])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e]) (by rw [hc1_eq, hs7_e])
    (by rw [hc1_eq, hs7_e])

private theorem sent_pre6_bridge {B E : Type}
    (now pers1 : U64) (c_tup self6_cold self5 : conn.Conn B E)
    (htup_all :
      c_tup.incarnation.state = self5.incarnation.state ∧ c_tup.incarnation.ack_owed = self5.incarnation.ack_owed ∧
      c_tup.incarnation.resend = self5.incarnation.resend ∧ c_tup.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
      c_tup.incarnation.send = self5.incarnation.send ∧ c_tup.incarnation.rtt = self5.incarnation.rtt ∧ c_tup.incarnation.isn = self5.incarnation.isn ∧
      c_tup.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
      (c_tup.incarnation.probe_answered = self5.incarnation.probe_answered ∨
        (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_tup.incarnation.probe_answered = conn.Answered.No)) ∧
      c_tup.reset = self5.reset ∧ c_tup.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
      c_tup.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_tup.incarnation.last_heard = self5.incarnation.last_heard ∧
      c_tup.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_tup.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
      c_tup.reopen = self5.reopen ∧ c_tup.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
      (c_tup.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
        c_tup.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c_tup.incarnation.timers.ack = self5.incarnation.timers.ack ∧
      c_tup.incarnation.timers.idle = self5.incarnation.timers.idle ∧
      (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached c_tup.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now)
    (hs6_cold_f :
      self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No))) :
    let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
    c_pre6.incarnation.state = self5.incarnation.state ∧ c_pre6.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    c_pre6.incarnation.resend = self5.incarnation.resend ∧ c_pre6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    c_pre6.incarnation.send = self5.incarnation.send ∧ c_pre6.incarnation.rtt = self5.incarnation.rtt ∧ c_pre6.incarnation.isn = self5.incarnation.isn ∧
    c_pre6.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
    (c_pre6.incarnation.probe_answered = self5.incarnation.probe_answered ∨
      (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c_pre6.incarnation.probe_answered = conn.Answered.No)) ∧
    c_pre6.reset = self5.reset ∧ c_pre6.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
    c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ c_pre6.incarnation.last_heard = self5.incarnation.last_heard ∧
    c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ c_pre6.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
    c_pre6.reopen = self5.reopen ∧ c_pre6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    c_pre6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧ c_pre6.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    c_pre6.incarnation.timers.idle = self5.incarnation.timers.idle ∧
    (c_pre6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached c_pre6.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now := by
  obtain ⟨ts_st, ts_ao, ts_res, ts_kao, ts_snd, ts_rtt, ts_isn, ts_pr, ts_pa, ts_rst,
    ts_kms, ts_ums, ts_lh, ts_kaf, ts_os, ts_reo, ts_rxt, ⟨ts_tw, _⟩, ts_ack, ts_id, ts_cm, ts_ret⟩ := htup_all
  obtain ⟨hc6_eq, hc6_rxt, hc6_cm, hc6_pa⟩ := hs6_cold_f
  dsimp only
  refine ⟨by rw [hc6_eq]; exact ts_st, by rw [hc6_eq]; exact ts_ao, by rw [hc6_eq]; exact ts_res,
    by rw [hc6_eq]; exact ts_kao, by rw [hc6_eq]; exact ts_snd, by rw [hc6_eq]; exact ts_rtt,
    by rw [hc6_eq]; exact ts_isn, by rw [hc6_eq]; exact ts_pr, ?_, by rw [hc6_eq]; exact ts_rst,
    by rw [hc6_eq]; exact ts_kms, by rw [hc6_eq]; exact ts_ums, by rw [hc6_eq]; exact ts_lh,
    by rw [hc6_eq]; exact ts_kaf, by rw [hc6_eq]; exact ts_os, by rw [hc6_eq]; exact ts_reo,
    hc6_rxt.trans ts_rxt, by rw [hc6_eq]; exact ts_tw, by rw [hc6_eq]; exact ts_ack,
    by rw [hc6_eq]; exact ts_id, hc6_cm.trans ts_cm, by rw [hc6_eq]; exact ts_ret⟩
  rcases hc6_pa with h1 | ⟨h1, h2⟩
  · rw [h1]; exact ts_pa
  · rcases ts_pa with h3 | ⟨_, h4⟩
    · exact Or.inr ⟨h3.symm.trans h1, h2⟩
    · rw [h4] at h1; cases h1

private theorem sent_step6_idle {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now next1 max1 end1 : U64) (idle : Bool)
    (c self2 self3 self5 c_pre6 self6 : conn.Conn B E) (built : output.Built)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On)
    (hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (hend1_ne : end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8))
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hpa_eq : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered)
    (cp_st : c_pre6.incarnation.state = self5.incarnation.state) (cp_ao : c_pre6.incarnation.ack_owed = self5.incarnation.ack_owed)
    (cp_res : c_pre6.incarnation.resend = self5.incarnation.resend) (cp_kao : c_pre6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed)
    (cp_snd : c_pre6.incarnation.send = self5.incarnation.send) (cp_rtt : c_pre6.incarnation.rtt = self5.incarnation.rtt)
    (cp_isn : c_pre6.incarnation.isn = self5.incarnation.isn) (cp_pr : c_pre6.incarnation.probes_unanswered = self5.incarnation.probes_unanswered)
    (cp_rst : c_pre6.reset = self5.reset) (cp_kms : c_pre6.settings.keep_alive_ms = self5.settings.keep_alive_ms)
    (cp_ums : c_pre6.settings.user_timeout_ms = self5.settings.user_timeout_ms) (cp_lh : c_pre6.incarnation.last_heard = self5.incarnation.last_heard)
    (cp_kaf : c_pre6.incarnation.keep_alive_from = self5.incarnation.keep_alive_from) (cp_os : c_pre6.incarnation.outstanding_since = self5.incarnation.outstanding_since)
    (cp_reo : c_pre6.reopen = self5.reopen) (cp_rxt : c_pre6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt)
    (cp_tw : c_pre6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait) (cp_ack : c_pre6.incarnation.timers.ack = self5.incarnation.timers.ack)
    (cp_id : c_pre6.incarnation.timers.idle = self5.incarnation.timers.idle)
    (cp_cm : (c_pre6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (cp_ret : timerReached c_pre6.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now)
    (s5_st : self5.incarnation.state = self3.incarnation.state) (s5_kao : self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed)
    (s5_kaf : self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from) (s5_os : self5.incarnation.outstanding_since = self2.incarnation.outstanding_since)
    (s5_pr : self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered)
    (s5_iss : self5.incarnation.send.iss = c.incarnation.send.iss) (s5_una : self5.incarnation.send.una = c.incarnation.send.una)
    (_s5_nxt : self5.incarnation.send.next = next1) (s5_max : self5.incarnation.send.max = max1) (s5_win : self5.incarnation.send.window = c.incarnation.send.window)
    (s5_rtt : self5.incarnation.rtt = c.incarnation.rtt) (s5_kms : self5.settings.keep_alive_ms = c.settings.keep_alive_ms)
    (s5_ums : self5.settings.user_timeout_ms = c.settings.user_timeout_ms) (s5_lh : self5.incarnation.last_heard = c.incarnation.last_heard)
    (s5_ret : self5.incarnation.timers.retransmit = c.incarnation.timers.retransmit) (s5_id : self5.incarnation.timers.idle = c.incarnation.timers.idle)
    (s5_cm : (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6) :
    self6.incarnation.state = self5.incarnation.state ∧ self6.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    self6.incarnation.resend = self5.incarnation.resend ∧ self6.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    self6.incarnation.send = self5.incarnation.send ∧ self6.incarnation.isn = self5.incarnation.isn ∧
    self6.incarnation.probe_answered = c.incarnation.probe_answered ∧ self6.reset = self5.reset ∧
    self6.reopen = self5.reopen ∧ self6.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    self6.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧ self6.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    (self6.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached self6.incarnation.timers.retransmit now ≤ timerReached c.incarnation.timers.retransmit now ∧
    timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now := by
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op
    exact ⟨cp_st, cp_ao, cp_res, cp_kao, cp_snd, cp_isn, hpa_eq, cp_rst, cp_reo, cp_rxt,
      cp_tw, cp_ack, cp_cm.trans s5_cm, by rw [← s5_ret]; exact cp_ret, by rw [cp_id, s5_id]⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte] at hs6_op
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, _, a17, _, _⟩ :=
      arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op
    have hid_le : timerReached self6.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now := by
      by_cases hreach : self6.incarnation.timers.idle.val < seq.FAR.val ∧ self6.incarnation.timers.idle.val ≤ now.val
      · have hle_c : c.incarnation.timers.idle.val ≤ self6.incarnation.timers.idle.val := by
          rw [a17]
          obtain ⟨⟨hka_t, hka_f⟩, hos_t, hos_f⟩ := hs2_idle hon
          have hos_pair : (c.incarnation.send.una.val < c.incarnation.send.max.val → c_pre6.incarnation.outstanding_since = c.incarnation.outstanding_since) ∧
              (c.incarnation.send.max.val ≤ c.incarnation.send.una.val → c.incarnation.send.una.val < c_pre6.incarnation.send.max.val →
                c_pre6.incarnation.outstanding_since = now) := by
            refine ⟨fun hcm => ?_, fun hle hgt => ?_⟩
            · rw [cp_os, s5_os]
              exact hos_f (by rintro ⟨_, heq⟩; have := congrArg UScalar.val heq; omega)
            · rw [cp_os, s5_os]
              have hmeq : c.incarnation.send.max = c.incarnation.send.una := UScalar.eq_of_val_eq (by omega)
              have hocc : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
                by_contra hno; push Not at hno
                have : end1 = built.plan.seq := by
                  by_contra hne; exact absurd (hend1_ne.1 hne) (by push Not; exact ⟨by omega, hno.2⟩)
                have : end1.val = built.plan.seq.val := congrArg UScalar.val this
                have hseq_le := hpf.seq_le_max
                rw [cp_snd, s5_max] at hgt; omega
              exact hos_t ⟨hocc, hmeq⟩
          have hka_pair : (c_pre6.incarnation.keep_alive_from = now ∧ 0 < c_pre6.incarnation.probes_unanswered.val) ∨
              (c_pre6.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ c_pre6.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
                c_pre6.incarnation.probes_unanswered = c.incarnation.probes_unanswered) := by
            by_cases his_ka : built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧
                (built.plan.flags &&& arrive.FIN) = 0#u8
            · obtain ⟨_, hkaf_now, hpr_pos⟩ := hka_t his_ka
              exact Or.inl ⟨by rw [cp_kaf, s5_kaf, hkaf_now], by rw [cp_pr, s5_pr]; exact hpr_pos⟩
            · obtain ⟨hkao_eq, hkaf_eq, hpr_eq⟩ := hka_f his_ka
              exact Or.inr ⟨by rw [cp_kao, s5_kao, hkao_eq], by rw [cp_kaf, s5_kaf, hkaf_eq], by rw [cp_pr, s5_pr, hpr_eq]⟩
          exact sent_idle_deadline_step c c_pre6 now hka_ms hut_ms hrto hidle
            (by rw [cp_snd, s5_iss]) (by rw [cp_snd, s5_una]) huna_max
            (by rw [cp_snd, s5_max, hmax1_v]; exact Nat.le_max_right _ _)
            (by rw [cp_snd, s5_win]) (cp_rtt.trans s5_rtt) hpa_eq (cp_kms.trans s5_kms)
            (cp_ums.trans s5_ums) (cp_lh.trans s5_lh) (by rw [cp_st, s5_st]; exact hs3_st)
            hos_pair hka_pair (by rwa [a17] at hreach)
        exact timerReached_mono_ge c.incarnation.timers.idle self6.incarnation.timers.idle now hle_c
      · rw [timerReached_of_not _ _ hreach]; exact Nat.zero_le _
    exact ⟨a1.trans cp_st, a11.trans cp_ao, a8.trans cp_res, a10.trans cp_kao, a7.trans cp_snd,
      a6.trans cp_isn, a4.trans hpa_eq, a5.trans cp_rst, a3.trans cp_reo, by rw [a9]; exact cp_rxt,
      a12.trans cp_tw, a14.trans cp_ack, by rw [a2]; exact cp_cm.trans s5_cm,
      by rw [a13, ← s5_ret]; exact cp_ret, hid_le⟩

private theorem probeAnsBit_clear_reopen {B E : Type} (before after : conn.Conn B E)
    (wasReopened : before.reopen.from_tw = true)
    (cleared : after.reopen.from_tw = false) :
    probeAnsBit after < probeAnsBit before := by
  unfold probeAnsBit
  rw [cleared, wasReopened]
  cases after.incarnation.probe_answered <;> cases before.incarnation.probe_answered <;> decide

private theorem sent_pa_drop_idle {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (idle : Bool) (c c_pre6 self6 : conn.Conn B E)
    (hpa_no : c_pre6.incarnation.probe_answered = conn.Answered.No)
    (hreo : c_pre6.reopen = c.reopen)
    (hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6) :
    self6.incarnation.probe_answered = conn.Answered.No ∧ self6.reopen = c.reopen := by
  cases idle with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op; obtain rfl := ok_inj hs6_op; exact ⟨hpa_no, hreo⟩
  | true =>
    simp only [↓reduceIte] at hs6_op
    have ha := arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op
    exact ⟨ha.2.2.2.1.trans hpa_no, ha.2.2.1.trans hreo⟩

private theorem sent_selected_fields {B E : Type}
    (c self1 self2 self3 self4 self5 : conn.Conn B E) (next1 max1 : U64)
    (hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since })
    (hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv }) :
    self5.incarnation.state = self3.incarnation.state ∧ self5.incarnation.resend = self1.incarnation.resend ∧ self5.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt ∧
    self5.incarnation.keep_alive_owed = self2.incarnation.keep_alive_owed ∧ self5.incarnation.keep_alive_from = self2.incarnation.keep_alive_from ∧
    self5.incarnation.outstanding_since = self2.incarnation.outstanding_since ∧ self5.incarnation.probes_unanswered = self2.incarnation.probes_unanswered ∧
    self5.incarnation.send.iss = c.incarnation.send.iss ∧ self5.incarnation.send.una = c.incarnation.send.una ∧ self5.incarnation.send.next = next1 ∧
    self5.incarnation.send.max = max1 ∧ self5.incarnation.send.window = c.incarnation.send.window ∧
    self5.incarnation.rtt = c.incarnation.rtt ∧ self5.incarnation.isn = c.incarnation.isn ∧ self5.incarnation.probe_answered = c.incarnation.probe_answered ∧
    self5.reset = c.reset ∧ self5.settings.keep_alive_ms = c.settings.keep_alive_ms ∧
    self5.settings.user_timeout_ms = c.settings.user_timeout_ms ∧ self5.incarnation.last_heard = c.incarnation.last_heard ∧
    self5.reopen = self3.reopen ∧ self5.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
    self5.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∧ self5.incarnation.timers.idle = c.incarnation.timers.idle ∧
    (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  refine ⟨by rw [hs5_eq, hs4_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq],
    by rw [hs5_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq],
    by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩

private theorem resend_waits_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan)
    (run : output.Conn.resend_waits iR iM eR eM row plan = ok true) :
    row.incarnation.ack_owed = true ∧ plan.flags = arrive.ACK := by
  unfold output.Conn.resend_waits at run
  by_cases flags : plan.flags = arrive.ACK
  · cases owed : row.incarnation.ack_owed
    · by_cases seq : plan.seq = row.incarnation.send.max <;> simp [flags, seq, owed] at run
    · exact ⟨rfl, flags⟩
  · simp [flags] at run

private theorem resent_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (plan : output.Plan)
    (pending : row.incarnation.resend ≠ .No)
    (run : output.Conn.resent iR iM eR eM row plan.seq plan.text row.incarnation.send.max = ok after) :
    after = { row with incarnation.resend := after.incarnation.resend, incarnation.congestion := after.incarnation.congestion, incarnation.send_cold := after.incarnation.send_cold } ∧
    SendResendFrame row after plan := by
  unfold output.Conn.resent at run
  split at run
  · obtain rfl := ok_inj run
    exact ⟨rfl, Or.inr ⟨fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl⟩⟩
  · rename_i notEmpty
    have text : plan.text ≠ 0#u64 := fun zero => notEmpty (by simp [zero])
    obtain ⟨endPos, advance, run⟩ := bind_ok_inv run
    have endValue := add_ok_val64 plan.seq plan.text endPos advance
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    cases resend : row.incarnation.resend with
    | No => exact (pending resend).elim
    | First =>
      simp only [resend, bind_ok, ↓reduceIte] at run
      obtain rfl := ok_inj run
      refine ⟨rfl, Or.inr ?_⟩
      simp [resend]
    | Lost =>
      simp only [resend, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ?_⟩
        simp [resend]
      · obtain rfl := ok_inj run
        refine ⟨rfl, Or.inr ⟨?_, ?_, fun _ => Or.inr ⟨rfl, text, fun _ => endValue⟩⟩⟩
        · intro impossible
          rw [resend] at impossible
          cases impossible
        · intro impossible
          rw [resend] at impossible
          cases impossible

/-- The first send step either holds a resend for an owed ACK or updates the resend cursor. -/
private theorem sent_resent_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 : conn.Conn B E) (built : output.Built) (plan : output.Plan)
    (r0 : conn.Resend) (b0 : Bool) (hr0_eq : r0 = c.incarnation.resend)
    (hb0_iff : b0 = true ↔ c.incarnation.resend = conn.Resend.No)
    (hs1 : (if b0 = true then ok ({ c with incarnation.resend := r0 }, built.plan)
      else do
        let self2 ←
          if built.plan.text > 0#u64 then
            output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
              built.plan.seq built.plan.text c.incarnation.send.max
          else do
            let kept ← output.Conn.resend_waits iR iM eR eM { c with incarnation.resend := r0 } built.plan
            if kept then ok { c with incarnation.resend := r0 }
            else
              output.Conn.resent iR iM eR eM { c with incarnation.resend := r0 }
                built.plan.seq built.plan.text c.incarnation.send.max
        ok (self2, built.plan)) = ok (self1, plan)) :
    plan = built.plan ∧
    self1 = { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold } ∧
    (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
    SendResendFrame c self1 built.plan ∧
    (self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end) := by
  cases b0 with
  | true =>
    have no := hb0_iff.1 rfl
    simp only [↓reduceIte] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    refine ⟨rfl, by rw [hr0_eq], fun _ => hr0_eq.trans no, Or.inr ⟨?_, ?_, ?_⟩, rfl, rfl, rfl, rfl,
      rfl, rfl⟩
    · exact fun _ => hr0_eq.trans no
    · intro first
      rw [no] at first
      cases first
    · intro lost
      rw [no] at lost
      cases lost
  | false =>
    have pending : c.incarnation.resend ≠ .No := fun no => absurd (hb0_iff.2 no) (by decide)
    simp only [Bool.false_eq_true, ↓reduceIte] at hs1
    obtain ⟨self2, selected, hs1⟩ := bind_ok_inv hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    have same : { c with incarnation.resend := r0 } = c := by rw [hr0_eq]
    rw [same] at selected
    have branch :
        (self2 = c ∧ c.incarnation.ack_owed = true ∧ built.plan.flags = arrive.ACK) ∨
        output.Conn.resent iR iM eR eM c built.plan.seq built.plan.text c.incarnation.send.max = ok self2 := by
      split at selected
      · exact Or.inr selected
      · obtain ⟨kept, guard, result⟩ := bind_ok_inv selected
        cases kept
        · exact Or.inr result
        · obtain rfl := ok_inj result
          exact Or.inl ⟨rfl, resend_waits_ack iR iM eR eM c built.plan guard⟩
    rcases branch with ⟨rfl, owed, ack⟩ | resent
    · exact ⟨rfl, rfl, id, Or.inl ⟨rfl, rfl, owed, ack⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨shape, frame⟩ := resent_frame iR iM eR eM c self2 built.plan pending resent
      exact ⟨rfl, shape, fun no => (pending no).elim, frame,
        resent_cursor_fields iR iM eR eM _ _ _ _ _ resent⟩

/-- Step 2 of `output.Conn.sent`: `Conn::idle_sent` when the idle timers run. -/
private theorem sent_idle_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 self2 : conn.Conn B E) (built : output.Built) (now : U64) (idle : Bool)
    (hs1_eq : self1 = { c with
      incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On)
    (hs2 : (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now
      else ok self1) = ok self2) :
    self2 = { self1 with
      incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
      incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since } ∧
    (self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
     (c.incarnation.keep_alive_owed = conn.KeepAlive.Owed ∧ self2.incarnation.keep_alive_owed = conn.KeepAlive.No)) ∧
    (c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) → self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since)) := by
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  cases idle with
  | false =>
    have hoff : c.incarnation.idle ≠ .On := fun hon => by have := hidle_iff.2 hon; cases this
    simp only [Bool.false_eq_true, ↓reduceIte] at hs2
    obtain rfl := ok_inj hs2
    exact ⟨rfl, Or.inl (by rw [hs1_eq]), fun hon => absurd hon hoff⟩
  | true =>
    have hon : c.incarnation.idle = .On := hidle_iff.1 rfl
    simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
    obtain rfl := ok_inj hs2
    have hpr_pos : 0 < (core.num.U8.saturating_add self1.incarnation.probes_unanswered 1#u8).val := by
      rw [core.num.U8.saturating_add_val_eq]
      simp only [U8.max, UScalar.max, UScalar.cMax, U8.numBits, UScalarTy.numBits]
      have h1 : (1#u8 : U8).val = 1 := rfl
      omega
    refine ⟨rfl, ?_, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, fun hc => ?_, fun hnc => ?_⟩⟩
    · dsimp only
      split
      · cases h1 : c.incarnation.keep_alive_owed
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl (by rw [hs1_eq])
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hc, hpr_pos]
    · have hsn : self1.incarnation.send.next = c.incarnation.send.next := by rw [hs1_eq]
      have hka1 : self1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed := by rw [hs1_eq]
      have hkf1 : self1.incarnation.keep_alive_from = c.incarnation.keep_alive_from := by rw [hs1_eq]
      have hpu1 : self1.incarnation.probes_unanswered = c.incarnation.probes_unanswered := by rw [hs1_eq]
      dsimp only; rw [hsn]; simp [hnc, hka1, hkf1, hpu1]
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have ht : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hc.1, hc.2⟩
      dsimp only; rw [hsm, hsu, ht]; rfl
    · have hsm : self1.incarnation.send.max = c.incarnation.send.max := by rw [hs1_eq]
      have hsu : self1.incarnation.send.una = c.incarnation.send.una := by rw [hs1_eq]
      have hos1 : self1.incarnation.outstanding_since = c.incarnation.outstanding_since := by rw [hs1_eq]
      dsimp only; rw [hsm, hsu]
      have hf : (decide (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) &&
          decide (c.incarnation.send.max = c.incarnation.send.una)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : 0 < built.plan.text.val ∨ syn_fin ≠ 0#u8
        · right; intro h2; exact hnc ⟨h1, h2⟩
        · left; exact h1
      rw [hf]; exact hos1

/-- Step 3 of `output.Conn.sent`: the end of the sequence space the segment uses, and
`Conn::after_fin_sent` for a FIN. -/
private theorem sent_end_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self1 self2 self3 : conn.Conn B E) (built : output.Built) (end1 : U64)
    (hs1_eq : self1 = { c with
      incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since })
    (hs3 : (if (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 then do
          let end1 ← built.plan.seq + built.plan.text
          ok (self2, end1)
        else do
          let self4 ←
            if (core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) != 0#u64) = true
            then do
              let i3 ← built.plan.seq + built.plan.text
              output.Conn.after_fin_sent iR iM eR eM
                { self2 with incarnation.send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } }
            else ok self2
          let i3 ← built.plan.seq + built.plan.text
          let i4 ← i3 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
          let end1 ← i4 + core.convert.num.FromU64Bool.from (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
          ok (self4, end1)) = ok (self3, end1)) :
    self3 = { self2 with incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } } ∧
      (self3.incarnation.state = c.incarnation.state ∨
       (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
       (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck)) ∧
      (self3.reopen = c.reopen ∨
        (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false)) ∧
      end1.val = built.plan.seq.val + built.plan.text.val +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      (end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) ∧
      (self3.incarnation.state = .Established → c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin) ∧
      ((((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1) := by
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  by_cases hsf0 : syn_fin = 0#u8
  · simp only [hsf0, ↓reduceIte] at hs3
    obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
    have he1v := add_ok_val64 built.plan.seq built.plan.text e1 he1
    have hsyn0 : (((0#u8 : U8) &&& arrive.SYN) != 0#u8) = false := by unfold arrive.SYN; decide
    have hfin0 : (((0#u8 : U8) &&& arrive.FIN) != 0#u8) = false := by unfold arrive.FIN; decide
    refine ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq]),
      Or.inl (by rw [hs2_eq, hs1_eq]), by rw [hsf0, hsyn0, hfin0]; simp [he1v], ?_, ?_,
      fun hf _ => by rw [hsf0, hfin0] at hf; cases hf⟩
    · constructor
      · intro hne; left; by_contra h0
        apply hne; apply UScalar.eq_of_val_eq; omega
      · rintro (hpos | hne)
        · intro heq; have := congrArg UScalar.val heq; omega
        · exact absurd hsf0 hne
    · intro established
      rw [hs2_eq, hs1_eq] at established ⊢
      exact ⟨established, rfl⟩
  · simp only [hsf0, ↓reduceIte, lift, bind_ok] at hs3
    obtain ⟨self4, hs4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨i3, hi3, hs3⟩ := bind_ok_inv hs3
    obtain ⟨i4, hi4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
    have hi3v := add_ok_val64 built.plan.seq built.plan.text i3 hi3
    have hi4v := add_ok_val64 i3 _ i4 hi4
    have he1v := add_ok_val64 i4 _ e1 he1
    rw [from_u64_bool_val] at hi4v he1v
    have hsf_pos : (if (syn_fin &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (syn_fin &&& arrive.FIN) != 0#u8 then 1 else 0) ≥ 1 := by
      rcases syn_fin_nonzero_has_bit built.plan.flags hsf0 with hs | hf
      · simp [syn_fin, hs]
      · simp [syn_fin, hf]
    have hs4_f : self4 = { self2 with incarnation.state := self4.incarnation.state, reopen := self4.reopen, incarnation.send := { self2.incarnation.send with fin := self4.incarnation.send.fin } } ∧
        (self4.incarnation.state = c.incarnation.state ∨
         (c.incarnation.state = .SynReceived ∧ self4.incarnation.state = .FinWait1) ∨
         (c.incarnation.state = .Established ∧ self4.incarnation.state = .FinWait1) ∨
         (c.incarnation.state = .CloseWait ∧ self4.incarnation.state = .LastAck)) ∧
        (self4.reopen = c.reopen ∨
          (c.reopen.from_tw = true ∧ self4.reopen.from_tw = false)) ∧
        (self4.incarnation.state = .Established → c.incarnation.state = .Established ∧ self4.incarnation.send.fin = c.incarnation.send.fin) ∧
        (((syn_fin &&& arrive.FIN) != 0#u8) = true →
          c.incarnation.state = .SynReceived → self4.incarnation.state = .FinWait1) := by
      split at hs4
      next =>
        obtain ⟨i3', _, hs4⟩ := bind_ok_inv hs4
        obtain ⟨ha1, ha2, hReopen⟩ := after_fin_sent_fields iR iM eR eM _ self4 hs4
        rw [hs2_eq, hs1_eq] at ha2
        rw [show self2.reopen = c.reopen by rw [hs2_eq, hs1_eq]] at hReopen
        refine ⟨by rw [ha1], ha2, hReopen, ?_, fun _ synRecv => ?_⟩
        rotate_left
        · have finSent := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM
            { self2 with incarnation.send.fin := .Sent i3' }
          have shape := ok_inj (hs4.symm.trans finSent)
          rw [shape]
          change (match self2.incarnation.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | state => state) = .FinWait1
          rw [show self2.incarnation.state = c.incarnation.state by rw [hs2_eq, hs1_eq], synRecv]
        intro established
        have finSent := TcpLayerTopTimersEmitSent.after_fin_sent_spec iR iM eR eM
          { self2 with incarnation.send.fin := .Sent i3' }
        have shape := ok_inj (hs4.symm.trans finSent)
        rw [shape] at established
        change (match self2.incarnation.state with
          | .SynReceived | .Established => conn.State.FinWait1
          | .CloseWait => conn.State.LastAck
          | state => state) = .Established at established
        cases state : self2.incarnation.state <;> simp [state] at established
      next noFin =>
        obtain rfl := ok_inj hs4
        refine ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq]),
          Or.inl (by rw [hs2_eq, hs1_eq]), ?_, fun finBit _ => ?_⟩
        · intro established
          rw [hs2_eq, hs1_eq] at established ⊢
          exact ⟨established, rfl⟩
        · exfalso
          apply noFin
          rw [finBit]
          apply bne_iff_ne.mpr
          intro zero
          have one := from_u64_bool_val true
          rw [zero] at one
          simp at one
    refine ⟨hs4_f.1, hs4_f.2.1, hs4_f.2.2.1, by omega, ?_, hs4_f.2.2.2.1, hs4_f.2.2.2.2⟩
    constructor
    · intro _; exact Or.inr hsf0
    · intro _ heq; have := congrArg UScalar.val heq; omega

/-- The sender state `output.Conn.sent` leaves (`layers/tcp/src/output.rs`, `Conn::sent`).
`endSeq` is the end of the sequence space the planned segment `pl` uses. SND.UNA and the
window stay; SND.NXT moves to `endSeq` only when the segment uses sequence space; SND.MAX
covers `endSeq`; the recovery phase stays; no resend is owed again; and the timer resend
end is the one `Conn::sent_cold` computes when the row's `COLD_TX` bit calls it. -/
structure SentCursor {B E : Type} (c : conn.Conn B E) (pl : output.Plan) (c1 : conn.Conn B E)
    (endSeq : U64) : Prop where
  end_val : endSeq.val = pl.seq.val + pl.text.val +
    (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
    (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0)
  end_ne : endSeq ≠ pl.seq ↔ (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
  una : c1.incarnation.send.una = c.incarnation.send.una
  next_val : c1.incarnation.send.next.val =
    if endSeq = pl.seq then c.incarnation.send.next.val else max endSeq.val c.incarnation.send.next.val
  max_val : c1.incarnation.send.max.val = max endSeq.val c.incarnation.send.max.val
  window : c1.incarnation.send.window = c.incarnation.send.window
  recovery : c1.incarnation.congestion.recovery = c.incarnation.congestion.recovery
  resend_no : c.incarnation.resend = .No → c1.incarnation.resend = .No
  resent_end : c1.incarnation.send_cold.timer_resent_end.val =
    if (0 < pl.text.val ∧ textColdTail c.incarnation.cold_mask) ∨
        (¬ 0 < pl.text.val ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) then
      TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una pl.seq c.incarnation.send.max endSeq
        c.incarnation.send.window (pl.flags &&& arrive.SYN)
        (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false)
    else c.incarnation.send_cold.timer_resent_end.val

theorem SentCursor.before_clock {B E : Type} {old after : conn.Conn B E}
    {clock endSeq : U64} {plan : output.Plan}
    (cursor : SentCursor (rowAtClock clock old) plan after endSeq) :
    SentCursor old plan after endSeq :=
  ⟨cursor.end_val, cursor.end_ne, cursor.una, cursor.next_val, cursor.max_val,
    cursor.window, cursor.recovery, cursor.resend_no, cursor.resent_end⟩

/-- The SYN/FIN-only call of `Conn::sent_cold` in `output.Conn.sent` (no text, `COLD_TX` set). -/
private theorem sent_syn_fin_cold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (cp k : conn.Conn B E) (plan : output.Plan) (sf : U8) (prevMax end1 now : U64)
    (h : (if sf != 0#u8 then
            if plan.text = 0#u64 then
              if (cp.cold_mask &&& conn.COLD_TX) != 0#u8 then
                output.Conn.sent_cold iR iM eR eM cp plan prevMax end1 now
              else ok cp
            else ok cp
          else ok cp) = ok k) :
    k.congestion.recovery = cp.congestion.recovery ∧ k.send = cp.send ∧ k.resend = cp.resend ∧
    k.send_cold.timer_resent_end.val =
      (if sf ≠ 0#u8 ∧ plan.text = 0#u64 ∧ (cp.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 then
        TcpLayerTopTimersEmitSent.timerResentEndAfter cp.send_cold cp.send.una plan.seq prevMax end1
          cp.send.window (plan.flags &&& arrive.SYN)
          (match cp.congestion.recovery with | .Timeout => true | _ => false)
      else cp.send_cold.timer_resent_end.val) ∧
    k.send_cold.iw_sent = cp.send_cold.iw_sent := by
  split at h
  · rename_i hsf
    split at h
    · rename_i ht0
      split at h
      · rename_i htx
        have hf := (sent_cold_fields iR iM eR eM cp k plan prevMax end1 now h).1
        refine ⟨by rw [hf], by rw [hf], by rw [hf], ?_, ?_⟩
        · rw [sent_cold_end iR iM eR eM cp k plan prevMax end1 now (bne_iff_ne.mp htx) h,
          ite_eq_left ⟨bne_iff_ne.mp hsf, ht0, (cold_tx_ne_iff _).mp htx⟩]
        · have count := sent_cold_count iR iM eR eM cp k plan prevMax end1 now h
          have same : (TcpLayerTopTimersEmitSent.scIW cp plan prevMax end1).iw_sent =
              cp.send_cold.iw_sent := by
            unfold TcpLayerTopTimersEmitSent.scIW
            have notText : ¬ (0#u64 : U64) > 0#u64 := by decide
            simp only [ht0, notText, decide_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
          rw [same] at count
          simpa only [ite_self] using count
      · rename_i htx
        obtain rfl := ok_inj h
        exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => htx ((cold_tx_ne_iff _).mpr hc.2.2))).symm, rfl⟩
    · rename_i ht0
      obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => ht0 hc.2.1)).symm, rfl⟩
  · rename_i hsf
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl, rfl, (ite_eq_right (fun hc => hsf (bne_iff_ne.mpr hc.1))).symm, rfl⟩

/-- `Conn::arm_idle`, when `output.Conn.sent` calls it, keeps the sender. -/
private theorem sent_arm_idle_keep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (idle : Bool) (pre self6 : conn.Conn B E)
    (h : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6) :
    self6.incarnation.congestion = pre.incarnation.congestion ∧ self6.incarnation.send = pre.incarnation.send ∧ self6.incarnation.resend = pre.incarnation.resend ∧
    self6.incarnation.send_cold = pre.incarnation.send_cold := by
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    have ha := arm_idle_spec iR iM eR eM pre self6 h
    exact ⟨arm_idle_congestion iR iM eR eM pre self6 h, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
      ha.2.2.2.2.2.2.2.2.1⟩

/-- The sequence-space arithmetic of `output.Conn.sent`, once: the cursor from the facts of
each step (`resent`, the `next`/`max` update, the text block, the SYN/FIN `sent_cold`,
`arm_idle`, and the tail). -/
private theorem sent_cursor_assemble {B E : Type}
    (c self1 self5 cp k pre self6 s7 c1 : conn.Conn B E) (pl : output.Plan) (end1 next1 max1 : U64)
    (hend1_v : end1.val = pl.seq.val + pl.text.val +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (hend1_ne : end1 ≠ pl.seq ↔
      (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8))
    (hnext1_v : next1.val =
      if end1 = pl.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val)
    (hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (hs1_no : c.incarnation.resend = .No → self1.incarnation.resend = .No)
    (rec5 : self5.incarnation.congestion.recovery = c.incarnation.congestion.recovery)
    (end5 : self5.incarnation.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val)
    (cm5 : self5.incarnation.cold_mask = c.incarnation.cold_mask)
    (s5_una : self5.incarnation.send.una = c.incarnation.send.una) (s5_nxt : self5.incarnation.send.next = next1)
    (s5_max : self5.incarnation.send.max = max1) (s5_win : self5.incarnation.send.window = c.incarnation.send.window)
    (s5_res : self5.incarnation.resend = self1.incarnation.resend)
    (tp : cp.congestion.recovery = self5.incarnation.congestion.recovery ∧ cp.send = self5.incarnation.send ∧
      cp.resend = self5.incarnation.resend ∧ (pl.text = 0#u64 → cp.cold_mask = self5.incarnation.cold_mask) ∧
      cp.send_cold.timer_resent_end.val =
        (if 0 < pl.text.val ∧ textColdTail self5.incarnation.cold_mask then
          TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una pl.seq
            c.incarnation.send.max end1 self5.incarnation.send.window (pl.flags &&& arrive.SYN)
            (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
        else self5.incarnation.send_cold.timer_resent_end.val))
    (hk : k.congestion.recovery = cp.congestion.recovery ∧ k.send = cp.send ∧
      k.resend = cp.resend ∧
      k.send_cold.timer_resent_end.val =
        (if (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 ∧ pl.text = 0#u64 ∧
            (cp.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 then
          TcpLayerTopTimersEmitSent.timerResentEndAfter cp.send_cold cp.send.una pl.seq
            c.incarnation.send.max end1 cp.send.window (pl.flags &&& arrive.SYN)
            (match cp.congestion.recovery with | .Timeout => true | _ => false)
        else cp.send_cold.timer_resent_end.val))
    (hpre : pre.incarnation.congestion = k.congestion ∧ pre.incarnation.send = k.send ∧ pre.incarnation.resend = k.resend ∧
      pre.incarnation.send_cold = k.send_cold)
    (h6 : self6.incarnation.congestion = pre.incarnation.congestion ∧ self6.incarnation.send = pre.incarnation.send ∧ self6.incarnation.resend = pre.incarnation.resend ∧
      self6.incarnation.send_cold = pre.incarnation.send_cold)
    (hc1 : c1 = { s7 with owes := c1.owes })
    (hs7 : s7 = { self6 with incarnation.timers := s7.timers }) :
    SentCursor c pl c1 end1 := by
  obtain ⟨tp_rec, tp_snd, tp_res, tp_cm0, tp_end⟩ := tp
  obtain ⟨k_rec, k_snd, k_res, k_end⟩ := hk
  have c1_cong : c1.incarnation.congestion = pre.incarnation.congestion := by rw [hc1, hs7]; exact h6.1
  have c1_send : c1.incarnation.send = self5.incarnation.send := by
    rw [hc1, hs7]; exact h6.2.1.trans (hpre.2.1.trans (k_snd.trans tp_snd))
  have c1_res : c1.incarnation.resend = pre.incarnation.resend := by rw [hc1, hs7]; exact h6.2.2.1
  have c1_sc : c1.incarnation.send_cold = pre.incarnation.send_cold := by rw [hc1, hs7]; exact h6.2.2.2
  have Fc : ∀ x : conn.Conn B E,
      x.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val →
      x.send.una = c.incarnation.send.una → x.send.window = c.incarnation.send.window →
      x.congestion.recovery = c.incarnation.congestion.recovery →
      TcpLayerTopTimersEmitSent.timerResentEndAfter x.send_cold x.send.una pl.seq
          c.incarnation.send.max end1 x.send.window (pl.flags &&& arrive.SYN)
          (match x.congestion.recovery with | .Timeout => true | _ => false) =
        TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una pl.seq
          c.incarnation.send.max end1 c.incarnation.send.window (pl.flags &&& arrive.SYN)
          (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
    intro x e1 e2 e3 e4
    rw [TcpLayerTopTimersEmitSent.timerResentEndAfter_congr e1, e2, e3, e4]
  refine ⟨hend1_v, hend1_ne, by rw [c1_send, s5_una], by rw [c1_send, s5_nxt]; exact hnext1_v,
    by rw [c1_send, s5_max]; exact hmax1_v, by rw [c1_send, s5_win],
    by rw [c1_cong, hpre.1]; exact k_rec.trans (tp_rec.trans rec5),
    fun hno => by rw [c1_res, hpre.2.2.1, k_res, tp_res, s5_res]; exact hs1_no hno, ?_⟩
  rw [c1_sc, hpre.2.2.2, k_end]
  by_cases ht : 0 < pl.text.val
  · have ht0 : pl.text ≠ 0#u64 := fun h0 => by simp [h0] at ht
    rw [ite_eq_right (fun hc => ht0 hc.2.1), tp_end, cm5]
    simp only [ht, true_and, not_true_eq_false, false_and, or_false]
    by_cases hx : textColdTail c.incarnation.cold_mask
    · rw [ite_eq_left hx]
      exact (Fc self5 end5 s5_una s5_win rec5).trans (ite_eq_left hx).symm
    · rw [ite_eq_right hx]
      exact end5.trans (ite_eq_right hx).symm
  · simp only [ht, false_and, not_false_eq_true, true_and, false_or]
    have ht0 : pl.text = 0#u64 := by
      apply UScalar.eq_of_val_eq
      have zero : (0#u64 : U64).val = 0 := rfl
      omega
    have tend : cp.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val := by
      rw [tp_end, ite_eq_right (fun hc => ht hc.1)]
      exact end5
    have tcm : cp.cold_mask = c.incarnation.cold_mask := (tp_cm0 ht0).trans cm5
    have tuna : cp.send.una = c.incarnation.send.una := by rw [tp_snd, s5_una]
    have twin : cp.send.window = c.incarnation.send.window := by rw [tp_snd, s5_win]
    have trec : cp.congestion.recovery = c.incarnation.congestion.recovery := tp_rec.trans rec5
    by_cases hsf : (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · by_cases hx : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
      · rw [ite_eq_left ⟨hsf, ht0, by rw [tcm]; exact hx⟩, ite_eq_left hx]
        exact Fc cp tend tuna twin trec
      · rw [ite_eq_right (fun hc => hx (by rw [← tcm]; exact hc.2.2)), ite_eq_right hx]
        exact tend
    · have hes : end1 = pl.seq := by
        by_contra hne
        rcases hend1_ne.1 hne with h' | h'
        · exact ht h'
        · exact hsf h'
      rw [ite_eq_right (fun hc => hsf hc.1)]
      split
      · rw [hes, TcpLayerTopTimersEmitSent.timerResentEndAfter_empty]
        exact tend
      · exact tend

private theorem sent_established_finish {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c afterFlags afterCursor pre self6 self7 after : conn.Conn B E} {idle : Bool}
    (flags : afterFlags.state = .Established →
      c.incarnation.state = .Established ∧ afterFlags.send.fin = c.incarnation.send.fin)
    (cursorState : afterCursor.state = afterFlags.state)
    (cursorFin : afterCursor.send.fin = afterFlags.send.fin)
    (preState : pre.incarnation.state = afterCursor.state) (preSend : pre.incarnation.send = afterCursor.send)
    (arm : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6)
    (armSend : self6.incarnation.send = pre.incarnation.send)
    (settled : self7 = { self6 with incarnation.timers := self7.incarnation.timers })
    (tailShape : after = { self7 with owes := after.owes })
    (established : after.incarnation.state = .Established) :
    c.incarnation.state = .Established ∧ after.incarnation.send.fin = c.incarnation.send.fin := by
  have armState : self6.incarnation.state = pre.incarnation.state := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte] at arm
      rw [← ok_inj arm]
    · simp only [↓reduceIte] at arm
      exact (arm_idle_spec iR iM eR eM pre self6 arm).1
  have beforeState : after.incarnation.state = afterFlags.state := by
    rw [tailShape, settled]
    exact armState.trans (preState.trans cursorState)
  obtain ⟨oldState, fin⟩ := flags (beforeState.symm.trans established)
  refine ⟨oldState, ?_⟩
  rw [tailShape, settled]
  change self6.incarnation.send.fin = c.incarnation.send.fin
  rw [armSend, preSend, cursorFin, fin]

/-- The state the send's tail leaves is the state its flags step set: arming the idle
timer, settling the timers and the final `owes` keep it. -/
private theorem sent_finish_state {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {afterFlags afterCursor pre self6 self7 after : conn.Conn B E} {idle : Bool}
    (cursorState : afterCursor.state = afterFlags.state)
    (preState : pre.incarnation.state = afterCursor.state)
    (arm : (if idle = true then alive.Conn.arm_idle iR iM eR eM pre else ok pre) = ok self6)
    (settled : self7 = { self6 with incarnation.timers := self7.incarnation.timers })
    (tailShape : after = { self7 with owes := after.owes }) :
    after.incarnation.state = afterFlags.state := by
  have armState : self6.incarnation.state = pre.incarnation.state := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte] at arm
      rw [← ok_inj arm]
    · simp only [↓reduceIte] at arm
      exact (arm_idle_spec iR iM eR eM pre self6 arm).1
  rw [tailShape, settled]
  exact armState.trans (preState.trans cursorState)

private theorem iw_count_cold_guard (mask : U8) (before after : U64) (text : U64) :
    (if text > 0#u64 then
      if (mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED)) != 0#u8 then
        if (mask &&& conn.COLD_IW) != 0#u8 then after else before
      else before
     else before) =
    (if text > 0#u64 then
      if (mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
        if (mask &&& conn.COLD_IW) != 0#u8 then after else before
      else before
     else before) := by
  by_cases hw : (mask &&& conn.COLD_IW) != 0#u8
  · have includes (bits : U8) (h : bits.val &&& conn.COLD_IW.val = conn.COLD_IW.val) :
        (mask &&& bits) != 0#u8 := by
      apply bne_iff_ne.mpr
      intro zero
      apply bne_iff_ne.mp hw
      apply UScalar.eq_of_val_eq
      have hz : mask.val &&& bits.val = 0 := congrArg UScalar.val zero
      rw [show (mask &&& conn.COLD_IW).val = mask.val &&& conn.COLD_IW.val from UScalar.val_and _ _,
        ← h, ← Nat.and_assoc, hz, Nat.zero_and]
      rfl
    have old := includes (conn.COLD_TX ||| conn.COLD_IW) (by
      simp only [UScalar.val_or]
      unfold conn.COLD_TX conn.COLD_IW
      decide)
    have new := includes (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) (by
      simp only [UScalar.val_or]
      unfold conn.COLD_TX conn.COLD_IW conn.COLD_LIMITED
      decide)
    simp only [old, new, hw, ite_true]
  · simp only [hw, Bool.false_eq_true, ite_false, ite_self]

private def sentTupChanged {B E : Type} : SentTup B E → Bool
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, changedTimer) => changedTimer

/-- The native send continuation after its text and retransmit step. -/
private def sentAfterTuple {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (synFin : U8) (prevMax endSeq now : U64)
    (idle timerChanged : Bool) : Result (conn.Conn B E) := do
  let cold ←
    if synFin != 0#u8 then
      if plan.text = 0#u64 then
        if (row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
          output.Conn.sent_cold iR iM eR eM row plan prevMax endSeq now
        else ok row
      else ok row
    else ok row
  let unsent ← conn.Conn.unsent iR iM eR eM cold
  let (persist, timerChanged) ←
    if (unsent = 0#u64) || (cold.incarnation.send.max != cold.incarnation.send.una) then
      if cold.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
      else ok (cold.incarnation.timers.persist, timerChanged)
    else if cold.incarnation.timers.persist = seq.FAR then do
      let delay ← output.Conn.persist_ms iR iM eR eM cold
      ok (core.num.U64.saturating_add now delay, true)
    else ok (cold.incarnation.timers.persist, timerChanged)
  let pre := { cold with incarnation.timers.persist := persist }
  let armed ← if idle then alive.Conn.arm_idle iR iM eR eM pre else ok pre
  let settled ←
    if timerChanged then do
      let timers ← conn.Timers.settle armed.incarnation.timers
      ok { armed with incarnation.timers := timers }
    else ok armed
  let (afterText, more_text) ←
    if unsent > 0#u64
    then
      do
      let (n, b8) ←
        match settled.settings.nagle with
        | conn.Nagle.On => ok (conn.Nagle.On, false)
        | conn.Nagle.Off => ok (conn.Nagle.Off, true)
      let b9 ← seq.reached settled.incarnation.timers.persist settled.now
      ok ({ settled with settings := { settled.settings with nagle := n } },
        (((unsent >= settled.incarnation.agreed.send_mss) || b8) ||
        (settled.incarnation.send.next = settled.incarnation.send.una)) || b9)
    else ok (settled, false)
  let (f1, b8) ←
    match afterText.incarnation.send.fin with
    | conn.Fin.None => ok (conn.Fin.None, true)
    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
    | conn.Fin.Sent _ => ok (afterText.incarnation.send.fin, false)
  let (r9, b9) ←
    match afterText.incarnation.resend with
    | conn.Resend.No => ok (conn.Resend.No, true)
    | conn.Resend.First => ok (conn.Resend.First, false)
    | conn.Resend.Lost => ok (conn.Resend.Lost, false)
  let (ka1, b10) ←
    match afterText.incarnation.keep_alive_owed with
    | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
    | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
  let (r10, b11) ←
    match afterText.reset with
    | conn.Reset.None => ok (conn.Reset.None, true)
    | conn.Reset.Owed _ _ _ _ _ _ _ => ok (afterText.reset, false)
  if ((((((¬ afterText.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
    (¬ b10)) && b11) && (afterText.incarnation.send.next !=
    afterText.incarnation.send.iss)
  then
    ok
      {
        afterText
          with
          incarnation :=
            {
              afterText.incarnation
                with
                resend := r9,
                keep_alive_owed := ka1,
                send := { afterText.incarnation.send with fin := f1 }
            },
          owes := false,
          reset := r10
      }
  else
    ok
      {
        afterText
          with
          incarnation :=
            {
              afterText.incarnation
                with
                resend := r9,
                keep_alive_owed := ka1,
                send := { afterText.incarnation.send with fin := f1 }
            },
          reset := r10
      }


private theorem sent_walk_prefix {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 : conn.Conn B E)
      (idle tc1 : Bool) (end1 next1 max1 : U64) (tup : SentTup B E)
    (_hs1_eq : self1 =
      { c with incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion, incarnation.send_cold := self1.incarnation.send_cold })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from, incarnation.outstanding_since := self2.incarnation.outstanding_since })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin } })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv })
    (_hs1_no : c.incarnation.resend = .No → self1.incarnation.resend = .No)
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered)) ∧
      (((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = now) ∧
      (¬ ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧ c.incarnation.send.max = c.incarnation.send.una) →
        self2.incarnation.outstanding_since = c.incarnation.outstanding_since))
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup)
    (_remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) c.incarnation.send.max end1 now idle
      (sentTupChanged tup) = ok c1), P) : P := by
  unfold output.Conn.sent at h
  -- Step 1: `resent`
  obtain ⟨⟨r0, b0⟩, hrb0, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr0_eq : r0 = c.incarnation.resend := by
    cases hr : c.incarnation.resend <;> rw [hr] at hrb0 <;> exact (Prod.mk.inj (ok_inj hrb0)).1.symm
  have hb0_iff : b0 = true ↔ c.incarnation.resend = conn.Resend.No := by
    cases hr : c.incarnation.resend <;> rw [hr] at hrb0 <;> have := (Prod.mk.inj (ok_inj hrb0)).2 <;> simp [← this]
  obtain ⟨⟨self1, plan⟩, hs1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨rfl, hs1_eq, hs1_no, hs1_resend, hs1_cur⟩ :=
    sent_resent_facts iR iM eR eM c self1 built plan r0 b0 hr0_eq hb0_iff hs1
  -- Step 2: `idle_on` + `idle_sent`
  simp only [lift, bind_ok] at h
  obtain ⟨idle, hidle_on, h⟩ := bind_ok_inv h
  have hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On := by
    unfold alive.Conn.idle_on at hidle_on
    rw [hs1_eq] at hidle_on
    cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> obtain rfl := ok_inj hidle_on <;> simp
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hs2_facts := sent_idle_facts iR iM eR eM c self1 self2 built now idle hs1_eq hidle_iff hs2
  obtain ⟨hs2_eq, hs2_ka, hs2_idle⟩ := hs2_facts
  -- Step 3: `end` + `after_fin_sent`
  obtain ⟨⟨self3, end1⟩, hs3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs3_facts := sent_end_facts iR iM eR eM c self1 self2 self3 built end1 hs1_eq hs2_eq hs3
  obtain ⟨hs3_eq, hs3_st, hs3_reopen, hend1_v, hend1_ne, hs3_established, hs3_fin⟩ := hs3_facts
  -- Step 4: `sent_karn`
  obtain ⟨⟨st_s, st_b⟩, hst_s, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst_eq : st_s = self3.incarnation.agreed.stamps := by
    cases hs : self3.incarnation.agreed.stamps <;> rw [hs] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
  obtain ⟨self4, hs4, h⟩ := bind_ok_inv h
  have hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn } := by
    have ha_id : { self3 with incarnation.agreed := { self3.incarnation.agreed with stamps := st_s } } = self3 := by rw [hst_eq]
    split at hs4
    · rw [ha_id] at hs4; exact sent_karn_fields iR iM eR eM self3 self4 _ _ _ _ hs4
    · rw [ha_id] at hs4; obtain rfl := ok_inj hs4; rfl
  -- Step 5: `next` / `max` + `ACK` / `offer_window` / `offered`
  obtain ⟨next1, hnext1, h⟩ := bind_ok_inv h
  obtain ⟨max1, hmax1, h⟩ := bind_ok_inv h
  have hnext1_v : next1.val =
      if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val := by
    have hsn : self4.incarnation.send.next = c.incarnation.send.next := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsn] at hnext1
    split at hnext1
    · rename_i advances
      obtain rfl := ok_inj hnext1
      obtain ⟨used, ahead⟩ := (Bool.and_eq_true _ _).mp advances
      rw [ite_eq_right (bne_iff_ne.mp used)]
      have : c.incarnation.send.next.val < end1.val := of_decide_eq_true ahead
      exact (Nat.max_eq_left (Nat.le_of_lt this)).symm
    · rename_i stopped
      obtain rfl := ok_inj hnext1
      by_cases empty : end1 = built.plan.seq
      · rw [ite_eq_left empty]
      · rw [ite_eq_right empty]
        have ahead : ¬ c.incarnation.send.next < end1 := by
          intro greater
          apply stopped
          exact (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr empty, decide_eq_true greater⟩
        exact (Nat.max_eq_right (Nat.le_of_not_gt ahead)).symm
  have hmax1_v : max1.val = max end1.val c.incarnation.send.max.val := by
    have hsm : self4.incarnation.send.max = c.incarnation.send.max := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsm] at hmax1
    split at hmax1
    · rename_i hgt; obtain rfl := ok_inj hmax1; have : c.incarnation.send.max.val < end1.val := hgt; omega
    · rename_i hle; obtain rfl := ok_inj hmax1; have : ¬ c.incarnation.send.max.val < end1.val := hle; omega
  obtain ⟨⟨self5, tc1⟩, hs5, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs5_facts : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 },
        incarnation.recv := self5.incarnation.recv } ∧
      ((built.plan.flags &&& arrive.ACK) ≠ 0#u8 → self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR) ∧
      ((built.plan.flags &&& arrive.ACK) = 0#u8 → self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv) := by
    by_cases hack : (built.plan.flags &&& arrive.ACK) != 0#u8
    · have hack_ne : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by simpa [bne_iff_ne] using hack
      simp only [hack, ↓reduceIte] at hs5
      obtain ⟨⟨i4, _⟩, hi4, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair] at hs5
      have hi4_far : i4 = seq.FAR := by
        split at hi4
        · exact (Prod.mk.inj (ok_inj hi4)).1.symm
        · rename_i hnf
          have hfeq : self4.incarnation.timers.ack = seq.FAR := by
            by_contra hne; apply hnf; simpa [bne_iff_ne] using hne
          rw [(Prod.mk.inj (ok_inj hi4)).1.symm, hfeq]
      obtain ⟨c_ack, hc_ack, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      have hc_ack_eq : c_ack = { self4 with
          incarnation.ack_owed := false, incarnation.last_ack_sent := self4.incarnation.recv.next,
          incarnation.timers := { self4.incarnation.timers with ack := seq.FAR },
          incarnation.send := { self4.incarnation.send with next := next1, max := max1 },
          incarnation.recv := c_ack.recv } := by
        split at hc_ack
        · have hf := offer_window_fields iR iM eR eM _ c_ack hc_ack
          rw [hf, hi4_far]
        · have hf := offered_fields iR iM eR eM _ c_ack _ hc_ack
          rw [hf, hi4_far]
      refine ⟨by rw [hc_ack_eq], fun _ => ⟨by rw [hc_ack_eq], by rw [hc_ack_eq]⟩,
        fun h0 => absurd h0 hack_ne⟩
    · have hack_0 : (built.plan.flags &&& arrive.ACK) = 0#u8 := by
        by_contra hne; exact hack (bne_iff_ne.mpr hne)
      simp only [hack, ↓reduceIte] at hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      exact ⟨by cases self4; rfl, fun hne => absurd hack_0 hne,
        fun _ => ⟨by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq],
          by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩⟩
  obtain ⟨hs5_eq, hs5_ack_t, hs5_ack_f⟩ := hs5_facts
  -- Step 6: big tuple block (`plan.text > 0` / `retransmit` arming) via standalone `sent_tup_facts`!
  obtain ⟨tup, htup, h⟩ := bind_ok_inv h
  have tupleRun : sentTupStep iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 = ok tup := by as_aux_lemma =>
    unfold sentTupStep
    simp only [lift, bind_ok]
    exact htup
  have remainder : sentAfterTuple iR iM eR eM (tupToConn tup) built.plan syn_fin
      c.incarnation.send.max end1 now idle (sentTupChanged tup) = ok c1 := by as_aux_lemma =>
    rcases tup with ⟨state, ackOwed, idleMode, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, rttConfig, opened, isn, probesUnanswered, probeAnswered,
    lastHeard, keepAliveFrom, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, twAtFar, recoveryExit, settings,
    owes, changed, rowNow, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, changedTimer⟩
    unfold sentAfterTuple sentTupChanged
    simp only [uncurry_apply_pair] at h
    exact h
  exact finish self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_no hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder

private theorem sent_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.last_send =
      if plan.text > 0#u64 then now else row.incarnation.last_send := by
  unfold sentTupStep at run
  split at run
  · obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨selected, read, write⟩ := bind_ok_inv run
    by_cases text : plan.text > 0#u64
    case' pos =>
      rw [ite_eq_left text] at read ⊢
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      simp only [lift, bind_ok] at read
      obtain ⟨_, _, read⟩ := bind_ok_inv read
      obtain ⟨⟨_, _⟩, _, read⟩ := bind_ok_inv read
      simp only [uncurry_apply_pair] at read
      obtain rfl := ok_inj read
    case' neg =>
      rw [ite_eq_right text] at read ⊢
      obtain rfl := ok_inj read
    all_goals
      simp only [uncurry_apply_pair] at write
      obtain ⟨⟨_, _, _, _⟩, _, write⟩ := bind_ok_inv write
      simp only [uncurry_apply_pair] at write
      exact (congrArg (fun fields : SentTup B E =>
        (tupToConn fields).incarnation.last_send) (ok_inj write)).symm
  · rename_i skipped
    obtain rfl := ok_inj run
    have noText : ¬ plan.text > 0#u64 := by
      intro text
      apply skipped
      simp only [text, decide_true, Bool.true_or]
    rw [ite_eq_right noText]
    rfl

private theorem sent_after_tuple_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.last_send = before.incarnation.last_send := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldClock : cold.incarnation.last_send = before.incarnation.last_send := by
    split at coldRun
    · split at coldRun
      · split at coldRun
        · exact TcpLayerTopTimersEmitSent.sent_cold_last_send iR iM eR eM before cold
            plan prevMax endSeq now coldRun
        · obtain rfl := ok_inj coldRun; rfl
      · obtain rfl := ok_inj coldRun; rfl
    · obtain rfl := ok_inj coldRun; rfl
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨armed, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨settled, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨queued, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape armed settled queued sent tc2 more unsent settleRun queuedRun tail
  rw [tailShape.1, tailShape.2.1]
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok armed := idleRun
  cases idle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
    obtain rfl := ok_inj idleRun'
    exact coldClock
  | true =>
    simp only [↓reduceIte] at idleRun'
    obtain ⟨_, _, _, _, executed, _⟩ :=
      TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
    rw [idleRun'] at executed
    obtain rfl := ok_inj executed
    exact coldClock

/-- A completed positive-text send records the handoff clock. A control-only
send retains the previous text-send clock. -/
theorem sent_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.last_send =
      if built.plan.text > 0#u64 then now else old.incarnation.last_send := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder
  rw [sent_after_tuple_last_send iR iM eR eM (tupToConn tuple) sent built.plan
    _ _ _ _ _ _ remainder]
  rw [sent_tuple_last_send iR iM eR eM self5 built.plan end1 old.incarnation.send.max
    now tc1 tuple tupleRun]
  rw [shape5, shape4, shape3, shape2, shape1]

#print axioms sent_last_send

/-- The send tail keeps the retry fields after selecting the deadline. -/
private theorem sent_after_tuple_retry_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (noText : plan.text = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.retrans.una_since = before.incarnation.retrans.una_since ∧
      sent.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
  unfold sentAfterTuple at remainder
  obtain ⟨coldRow, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : coldRow.incarnation.retrans.una_since = before.incarnation.retrans.una_since ∧
      coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
    have noChange (kept : ok before = ok coldRow) :
        coldRow.incarnation.retrans.una_since = before.incarnation.retrans.una_since ∧
          coldRow.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions := by
      obtain rfl := ok_inj kept
      exact ⟨rfl, rfl⟩
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact TcpLayerTopTimersEmitSent.sent_cold_retry_fields iR iM eR eM before
          coldRow plan prevMax endSeq now coldRun
      · exact noChange coldRun
    · exact noChange coldRun
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { coldRow with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok self6 := idleRun
  have idleKept : self6.incarnation.retrans = coldRow.incarnation.retrans := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      rfl
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      rfl
  have sentRetry : sent.incarnation.retrans = coldRow.incarnation.retrans := by
    rw [tailShape.1, tailShape.2.1]
    exact idleKept
  rw [sentRetry]
  exact coldKept

/-- Sending an armed control segment keeps the waiting retry clock and count. -/
theorem sent_keeps_armed_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (armed : old.incarnation.timers.retransmit ≠ seq.FAR)
    (unheld : old.incarnation.ecn.timer_hold = false)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.una_since = old.incarnation.retrans.una_since ∧
      sent.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked tupleRun remainder
  have armed5 : self5.incarnation.timers.retransmit ≠ seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact armed
  have unheld5 : self5.incarnation.ecn.timer_hold = false := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unheld
  have tupleKept := sent_tup_keeps_armed_stall iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText armed5 unheld5 tupleRun
  have nativeRetry : self5.incarnation.retrans = old.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans (tupleKept.1.trans (congrArg conn.RetransLimits.una_since nativeRetry)),
    count.trans (tupleKept.2.trans (congrArg conn.RetransLimits.retransmissions nativeRetry))⟩

/-- The first wire control send records its own clock and starts with no retries. -/
theorem sent_starts_wire_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (noText : built.plan.text = 0#u64)
    (control : (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (unarmed : old.incarnation.timers.retransmit = seq.FAR)
    (fresh : old.retrans.first_handoff = .None)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.retrans.una_since = now ∧
      sent.incarnation.retrans.retransmissions = 0#u8 := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end occupied _next _max _acked _unacked tupleRun remainder
  have unarmed5 : self5.incarnation.timers.retransmit = seq.FAR := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact unarmed
  have fresh5 : self5.retrans.first_handoff = .None := by
    rw [shape5, shape4, shape3, shape2, shape1]
    exact fresh
  obtain ⟨origin, retries⟩ := sent_tup_starts_wire_retry iR iM eR eM self5 built.plan end1
    old.incarnation.send.max now tc1 tuple noText (occupied.mpr (Or.inr control)) unarmed5 fresh5 tupleRun
  obtain ⟨clock, count⟩ := sent_after_tuple_retry_fields iR iM eR eM (tupToConn tuple)
    sent built.plan _ _ _ _ _ _ noText remainder
  exact ⟨clock.trans origin, count.trans retries⟩

/-- One walk of the translated `output.Conn.sent`: the sender cursor, and the burst
decrease under the burst premises. -/
private theorem sent_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    (∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.rtt = c.incarnation.rtt ∧
        (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
        (endSeq ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
          c.ecn.timer_hold = false →
          c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
        (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
        (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (endSeq ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val)) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max endSeq).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c1.incarnation.state = .Established →
        c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin) ∧
      (1000 ≤ c.incarnation.rtt.rto.val → c.incarnation.state = .SynReceived →
        (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
        c1.incarnation.state = .FinWait1)) ∧
    (c.incarnation.send.next.val < seq.LIMIT.val →
     c.incarnation.send.max.val < seq.LIMIT.val →
     c.incarnation.send.iss.val ≤ c.incarnation.send.una.val →
     c.incarnation.send.iss.val ≤ c.incarnation.send.next.val →
     c.incarnation.send.next.val ≤ c.incarnation.send.max.val →
     c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
     1000 ≤ c.incarnation.rtt.rto.val →
     (c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val) →
     (c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val) →
     IdleDeadlineOk c →
     PlanFacts c built.plan →
     rowBurstLt now c c1) := by
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_no hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle
    hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder
  let syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have htup_cur := sent_tup_cursor iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  have htup_all := fun hrto5 =>
    sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5 tup tupleRun
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have hs6_cold_f : self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No)) := by as_aux_lemma =>
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · obtain ⟨shape, rxt, mask, probe, _, _⟩ := sent_cold_fields iR iM eR eM c_tup
            self6_cold built.plan c.incarnation.send.max end1 now hs6_cold
          exact ⟨shape, rxt, mask, probe⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have hs5_core := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq
  obtain ⟨s5_st, s5_res, s5_rxt, s5_kao, s5_kaf, s5_os, s5_pr, s5_iss, s5_una, s5_nxt, s5_max, s5_win,
    s5_rtt, s5_isn, s5_pa, s5_rst, s5_kms, s5_ums, s5_lh, s5_reo3, s5_tw, s5_ret, s5_id, s5_cm⟩ := hs5_core
  have tailShape := sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have armShape := sent_arm_idle_keep iR iM eR eM idle c_pre6 self6 hs6_op
  clear remainder hs6
  -- The sender cursor follows from the native writes alone.
  have hcur : SentCursor c built.plan c1 end1 := by as_aux_lemma =>
    have rec5 : self5.incarnation.congestion.recovery = c.incarnation.congestion.recovery := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]; exact hs1_cur.1
    have end5 : self5.incarnation.send_cold.timer_resent_end.val = c.incarnation.send_cold.timer_resent_end.val := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]; exact congrArg UScalar.val hs1_cur.2.1
    have cm5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    obtain ⟨hc1_shape, hs7_shape, _⟩ :=
      tailShape
    exact sent_cursor_assemble c self1 self5 c_tup self6_cold c_pre6 self6 self7 c1 built.plan
      end1 next1 max1 hend1_v hend1_ne hnext1_v hmax1_v hs1_no rec5 end5 cm5 s5_una s5_nxt s5_max
      s5_win s5_res htup_cur
      (by
        have shape := sent_syn_fin_cold iR iM eR eM c_tup self6_cold built.plan syn_fin
          c.incarnation.send.max end1 now hs6_cold
        exact ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1⟩)
      ⟨rfl, rfl, rfl, rfl⟩ armShape
      hc1_shape hs7_shape
  have final_timer : c1.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit := by as_aux_lemma =>
    obtain ⟨tail_state, _, _, _, tail_timer, _⟩ :=
      tailShape
    have arm_timer : self6.incarnation.timers.retransmit = c_pre6.incarnation.timers.retransmit := by
      cases idle with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
        obtain rfl := ok_inj hs6_op
        rfl
      | true =>
        simp only [↓reduceIte] at hs6_op
        exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [tail_state]
    change self7.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit
    rw [tail_timer, arm_timer]
    change self6_cold.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit
    rw [hs6_cold_f.1]
  have htimer (hrto : 1000 ≤ c.incarnation.rtt.rto.val) :
      c1.incarnation.rtt = c.incarnation.rtt ∧
      (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (end1 ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
        c.ecn.timer_hold = false →
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (end1 ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val) := by as_aux_lemma =>
    have stage := htup_all (by rw [s5_rtt]; exact hrto)
    have final_rtt : c1.incarnation.rtt = c.incarnation.rtt := by
      obtain ⟨tail_state, tail_shape, _⟩ :=
        tailShape
      have arm_rtt : self6.incarnation.rtt = c_pre6.incarnation.rtt := by
        cases idle with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
          obtain rfl := ok_inj hs6_op
          rfl
        | true =>
          simp only [↓reduceIte] at hs6_op
          exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [tail_state, tail_shape]
      change self6.incarnation.rtt = c.incarnation.rtt
      rw [arm_rtt]
      change self6_cold.incarnation.rtt = c.incarnation.rtt
      rw [hs6_cold_f.1]
      exact (stage.1.2.2.2.2.2.1).trans s5_rtt
    refine ⟨final_rtt, ?_⟩
    have info := stage.2.1
    change (c_tup.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∨
      c_tup.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (end1 ≠ built.plan.seq → self5.incarnation.timers.retransmit = seq.FAR →
        self5.ecn.timer_hold = false →
        c_tup.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ c_tup.timers.retransmit.val) ∧
      (self5.incarnation.timers.retransmit ≠ seq.FAR →
        self5.incarnation.timers.retransmit.val ≤ c_tup.incarnation.timers.retransmit.val) ∧
      (end1 ≠ built.plan.seq → built.plan.seq = self5.incarnation.send.una →
        self5.incarnation.send.una.val ≤ c.incarnation.send.max.val →
        (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
          built.plan.seq.val < c.incarnation.send.max.val) →
        c_tup.incarnation.timers.retransmit ≠ seq.FAR →
        min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
          c_tup.incarnation.timers.retransmit.val) at info
    rw [final_timer]
    have marker : self5.retrans.first_handoff = c.retrans.first_handoff := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hold : self5.ecn.timer_hold = c.ecn.timer_hold := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have una5 : self5.incarnation.send.una = c.incarnation.send.una := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    simpa only [s5_ret, s5_rtt, marker, hold, una5] using info
  have hcount (hrto : 1000 ≤ c.incarnation.rtt.rto.val) : c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max end1).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent := by as_aux_lemma =>
    have tupleCount := (htup_all (by rw [s5_rtt]; exact hrto)).2.2
    have coldCount := (sent_syn_fin_cold iR iM eR eM c_tup self6_cold built.plan syn_fin
      c.incarnation.send.max end1 now hs6_cold).2.2.2.2
    have armCount : self6.incarnation.send_cold = c_pre6.incarnation.send_cold := armShape.2.2.2
    obtain ⟨tailState, tailShape, _⟩ := tailShape
    rw [tailState, tailShape, armCount]
    change self6_cold.incarnation.send_cold.iw_sent = _
    rw [coldCount]
    change c_tup.incarnation.send_cold.iw_sent = _ at tupleCount
    have mask5 : self5.incarnation.cold_mask = c.incarnation.cold_mask := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have count5 : self5.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq]
      exact hs1_cur.2.2.1
    have initial5 := scIW_count_congr self5 c built.plan c.incarnation.send.max end1 count5
    rw [mask5, count5, initial5] at tupleCount
    exact tupleCount.trans (iw_count_cold_guard c.incarnation.cold_mask
      c.incarnation.send_cold.iw_sent
      (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max end1).iw_sent built.plan.text)
  have hestablished (hrto : 1000 ≤ c.incarnation.rtt.rto.val) (established : c1.incarnation.state = .Established) :
      c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin := by as_aux_lemma =>
    have beforeArm := sent_pre6_bridge now pers1 c_tup self6_cold self5
      (htup_all (by rw [s5_rtt]; exact hrto)).1 hs6_cold_f
    have afterFlags : self5.incarnation.send.fin = self3.incarnation.send.fin := by rw [hs5_eq, hs4_eq]
    exact sent_established_finish hs3_established s5_st afterFlags beforeArm.1
      beforeArm.2.2.2.2.1 hs6_op armShape.2.1 tailShape.2.1 tailShape.1 established
  have hfinState (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
      (synRecv : c.incarnation.state = .SynReceived)
      (finBit : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
      c1.incarnation.state = .FinWait1 := by as_aux_lemma =>
    have beforeArm := sent_pre6_bridge now pers1 c_tup self6_cold self5
      (htup_all (by rw [s5_rtt]; exact hrto)).1 hs6_cold_f
    rw [sent_finish_state s5_st beforeArm.1 hs6_op tailShape.2.1 tailShape.1]
    exact hs3_fin finBit synRecv
  refine ⟨⟨end1, hcur, htimer, hcount, hestablished, hfinState⟩, fun hnext_lt hmax_lt _hiss_una hiss_next hnext_max huna_max hrto hka_ms
    hut_ms hidle hpf => ?_⟩
  as_aux_lemma =>
    have htup_all := htup_all (by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hrto)
    obtain ⟨cp_st, cp_ao, cp_res, cp_kao, cp_snd, cp_rtt, cp_isn, cp_pr, cp_pa, cp_rst,
      cp_kms, cp_ums, cp_lh, cp_kaf, cp_os, cp_reo, cp_rxt, cp_tw, cp_ack, cp_id, cp_cm, cp_ret⟩ :=
      sent_pre6_bridge now pers1 c_tup self6_cold self5 htup_all.1 hs6_cold_f
    rcases hs3_reopen with sameReopen | ⟨beforeTw, afterTw⟩
    swap
    · have hs6_reopen : self6.reopen = c_pre6.reopen := by
        cases hIdle : idle
        · simp only [hIdle, Bool.false_eq_true, ↓reduceIte] at hs6_op
          rw [← ok_inj hs6_op]
        · simp only [hIdle, ↓reduceIte] at hs6_op
          exact (arm_idle_spec iR iM eR eM c_pre6 self6 hs6_op).2.2.1
      have htail := sent_tail_burst_eq now self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
      left
      rw [htail.1]
      exact probeAnsBit_clear_reopen c self6 beforeTw
        (by rw [hs6_reopen, cp_reo, s5_reo3]; exact afterTw)
    have s5_reo : self5.reopen = c.reopen := s5_reo3.trans sameReopen
    have hpa_disj : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered ∨
        (c.incarnation.probe_answered = conn.Answered.Yes ∧ c_pre6.incarnation.probe_answered = conn.Answered.No) := by
      rcases cp_pa with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.trans s5_pa)
      · exact Or.inr ⟨s5_pa.symm.trans h1, h2⟩
    -- Step 7: tail (`more_text` / `owes := false`) leaves ALL burst fields unchanged!
    have htail_eq := sent_tail_burst_eq now self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
    -- First, check if `probe_answered` dropped (`Yes -> No`): if so, `L4` strictly drops!
    rcases hpa_disj with hpa_eq | ⟨hpa_yes, hpa_no⟩
    swap
    · have hs6_pa_reo := sent_pa_drop_idle iR iM eR eM idle c c_pre6 self6 hpa_no (cp_reo.trans s5_reo) hs6_op
      left
      rw [htail_eq.1]
      unfold probeAnsBit
      rw [hs6_pa_reo.1, hs6_pa_reo.2, hpa_yes]
      cases c.reopen.from_tw <;> decide
    -- Otherwise `probe_answered` is unchanged. Check `self6` fields!
    obtain ⟨f_st, f_ao, f_res, f_kao, f_snd, f_isn, f_pa, f_rst, f_reo, f_sc, f_tw, f_ack, f_cm, f_ret, f_id⟩ :=
      sent_step6_idle iR iM eR eM now next1 max1 end1 idle c self2 self3 self5 c_pre6 self6 built
        huna_max hrto hka_ms hut_ms hidle hpf hidle_iff hs2_idle hs3_st hend1_ne hmax1_v hpa_eq
        cp_st cp_ao cp_res cp_kao cp_snd cp_rtt cp_isn cp_pr cp_rst cp_kms cp_ums cp_lh cp_kaf cp_os cp_reo
        cp_rxt cp_tw cp_ack cp_id cp_cm cp_ret s5_st s5_kao s5_kaf s5_os s5_pr s5_iss s5_una s5_nxt s5_max
        s5_win s5_rtt s5_kms s5_ums s5_lh s5_ret s5_id s5_cm hs6_op
    have armedFar : self6.incarnation.tw_at_far = c_pre6.incarnation.tw_at_far := by
      cases idle
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
        rw [← ok_inj hs6_op]
      · simp only [↓reduceIte] at hs6_op
        exact (arm_idle_spec_with_far iR iM eR eM c_pre6 self6 hs6_op).2.2.1.2
    have finalFar : self6.incarnation.tw_at_far = c.incarnation.tw_at_far := by
      rw [armedFar]
      change self6_cold.incarnation.tw_at_far = c.incarnation.tw_at_far
      rw [hs6_cold_f.1]
      change c_tup.incarnation.tw_at_far = c.incarnation.tw_at_far
      have fields := htup_all.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, tupleFar⟩, _⟩ := fields
      rw [tupleFar, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    exact sent_final_progress now c self6 c1 built next1 max1 end1 syn_fin rfl
      hnext_lt hmax_lt hiss_next hnext_max hidle hpf htail_eq f_pa f_cm
      (f_tw.trans s5_tw) (f_reo.trans s5_reo) finalFar (by rw [f_st, s5_st]; exact hs3_st) f_ret f_id
      (fun hne => ⟨f_ao.trans (hs5_ack_t hne).1, f_ack.trans (hs5_ack_t hne).2⟩)
      (fun h0 => ⟨f_ao.trans (hs5_ack_f h0).1, f_ack.trans (hs5_ack_f h0).2.1⟩)
      (f_rst.trans s5_rst) (f_isn.trans s5_isn) (by rw [f_snd, s5_iss])
      (by rw [f_snd, s5_max]) (by rw [f_snd, s5_nxt]) hmax1_v hnext1_v hend1_v
      (by unfold SendResendFrame at hs1_resend ⊢
          rw [f_res, f_sc, s5_res, s5_rxt]; exact hs1_resend)
      (by rw [f_kao, s5_kao]; exact hs2_ka)
      (fun hon hka => by rw [f_kao, s5_kao]; exact ((hs2_idle hon).1.1 hka).1)

theorem sent_burst_lt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (hnext_lt : c.incarnation.send.next.val < seq.LIMIT.val)
    (hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val)
    (_hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    rowBurstLt now c c1 := by
  exact (sent_walk iR iM eR eM now c c1 built h).2 hnext_lt hmax_lt _hiss_una hiss_next hnext_max
    huna_max hrto hka_ms hut_ms hidle hpf

/-- The actual sent callback retains its initial-window counter through
text housekeeping, SYN/FIN handling, idle arming and the final row write. -/
theorem sent_initial_count {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ c.incarnation.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq, SentCursor c built.plan c1 endSeq ∧
      c1.incarnation.send_cold.iw_sent = if built.plan.text > 0#u64 then
          if (c.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
            if (c.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
            then (TcpLayerTopTimersEmitSent.scIW c built.plan c.incarnation.send.max endSeq).iw_sent
            else c.incarnation.send_cold.iw_sent
          else c.incarnation.send_cold.iw_sent
        else c.incarnation.send_cold.iw_sent := by
  obtain ⟨endSeq, cursor, _, count, _⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact ⟨endSeq, cursor, count rto_lower⟩

#print axioms sent_initial_count

/-- If the send leaves an ESTABLISHED row, it retains the state's FIN marker.
Sending a FIN in that state takes the row to FIN-WAIT-1. -/
theorem sent_established_fin_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val) (established : c1.incarnation.state = .Established) :
    c.incarnation.state = .Established ∧ c1.incarnation.send.fin = c.incarnation.send.fin := by
  obtain ⟨_, _, _, _, frame, _⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact frame rtoLower established

#print axioms sent_established_fin_frame

/-- **A FIN sent from SYN-RECEIVED leaves SYN-RECEIVED in the same step**
(`layers/tcp/src/output.rs`, `Conn::sent` calls `after_fin_sent`, which moves
SYN-RECEIVED to FIN-WAIT-1; RFC 9293 section 3.10.4, SYN-RECEIVED STATE: "If no
SENDs have been issued and there is no pending data to send, then form a FIN
segment and send it, and enter FIN-WAIT-1 state"): the row the send leaves is in
FIN-WAIT-1. -/
theorem sent_fin_leaves_synReceived {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1)
    (rtoLower : 1000 ≤ c.incarnation.rtt.rto.val) (synRecv : c.incarnation.state = .SynReceived)
    (finBit : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true) :
    c1.incarnation.state = .FinWait1 := by
  obtain ⟨_, _, _, _, _, leaves⟩ := (sent_walk iR iM eR eM now c c1 built run).1
  exact leaves rtoLower synRecv finBit

#print axioms sent_fin_leaves_synReceived

/-- **The sender cursor after `output.Conn.sent`** (`layers/tcp/src/output.rs`, `Conn::sent`):
SND.UNA, SND.NXT, SND.MAX, the window, the recovery phase, `Resend::No`, and the timer
resend end, read from the translated function. -/
theorem sent_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq := by
  obtain ⟨endSeq, cursor, _⟩ := (sent_walk iR iM eR eM now c c1 built h).1
  exact ⟨endSeq, cursor⟩

/-- A send cannot advance the cursor beyond the end of the flight. -/
theorem sent_next_le_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (bound : old.send.next.val ≤ old.send.max.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.send.next.val ≤ sent.send.max.val := by
  obtain ⟨_, cursor⟩ := sent_cursor iR iM eR eM now old sent built run
  change sent.incarnation.send.next.val ≤ sent.incarnation.send.max.val
  rw [cursor.next_val, cursor.max_val]
  split
  · exact bound.trans (Nat.le_max_right _ _)
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, bound.trans (Nat.le_max_right _ _)⟩

/-- A successful send retains its retransmission timer or allocates the actual RTO
at this clock. A sequence-occupying send with a FAR timer allocates a deadline
when ECN is not holding the timer. -/
theorem sent_retransmit_timer {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (c1.incarnation.timers.retransmit = c.incarnation.timers.retransmit ∨
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (endSeq ≠ built.plan.seq → c.incarnation.timers.retransmit = seq.FAR →
        c.ecn.timer_hold = false →
        c1.incarnation.timers.retransmit.val = min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
      (c.ecn.timer_hold = true → c.timers.retransmit.val ≤ c1.timers.retransmit.val) ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
          c.incarnation.timers.retransmit.val ≤ c1.incarnation.timers.retransmit.val) ∧
        (endSeq ≠ built.plan.seq → built.plan.seq = c.incarnation.send.una →
          c.incarnation.send.una.val ≤ c.incarnation.send.max.val →
          (c.ecn.timer_hold = true → c.retrans.first_handoff = .Deferred →
            built.plan.seq.val < c.incarnation.send.max.val) →
          c1.incarnation.timers.retransmit ≠ seq.FAR →
          min (now.val + min c.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
            c1.incarnation.timers.retransmit.val) := by
  obtain ⟨endSeq, cursor, timer, _⟩ := (sent_walk iR iM eR eM now c c1 built h).1
  exact ⟨endSeq, cursor, (timer hrto).2⟩

/-- A send with a retransmission obligation has a finite timer, a newly
saturated deadline, or a retained saturated pacing hold. -/
theorem sent_retransmit_armed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old row : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (owedTimer : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
      old.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 old.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok row) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧ row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨endSeq, cursor, result, _⟩ := (sent_walk iR iM eR eM now old row built run).1
  obtain ⟨sameRtt, timer, allocates, _⟩ := result rto_lower
  refine ⟨endSeq, cursor, sameRtt, ?_⟩
  by_cases finite : row.incarnation.timers.retransmit ≠ seq.FAR
  · exact Or.inl finite
  · have far : row.incarnation.timers.retransmit = seq.FAR := Classical.not_not.mp finite
    have allocatedArmed (deadline : row.incarnation.timers.retransmit.val =
        min (now.val + min old.rtt.rto.val seq.FAR.val) U64.max) :
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val := by
      have farMax : seq.FAR.val = U64.max := by
        rw [far_val]
        simp [U64.max, UScalar.max, U64.numBits]
      have clipped : U64.max ≤ now.val + min old.rtt.rto.val seq.FAR.val := by
        have cap := Nat.min_le_left (now.val + min old.rtt.rto.val seq.FAR.val) U64.max
        rw [← deadline, far, farMax] at cap
        simpa only [farMax] using cap
      have upper : min old.rtt.rto.val seq.FAR.val ≤ max 1000 row.incarnation.rtt.rto.val := by
        rw [sameRtt]
        exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
      rw [farMax]
      omega

    rcases timer with retained | allocated
    · have oldFar := retained.symm.trans far
      rcases owedTimer with occupied | finiteOld | saturated
      · cases hold : old.ecn.timer_hold
        · exact Or.inr (Or.inl (allocatedArmed
            (allocates (cursor.end_ne.mpr occupied) oldFar hold)))
        · exact Or.inr (Or.inr ⟨rfl, oldFar⟩)
      · exact (finiteOld oldFar).elim
      · exact Or.inr (Or.inl (by simpa only [sameRtt] using saturated))
    · exact Or.inr (Or.inl (allocatedArmed allocated))

theorem sent_retransmit_armed_of_finite_hold {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old row : conn.Conn B E) (built : output.Built)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (heldArmed : old.ecn.timer_hold = true →
      old.timers.retransmit ≠ seq.FAR)
    (owedTimer : (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
      old.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ now.val + max 1000 old.rtt.rto.val)
    (run : output.Conn.sent iR iM eR eM old built now = ok row) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧ row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ now.val + max 1000 row.incarnation.rtt.rto.val) := by
  obtain ⟨endSeq, cursor, sameRtt, done⟩ :=
    sent_retransmit_armed iR iM eR eM now old row built rto_lower owedTimer run
  refine ⟨endSeq, cursor, sameRtt, ?_⟩
  rcases done with finite | saturated | ⟨hold, oldFar⟩
  · exact Or.inl finite
  · exact Or.inr saturated
  · exact (heldArmed hold oldFar).elim

/-- Read the retransmission timer of a sequence-occupying write from its selected slot. -/
theorem write_chosen_row_retransmit_armed {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧ SentCursor old s.built.plan row endSeq ∧
      row.incarnation.rtt = old.rtt ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, sameRtt, deadline⟩ := sent_retransmit_armed _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) row s.built rto_lower (Or.inl occupied) sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, sameRtt, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · rwa [clock]

/-- A prepared control write publishes the native retry fields on the selected slot. -/
theorem write_chosen_row_retry_fields {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (noText : s.built.plan.text = 0#u64)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (old.incarnation.timers.retransmit = seq.FAR → old.retrans.first_handoff = .None →
        (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
        row.incarnation.retrans.una_since = s'.clock ∧ row.incarnation.retrans.retransmissions = 0#u8) ∧
      (old.incarnation.timers.retransmit ≠ seq.FAR → old.incarnation.ecn.timer_hold = false →
        row.incarnation.retrans.una_since = old.incarnation.retrans.una_since ∧
          row.incarnation.retrans.retransmissions = old.incarnation.retrans.retransmissions) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩, ?_, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · intro unarmed fresh control
    rw [clock]
    exact sent_starts_wire_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText control unarmed fresh sent
  · intro armed unheld
    exact sent_keeps_armed_retry _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built noText armed unheld sent

/-- A successful write preserves the FIN marker of an ESTABLISHED row in its slot. -/
theorem write_chosen_established_fin_frame {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rtoLower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row, SlotSome mem s' i row ∧
      (row.incarnation.state = .Established → old.state = .Established ∧ row.incarnation.send.fin = old.send.fin) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩,
    sent_established_fin_frame _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) row s.built sent rtoLower⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_established_fin_frame

/-- The actual refusal keeps the send callback’s timer-resend frontier and retains or arms
the retransmission timer through the engine's loss bookkeeping. -/
theorem unsent_chosen_row_retransmit_armed {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn} {i : Usize} {now : U64}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (occupied : 0 < s.built.plan.text.val ∨
      (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (run : Tcp.unsent_chosen mem s now = ok s') :
    ∃ row, SlotSome mem s' i row ∧ row.incarnation.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.incarnation.send_cold.timer_resent_end.val ∧
      (row.incarnation.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, next, read, sent, clock, rows, _⟩ :=
    TcpLayerTopTimersBurst.unsent_chosen_row_spec mem storage s s' now i old prepared observed run
  let row := unsentAfterSent next
  obtain ⟨_, _, sameRtt, deadline⟩ := sent_retransmit_armed _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) next s.built rto_lower (Or.inl occupied) sent
  obtain ⟨endSeq, cursor⟩ :=
    sent_cursor _ _ _ _ (effNow s now) (rowAtClock (effNow s now) old) next s.built sent
  have frontier : old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val := by
    change old.send_cold.timer_resent_end.val ≤ next.send_cold.timer_resent_end.val
    rw [cursor.before_clock.resent_end]
    split
    · unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
      split_ifs
      · exact Nat.le_max_left _ _
      · exact le_rfl
    · exact le_rfl
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, ⟨count, ?_, bound, ?_⟩, sameRtt, frontier, ?_⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp
  · rw [clock]
    exact deadline

/-- The successful prepared-row write publishes the exact native initial
count in the same selected storage slot. -/
theorem write_chosen_row_initial_count {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn}
    {i : Usize} {now : U64} {out out' : Slice U8}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (writes : ∀ b result, output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built out = ok (b, result) → b = true)
    (run : Tcp.write_chosen mem s now out = ok (s', out')) :
    ∃ row endSeq, SlotSome mem s' i row ∧ SentCursor old s.built.plan row endSeq ∧
      row.incarnation.send_cold.iw_sent = if s.built.plan.text > 0#u64 then
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then (TcpLayerTopTimersEmitSent.scIW old s.built.plan old.send.max endSeq).iw_sent
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent
      else old.send_cold.iw_sent := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, row, read, _, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.write_chosen_row_spec mem storage
      s s' now out out' i old prepared observed writes run
  obtain ⟨endSeq, cursor, counter⟩ := sent_initial_count _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) row s.built rto_lower sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨row, endSeq, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, counter⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

/-- Refusal publishes the initial count from the actual send callback. -/
theorem unsent_chosen_row_initial_count {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s s' : Tcp M Bf Rn Rw Ow} {old : conn.Conn Bf Rn} {i : Usize} {now : U64}
    (present : SlotSome mem s i old) (prepared : s.prepared = .Row i)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (run : Tcp.unsent_chosen mem s now = ok s') :
    ∃ after row endSeq,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s now) old)
        s.built (effNow s now) = ok after ∧
      SlotSome mem s' i row ∧ SentCursor old s.built.plan after endSeq ∧
      row = unsentAfterSent after ∧
      row.incarnation.send_cold.iw_sent = if s.built.plan.text > 0#u64 then
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then (TcpLayerTopTimersEmitSent.scIW old s.built.plan old.send.max endSeq).iw_sent
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent
      else old.send_cold.iw_sent := by
  obtain ⟨count, counted, bound, observed⟩ := present
  obtain ⟨back, after, read, sent, _, rows, _⟩ :=
    TcpLayerTopTimersBurst.unsent_chosen_row_spec mem storage s s' now i old prepared observed run
  let row := unsentAfterSent after
  obtain ⟨endSeq, cursor, counter⟩ := sent_initial_count _ _ _ _
    (effNow s now) (rowAtClock (effNow s now) old) after s.built rto_lower sent
  obtain ⟨sameCount, readBack⟩ := storage.2.1 s.rows i old back read row
  refine ⟨after, row, endSeq, sent, ⟨count, ?_, bound, ?_⟩, cursor.before_clock, rfl, counter⟩
  · rw [rows]
    exact sameCount.trans counted
  · rw [rows, readBack]
    simp

#print axioms write_chosen_row_initial_count
#print axioms unsent_chosen_row_initial_count

/-- In timeout recovery a row whose cold mask is sound has `COLD_TX` set, so `Conn::sent`
always calls `Conn::sent_cold` for a segment with text or SYN/FIN, and the timer resend end
is `timerResentEndAfter` with the timeout flag on. -/
theorem sent_cursor_timeout {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (sound : ColdMaskSound c)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    ∃ endSeq : U64, SentCursor c built.plan c1 endSeq ∧
      (c.incarnation.congestion.recovery = .Timeout → c1.incarnation.send_cold.timer_resent_end.val =
        TcpLayerTopTimersEmitSent.timerResentEndAfter c.incarnation.send_cold c.incarnation.send.una built.plan.seq
          c.incarnation.send.max endSeq c.incarnation.send.window (built.plan.flags &&& arrive.SYN) true) := by
  obtain ⟨endSeq, cur⟩ := sent_cursor iR iM eR eM now c c1 built h
  refine ⟨endSeq, cur, fun timeout => ?_⟩
  have bit : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 := sound.1 (by simp [coldTx, timeout])
  have active : (0 < built.plan.text.val ∧ textColdTail c.incarnation.cold_mask) ∨
      (¬ 0 < built.plan.text.val ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) := by
    by_cases text : 0 < built.plan.text.val
    · exact Or.inl ⟨text, textColdTail_of_tx _ bit⟩
    · exact Or.inr ⟨text, bit⟩
  rw [cur.resent_end, ite_eq_left active]
  simp only [timeout]

/-! ### A SYN-only send: the row fields a SYN-SENT row's reads name -/

/-- `Conn::sent_cold` on a SYN without text keeps the timers, the receive side, the
zero-window probe clock (`sent_zwp` returns a SYN's row unchanged), the ECN echo and
timer hold (no CWR clear without text), the timestamp byte count and its clock (they
move only with text), and, with no previous loss end, that end. -/
private theorem sent_cold_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm endSeq now : U64)
    (syn : (pl.flags &&& arrive.SYN) ≠ 0#u8) (noText : pl.text = 0#u64)
    (noLoss : c.incarnation.send_cold.prev_loss_end = 0#u64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm endSeq now = ok c') :
    c'.incarnation.timers = c.incarnation.timers ∧
    c'.incarnation.recv = c.incarnation.recv ∧
    c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
    c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
    c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
    c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  have tail : ∀ sc : conn.SendCold,
      TcpLayerTopTimersEmitSent.sentColdTail iR iM eR eM
        { c with incarnation.send_cold := sc } pl pm endSeq now = ok c' →
      sc.ts_bytes = c.incarnation.send_cold.ts_bytes →
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at →
      sc.prev_loss_end = c.incarnation.send_cold.prev_loss_end →
      c'.incarnation.timers = c.incarnation.timers ∧
      c'.incarnation.recv = c.incarnation.recv ∧
      c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∧
      c'.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
      c'.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
      c'.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      c'.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      c'.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
    intro sc run hts hat hple
    unfold TcpLayerTopTimersEmitSent.sentColdTail at run
    obtain ⟨self1, hs1, run⟩ := bind_ok_inv run
    have hs1_eq : self1 = { c with incarnation.send_cold := sc } := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        exact (ok_inj hs1).symm.trans (by simp only [ne_eq, syn, not_false_eq_true, ↓reduceIte])
      · exact (ok_inj hs1).symm
    obtain ⟨⟨e, b⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    simp only [lift, bind_ok] at run
    obtain ⟨self2, hs2, run⟩ := bind_ok_inv run
    have hs2_eq : self2 = { self1 with incarnation.agreed := { self1.incarnation.agreed with ecn := e } } := by
      split at hs2
      · rename_i cond
        exfalso
        simp [noText, noMore] at cond
      · exact (ok_inj hs2).symm
    have keep2 : self2.incarnation.timers = c.incarnation.timers ∧
        self2.incarnation.recv = c.incarnation.recv ∧
        self2.incarnation.retrans = c.incarnation.retrans ∧
        self2.incarnation.ecn = c.incarnation.ecn ∧
        self2.incarnation.send_cold = sc := by
      subst hs2_eq
      subst hs1_eq
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨r, b1⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨timed, timedRun, timedFrame, _⟩ := TcpLayerTopTimersEmitSent.timer_resent_end_spec
      self2.incarnation.send_cold self2.incarnation.send.una pl.seq pm endSeq
      self2.incarnation.send.window (pl.flags &&& arrive.SYN) b1
    rw [timedRun, bind_ok] at run
    have t1 : timed.ts_bytes = self2.incarnation.send_cold.ts_bytes :=
      (congrArg conn.SendCold.ts_bytes timedFrame).trans rfl
    have t2 : timed.ts_bytes_at = self2.incarnation.send_cold.ts_bytes_at :=
      (congrArg conn.SendCold.ts_bytes_at timedFrame).trans rfl
    have t3 : timed.prev_loss_end = self2.incarnation.send_cold.prev_loss_end :=
      (congrArg conn.SendCold.prev_loss_end timedFrame).trans rfl
    have sc2 := keep2.2.2.2.2
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨sc1, hsc1, run⟩ := bind_ok_inv run
    have hsc1_f : sc1.ts_bytes = timed.ts_bytes ∧ sc1.ts_bytes_at = timed.ts_bytes_at ∧
        sc1.prev_loss_end = timed.prev_loss_end := by
      split at hsc1 <;> (obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl⟩)
    have ts1 : sc1.ts_bytes = c.incarnation.send_cold.ts_bytes := by
      rw [hsc1_f.1, t1, sc2, hts]
    have at1 : sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at := by
      rw [hsc1_f.2.1, t2, sc2, hat]
    have loss1 : sc1.prev_loss_end = c.incarnation.send_cold.prev_loss_end := by
      rw [hsc1_f.2.2, t3, sc2, hple]
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨i4, hi4, run⟩ := bind_ok_inv run
    have hi4_eq : i4 = sc1.prev_loss_end := by
      split at hi4
      · rename_i cond
        exfalso
        have zero : sc1.prev_loss_end = 0#u64 := loss1.trans noLoss
        simp [zero] at cond
      · exact (ok_inj hi4).symm
    obtain ⟨⟨st, b4⟩, _, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i cond
      exfalso
      simp [noText, noMore] at cond
    · obtain rfl := ok_inj run
      exact ⟨keep2.1, keep2.2.1, congrArg conn.RetransLimits.probe_since keep2.2.2.1,
        congrArg conn.EcnState.ece_owed keep2.2.2.2.1, congrArg conn.EcnState.timer_hold keep2.2.2.2.1,
        ts1, at1, hi4_eq.trans loss1⟩
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact tail _ h rfl rfl rfl
  · exact tail _ h rfl rfl rfl

/-- The text and retransmit step of a send without text keeps the delayed-ACK timer, the
receive side, the cold send fields, the ECN state and the zero-window probe clock. -/
private theorem sent_tup_noText_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.timers.ack = row.incarnation.timers.ack ∧
      (tupToConn tuple).incarnation.recv = row.incarnation.recv ∧
      (tupToConn tuple).incarnation.send_cold = row.incarnation.send_cold ∧
      (tupToConn tuple).incarnation.ecn = row.incarnation.ecn ∧
      (tupToConn tuple).incarnation.retrans.probe_since = row.incarnation.retrans.probe_since := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  simp only [noText, noMore, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
  split at run
  · rename_i armRun
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    simp only [bind_ok, uncurry_apply_pair, armRun, ↓reduceIte, decide_false,
      Bool.false_or, Bool.false_eq_true, lift] at run
    obtain ⟨⟨deadline, retrans, ecn, changed⟩, selected, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    cases marker : row.retrans.first_handoff
    all_goals
      simp only [marker, bind_ok, uncurry_apply_pair, decide_false,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, lift] at selected
      repeat' (split at selected <;> (try simp only [bind_ok, uncurry_apply_pair, lift] at selected))
      all_goals
        have eqR := (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).1
        have eqE := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).2).1
        rw [← eqR, ← eqE]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The send tail after the text step, on a SYN without text from a row with no previous
loss end: the cold send (`sent_cold_syn_fields`), the persist deadline, the idle
deadlines, the timer settle and the queue flags keep the delayed-ACK timer, the receive
side, the probe clock, the ECN echo and timer hold, the timestamp byte count and its
clock, and the previous loss end. -/
private theorem sent_after_tuple_syn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (before sent : conn.Conn B E) (plan : output.Plan) (synFin : U8)
    (prevMax endSeq now : U64) (idle timerChanged : Bool)
    (syn : (plan.flags &&& arrive.SYN) ≠ 0#u8) (noText : plan.text = 0#u64)
    (noLoss : before.incarnation.send_cold.prev_loss_end = 0#u64)
    (remainder : sentAfterTuple iR iM eR eM before plan synFin prevMax endSeq now idle timerChanged = ok sent) :
    sent.incarnation.timers.ack = before.incarnation.timers.ack ∧
    sent.incarnation.recv = before.incarnation.recv ∧
    sent.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
    sent.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
    sent.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
    sent.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
    sent.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
    sent.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end := by
  unfold sentAfterTuple at remainder
  obtain ⟨cold, coldRun, tail⟩ := bind_ok_inv remainder
  have coldKept : cold.incarnation.timers = before.incarnation.timers ∧
      cold.incarnation.recv = before.incarnation.recv ∧
      cold.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
      cold.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
      cold.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
      cold.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
      cold.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
      cold.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end := by
    have noChange (kept : ok before = ok cold) :
        cold.incarnation.timers = before.incarnation.timers ∧
        cold.incarnation.recv = before.incarnation.recv ∧
        cold.incarnation.retrans.probe_since = before.incarnation.retrans.probe_since ∧
        cold.incarnation.ecn.ece_owed = before.incarnation.ecn.ece_owed ∧
        cold.incarnation.ecn.timer_hold = before.incarnation.ecn.timer_hold ∧
        cold.incarnation.send_cold.ts_bytes = before.incarnation.send_cold.ts_bytes ∧
        cold.incarnation.send_cold.ts_bytes_at = before.incarnation.send_cold.ts_bytes_at ∧
        cold.incarnation.send_cold.prev_loss_end = before.incarnation.send_cold.prev_loss_end := by
      obtain rfl := ok_inj kept
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [noText, ↓reduceIte] at coldRun
    split at coldRun
    · split at coldRun
      · exact sent_cold_syn_fields iR iM eR eM before cold plan prevMax endSeq now syn noText
          noLoss coldRun
      · exact noChange coldRun
    · exact noChange coldRun
  obtain ⟨unsent, _, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨persist, tc2⟩, _, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  obtain ⟨self6, idleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨self7, settleRun, tail⟩ := bind_ok_inv tail
  obtain ⟨⟨self8, more⟩, queuedRun, tail⟩ := bind_ok_inv tail
  simp only [uncurry_apply_pair] at tail
  have tailShape := sent_tail_shape self6 self7 self8 sent tc2 more unsent settleRun queuedRun tail
  let beforeIdle := { cold with incarnation.timers.persist := persist }
  have idleRun' : (if idle then alive.Conn.arm_idle iR iM eR eM beforeIdle else ok beforeIdle) = ok self6 := idleRun
  have idleKept : self6.incarnation.timers.ack = cold.incarnation.timers.ack ∧
      self6.incarnation.recv = cold.incarnation.recv ∧
      self6.incarnation.retrans = cold.incarnation.retrans ∧
      self6.incarnation.ecn = cold.incarnation.ecn ∧
      self6.incarnation.send_cold = cold.incarnation.send_cold := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at idleRun'
      obtain rfl := ok_inj idleRun'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at idleRun'
      obtain ⟨_, _, _, _, executed, _⟩ :=
        TcpLayerTopHandshakeConnSpecs.arm_idle_spec iR iM eR eM beforeIdle
      rw [idleRun'] at executed
      obtain rfl := ok_inj executed
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s76 : self7.incarnation.recv = self6.incarnation.recv ∧
      self7.incarnation.retrans = self6.incarnation.retrans ∧
      self7.incarnation.ecn = self6.incarnation.ecn ∧
      self7.incarnation.send_cold = self6.incarnation.send_cold :=
    ⟨(congrArg (fun x : conn.Conn B E => x.incarnation.recv) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.retrans) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.ecn) tailShape.2.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.send_cold) tailShape.2.1).trans rfl⟩
  have s7 : sent.incarnation.timers.ack = self7.incarnation.timers.ack ∧
      sent.incarnation.recv = self7.incarnation.recv ∧
      sent.incarnation.retrans = self7.incarnation.retrans ∧
      sent.incarnation.ecn = self7.incarnation.ecn ∧
      sent.incarnation.send_cold = self7.incarnation.send_cold :=
    ⟨(congrArg (fun x : conn.Conn B E => x.incarnation.timers.ack) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.recv) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.retrans) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.ecn) tailShape.1).trans rfl,
      (congrArg (fun x : conn.Conn B E => x.incarnation.send_cold) tailShape.1).trans rfl⟩
  have ecn6 : sent.incarnation.ecn = cold.incarnation.ecn :=
    s7.2.2.2.1.trans (s76.2.2.1.trans idleKept.2.2.2.1)
  have cold6 : sent.incarnation.send_cold = cold.incarnation.send_cold :=
    s7.2.2.2.2.trans (s76.2.2.2.trans idleKept.2.2.2.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact s7.1.trans (tailShape.2.2.2.2.2.trans (idleKept.1.trans
      (congrArg conn.Timers.ack coldKept.1)))
  · exact s7.2.1.trans (s76.1.trans (idleKept.2.1.trans coldKept.2.1))
  · exact (congrArg conn.RetransLimits.probe_since
      (s7.2.2.1.trans (s76.2.1.trans idleKept.2.2.1))).trans coldKept.2.2.1
  · exact (congrArg conn.EcnState.ece_owed ecn6).trans coldKept.2.2.2.1
  · exact (congrArg conn.EcnState.timer_hold ecn6).trans coldKept.2.2.2.2.1
  · exact (congrArg conn.SendCold.ts_bytes cold6).trans coldKept.2.2.2.2.2.1
  · exact (congrArg conn.SendCold.ts_bytes_at cold6).trans coldKept.2.2.2.2.2.2.1
  · exact (congrArg conn.SendCold.prev_loss_end cold6).trans coldKept.2.2.2.2.2.2.2

/-- **A SYN-only send** (`layers/tcp/src/output.rs`, `Conn::sent`). On a plan with a SYN,
no ACK and no text, from a row with no previous loss end, `output.Conn.sent` keeps the
delayed-ACK timer, the unacknowledged count, RCV.WND's edge, the timestamp byte count
and its clock, the previous loss end, the ECN echo and timer hold, and the zero-window
probe clock: only an ACK-carrying send clears the delayed ACK and the unacknowledged
count and offers a window, only text moves the timestamp bytes, the loss end moves only
from a nonzero one, the ECN state moves only with text, and `sent_zwp` returns a SYN's
row unchanged. -/
theorem sent_synOnly_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (syn : (built.plan.flags &&& arrive.SYN) ≠ 0#u8)
    (noAck : (built.plan.flags &&& arrive.ACK) = 0#u8)
    (noText : built.plan.text = 0#u64)
    (noLoss : c.incarnation.send_cold.prev_loss_end = 0#u64)
    (run : output.Conn.sent iR iM eR eM c built now = ok c1) :
    c1.incarnation.timers.ack = c.incarnation.timers.ack ∧
    c1.incarnation.recv.unacknowledged = c.incarnation.recv.unacknowledged ∧
    c1.incarnation.recv.edge = c.incarnation.recv.edge ∧
    c1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
    c1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
    c1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
    c1.incarnation.ecn.ece_owed = c.incarnation.ecn.ece_owed ∧
    c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold ∧
    c1.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since := by
  apply sent_walk_prefix iR iM eR eM now c c1 built run
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tuple
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame cursor _idle _probe _idleFields
    _newState _reopen _established _finState _end _occupied _next _max _acked unacked tupleRun remainder
  obtain ⟨_, ack5, recv5⟩ := unacked noAck
  have cold5 : self5.incarnation.send_cold = self1.incarnation.send_cold := by
    rw [shape5, shape4, shape3, shape2]
  have ecn5 : self5.incarnation.ecn = c.incarnation.ecn := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have retrans5 : self5.incarnation.retrans = c.incarnation.retrans := by
    rw [shape5, shape4, shape3, shape2, shape1]
  obtain ⟨tAck, tRecv, tCold, tEcn, tProbe⟩ := sent_tup_noText_fields iR iM eR eM self5 built.plan
    end1 c.incarnation.send.max now tc1 tuple noText tupleRun
  have tupCold := tCold.trans cold5
  have loss0 : (tupToConn tuple).incarnation.send_cold.prev_loss_end = 0#u64 :=
    (congrArg conn.SendCold.prev_loss_end tupCold).trans (cursor.2.2.2.2.2.trans noLoss)
  obtain ⟨fAck, fRecv, fProbe, fEce, fHold, fTs, fAt, fLoss⟩ := sent_after_tuple_syn_fields iR iM eR eM
    (tupToConn tuple) c1 built.plan _ _ _ _ _ _ syn noText loss0 remainder
  have recvAll := fRecv.trans (tRecv.trans recv5)
  have ecnAll := tEcn.trans ecn5
  exact ⟨fAck.trans (tAck.trans ack5),
    congrArg conn.Receiving.unacknowledged recvAll,
    congrArg conn.Receiving.edge recvAll,
    fTs.trans ((congrArg conn.SendCold.ts_bytes tupCold).trans cursor.2.2.2.1),
    fAt.trans ((congrArg conn.SendCold.ts_bytes_at tupCold).trans cursor.2.2.2.2.1),
    fLoss.trans ((congrArg conn.SendCold.prev_loss_end tupCold).trans cursor.2.2.2.2.2),
    fEce.trans (congrArg conn.EcnState.ece_owed ecnAll),
    fHold.trans (congrArg conn.EcnState.timer_hold ecnAll),
    fProbe.trans (tProbe.trans (congrArg conn.RetransLimits.probe_since retrans5))⟩

#print axioms plan_gives_facts
#print axioms plan_gives_cursor
#print axioms sent_burst_lt
#print axioms sent_cursor
#print axioms write_chosen_row_retransmit_armed
#print axioms unsent_chosen_row_retransmit_armed
#print axioms sent_retransmit_timer
#print axioms sent_retransmit_armed
#print axioms sent_cursor_timeout
#print axioms sent_synOnly_fields

end TcpLayerTopTimersBurstSent

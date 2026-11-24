import TcpLayerTopTimersBurstRows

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
    rto.val = min c.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have hrv : r.val = c.rtt.rto.val := by
    have hsp := RttProofs.tcp_rto_spec c.rtt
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
    c.send.iss.val ≤ pl.seq.val ∨
    (pl.seq.val + 1 = c.send.next.val ∧ pl.text = 0#u64 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧
      c.keep_alive_owed = conn.KeepAlive.Owed ∧ c.send.max = c.send.una)
  progress :
    let syn := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0
    let fin := if ((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0
    let endPos := pl.seq.val + pl.text.val + syn + fin
    (c.send.next.val < endPos) ∨
    (c.resend = conn.Resend.First) ∨
    (c.resend = conn.Resend.Lost ∧ c.send_cold.rxt.val < pl.seq.val + pl.text.val ∧
      pl.seq.val + pl.text.val ≤ c.send.max.val) ∨
    (c.keep_alive_owed = conn.KeepAlive.Owed ∧ pl.seq.val < c.send.next.val ∧
      pl.text = 0#u64 ∧ (pl.flags &&& arrive.FIN) = 0#u8 ∧
      (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 ∧ c.send.max = c.send.una) ∨
    (c.ack_owed = true ∧ (pl.flags &&& arrive.ACK) ≠ 0#u8 ∧ pl.text = 0#u64)

private theorem plan_ack_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_max : c.send.iss.val ≤ c.send.max.val)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan_ack at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj (ok_inj h)
    have hao : c.ack_owed = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
    exact ⟨Or.inl hiss_max, Or.inr (Or.inr (Or.inr (Or.inr ⟨hao, by dsimp only; unfold arrive.ACK; decide, rfl⟩)))⟩
  · cases (ok_inj h)

private theorem plan_syn_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (pl : output.Plan)
    (hiss_max : c.send.iss.val ≤ c.send.max.val)
    (hsyn_bit : (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true)
    (h : output.Conn.plan_syn iR iM eR eM c flags = ok (some pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan_syn at h
  split at h
  · rename_i heq
    obtain rfl := Option.some.inj (ok_inj h)
    have hni : c.send.next.val = c.send.iss.val := congrArg UScalar.val heq
    refine ⟨Or.inl (by dsimp only; exact le_refl _), Or.inl ?_⟩
    dsimp only; rw [hsyn_bit]; simp only [↓reduceIte]
    have h0 : (0#u64).val = 0 := rfl
    rw [h0]; split <;> omega
  · exact plan_ack_facts iR iM eR eM c pl hiss_max h

private theorem plan_ecn_hold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (huna_next : c.send.iss.val ≤ c.send.next.val)
    (hnext_max : c.send.next.val ≤ c.send.max.val)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨i, _, h⟩ := bind_ok_inv h
    obtain ⟨fits, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    split at h
    · rename_i hf
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      have hfv : 0 < fits.val := hf
      exact ⟨Or.inl huna_next, Or.inl (by dsimp only; omega)⟩
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact ⟨Or.inl huna_next, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; omega)⟩
  · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
    have hb1_iff : b1 = true ↔ c.keep_alive_owed = conn.KeepAlive.Owed := by
      cases hka : c.keep_alive_owed <;> rw [hka] at hb1 <;> obtain rfl := ok_inj hb1 <;> simp
    split at h
    · rename_i hka
      have hka' : c.keep_alive_owed = conn.KeepAlive.Owed ∧ c.send.max = c.send.una := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
        exact ⟨hb1_iff.1 hka.1, hka.2⟩
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.send.next 1#u64 i1 hi1
      have h1v : (1#u64).val = 1 := rfl
      rw [h1v] at h1le hi1v
      refine ⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
          ack_bits_syn_fin, hka'.2⟩)))⟩
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact plan_ack_facts iR iM eR eM c p (by omega) ho

private theorem plan_new_cold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (huna_next : c.send.iss.val ≤ c.send.next.val)
    (hnext_max : c.send.next.val ≤ c.send.max.val)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan_new_cold at h
  split at h
  · exact plan_ecn_hold_facts iR iM eR eM c u pl huna_next hnext_max h
  · obtain ⟨mss, _, h⟩ := bind_ok_inv h
    obtain ⟨text, _, h⟩ := bind_ok_inv h
    obtain ⟨fin, _, h⟩ := bind_ok_inv h
    split at h
    · rename_i htf
      obtain ⟨flags, hfl, h⟩ := bind_ok_inv h
      cases fin with
      | true =>
        simp only [↓reduceIte, lift, bind_ok] at h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
          split at hfl <;> (obtain rfl := ok_inj hfl; simp only [arrive.SYN, arrive.ACK, arrive.PSH, arrive.FIN]; decide)
        refine ⟨Or.inl huna_next, Or.inl ?_⟩
        dsimp only; rw [hfb]; simp; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have ht_pos : 0 < text.val := by
          simp only [Bool.or_false, decide_eq_true_eq] at htf; exact htf
        exact ⟨Or.inl huna_next, Or.inl (by dsimp only; omega)⟩
    · obtain ⟨b, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨fits, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h
        · rename_i hf; obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have : 0 < fits.val := hf; exact ⟨Or.inl huna_next, Or.inl (by dsimp only; omega)⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact ⟨Or.inl huna_next, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; omega)⟩
      · obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        have hb1_iff : b1 = true ↔ c.keep_alive_owed = conn.KeepAlive.Owed := by
          cases hka : c.keep_alive_owed <;> rw [hka] at hb1 <;> obtain rfl := ok_inj hb1 <;> simp
        split at h
        · rename_i hka
          have hka' : c.keep_alive_owed = conn.KeepAlive.Owed ∧ c.send.max = c.send.una := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
            exact ⟨hb1_iff.1 hka.1, hka.2⟩
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.send.next 1#u64 i1 hi1
          have h1v : (1#u64).val = 1 := rfl
          rw [h1v] at h1le hi1v
          refine ⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
              ack_bits_syn_fin, hka'.2⟩)))⟩
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : u > 0#u64 <;> simp [hu] at h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact plan_ack_facts iR iM eR eM c p (by omega) ho

private theorem plan_new_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (huna_next : c.send.iss.val ≤ c.send.next.val)
    (hnext_max : c.send.next.val ≤ c.send.max.val)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  have hbody : ∀ c' : conn.Conn B E, c' = c →
      (do
        let i ← lift (c'.cold_mask &&& conn.COLD_TX)
        if i != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c' u
        else do
          let (a, text) ← if u > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c'.agreed.send_mss
              ok (c'.agreed, text1)
            else ok (c'.agreed, 0#u64)
          let fin ← output.Conn.fin_goes iR iM eR eM { c' with agreed := a } text u
          if (text > 0#u64) || fin then do
            let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
            if fin then do
              let flags1 ← lift (flags ||| arrive.FIN)
              ok (output.Planned.Segment { seq := c'.send.next, text, flags := flags1 })
            else ok (output.Planned.Segment { seq := c'.send.next, text, flags })
          else do
            let b2 ← seq.reached c'.timers.persist c'.now
            if b2 && (u > 0#u64) then do
              let fits ← output.Conn.fits iR iM eR eM { c' with agreed := a } u a.send_mss
              let i1 ← lift (arrive.ACK ||| arrive.PSH)
              if fits > 0#u64 then ok (output.Planned.Segment { seq := c'.send.next, text := fits, flags := i1 })
              else ok (output.Planned.Segment { seq := c'.send.next, text := 1#u64, flags := i1 })
            else do
              let b3 ← match c'.keep_alive_owed with | .No => ok false | .Owed => ok true
              if b3 && (c'.send.max = c'.send.una) then do
                let i1 ← c'.send.next - 1#u64
                ok (output.Planned.Segment { seq := i1, text := 0#u64, flags := arrive.ACK })
              else do
                let o ← output.Conn.plan_ack iR iM eR eM { c' with agreed := a }
                match o with
                | none => if u > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
                | some p => ok (output.Planned.Segment p)) = ok (.Segment pl) →
      PlanFacts c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact plan_new_cold_facts iR iM eR eM c u pl huna_next hnext_max hb
    · obtain ⟨⟨a, text⟩, ha, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have ha_eq : a = c.agreed := by
        split at ha
        · obtain ⟨_, _, ha⟩ := bind_ok_inv ha; exact (Prod.mk.inj (ok_inj ha)).1.symm
        · exact (Prod.mk.inj (ok_inj ha)).1.symm
      obtain ⟨fin, _, hb⟩ := bind_ok_inv hb
      split at hb
      · rename_i htf
        obtain ⟨flags, hfl, hb⟩ := bind_ok_inv hb
        cases fin with
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at hb
          obtain rfl := output.Planned.Segment.inj (ok_inj hb)
          have hfb : ((((flags ||| arrive.FIN) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
            split at hfl <;> (obtain rfl := ok_inj hfl; simp only [arrive.SYN, arrive.ACK, arrive.PSH, arrive.FIN]; decide)
          refine ⟨Or.inl huna_next, Or.inl ?_⟩
          dsimp only; rw [hfb]; simp; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          obtain rfl := output.Planned.Segment.inj (ok_inj hb)
          have ht_pos : 0 < text.val := by
            rcases Bool.or_eq_true_iff.mp htf with h1 | h2
            · exact of_decide_eq_true h1
            · cases h2
          exact ⟨Or.inl huna_next, Or.inl (by dsimp only; omega)⟩
      · obtain ⟨b2, _, hb⟩ := bind_ok_inv hb
        split at hb
        · obtain ⟨fits, _, hb⟩ := bind_ok_inv hb
          split at hb
          · rename_i hf; obtain rfl := output.Planned.Segment.inj (ok_inj hb)
            have : 0 < fits.val := hf; exact ⟨Or.inl huna_next, Or.inl (by dsimp only; omega)⟩
          · obtain rfl := output.Planned.Segment.inj (ok_inj hb)
            exact ⟨Or.inl huna_next, Or.inl (by dsimp only; have : (1#u64).val = 1 := rfl; omega)⟩
        · obtain ⟨b3, hb3, hb⟩ := bind_ok_inv hb
          have hb3_iff : b3 = true ↔ c.keep_alive_owed = conn.KeepAlive.Owed := by
            cases hka : c.keep_alive_owed <;> rw [hka] at hb3 <;> obtain rfl := ok_inj hb3 <;> simp
          split at hb
          · rename_i hka
            have hka' : c.keep_alive_owed = conn.KeepAlive.Owed ∧ c.send.max = c.send.una := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hka
              exact ⟨hb3_iff.1 hka.1, hka.2⟩
            obtain ⟨i1, hi1, hb⟩ := bind_ok_inv hb
            obtain rfl := output.Planned.Segment.inj (ok_inj hb)
            obtain ⟨h1le, hi1v⟩ := sub_ok_val64 c.send.next 1#u64 i1 hi1
            have h1v : (1#u64).val = 1 := rfl
            rw [h1v] at h1le hi1v
            refine ⟨Or.inr ⟨by dsimp only; omega, rfl, ack_bits_syn_fin, hka'.1, hka'.2⟩,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨hka'.1, by dsimp only; omega, rfl, by dsimp only; unfold arrive.ACK arrive.FIN; decide,
                ack_bits_syn_fin, hka'.2⟩)))⟩
          · obtain ⟨o, ho, hb⟩ := bind_ok_inv hb
            cases o with
            | none => by_cases hu : u > 0#u64 <;> simp [hu] at hb
            | some p =>
              obtain rfl := output.Planned.Segment.inj (ok_inj hb)
              have ho' : output.Conn.plan_ack iR iM eR eM c = ok (some p) := by
                have : { c with agreed := a } = c := by rw [ha_eq]
                rwa [this] at ho
              exact plan_ack_facts iR iM eR eM c p (by omega) ho'
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.send.fin := by
      cases hf : c.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.keep_alive_owed := by
      cases ho : c.keep_alive_owed <;> rw [ho] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
    have hc_eq : { c with keep_alive_owed := owed, send := { c.send with fin := f } } = c := by
      rw [ho_eq, hf_eq]
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [hc_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact plan_ack_facts iR iM eR eM c p (by omega) ho
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

theorem plan_gives_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.state → c.send.iss.val ≤ c.send.una.val)
    (hiss_next : HasFourTuple c.state → c.send.iss.val ≤ c.send.next.val)
    (huna_next : HasFourTuple c.state → c.state ≠ .SynSent ∧ c.state ≠ .SynReceived → c.send.una.val ≤ c.send.next.val)
    (hnext_max : HasFourTuple c.state → c.send.next.val ≤ c.send.max.val)
    (huna_max : HasFourTuple c.state → c.send.una.val ≤ c.send.max.val)
    (hlost : HasFourTuple c.state → c.state ≠ .SynSent ∧ c.state ≠ .SynReceived → c.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl := by
  unfold output.Conn.plan at h
  cases hst : c.state <;> simp only [hst] at h
  · -- Closed
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- Listen
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- SynSent
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact plan_syn_facts iR iM eR eM c arrive.SYN p (le_trans (hiss hft) (huna_max hft))
        (by unfold arrive.SYN arrive.FIN; decide) ho
  · -- SynReceived
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (le_trans (hiss hft) (huna_max hft))
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c.send.fin := by
        cases hf : c.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      have hc_eq : { c with send := { c.send with fin := f } } = c := by rw [hf_eq]
      split at h
      · split at h
        · split at h
          · cases (ok_inj h)
          · simp only [lift, bind_ok] at h
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            refine ⟨Or.inl (hiss_next hft), Or.inl ?_⟩
            dsimp only
            have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
              unfold arrive.SYN arrive.ACK arrive.FIN; decide
            rw [this]; simp
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact plan_ack_facts iR iM eR eM c p (le_trans (hiss hft) (huna_max hft)) ho
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact plan_ack_facts iR iM eR eM c p (le_trans (hiss hft) (huna_max hft)) ho
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    have hns : c.state ≠ .SynSent ∧ c.state ≠ .SynReceived := by
      rw [hst]; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    have hiss_nx : c.send.iss.val ≤ c.send.next.val := hiss_next hft
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (le_trans (hiss hft) (huna_max hft))
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.resend := by
        cases hr : c.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with resend := r_res } = c := by rw [hr_eq]
      cases hres : c.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact plan_new_facts iR iM eR eM c pl hiss_nx (hnext_max hft) h
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact plan_new_facts iR iM eR eM c pl hiss_nx (hnext_max hft) h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [Bool.false_eq_true, ↓reduceIte] at hop
          have hc2 : { c with resend := conn.Resend.First } = c := by cases c; simp_all
          rw [hc2] at hop
          obtain ⟨p', hp, hop⟩ := bind_ok_inv hop
          obtain rfl := Option.some.inj (ok_inj hop)
          have hok := TcpLayerSegmentOut.plan_first_ok iR iM eR eM c p' hp
          exact ⟨Or.inl (le_trans (hiss hft) hok.1), Or.inr (Or.inl hres)⟩
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact plan_new_facts iR iM eR eM c pl hiss_nx (hnext_max hft) h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          obtain ⟨lw, hap, hle_max⟩ := hlost hft hns hres
          have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c p hop hap hle_max
          have hrxt_lt : c.send_cold.rxt.val < p.seq.val + p.text.val := by
            unfold output.Conn.plan_lost at hop
            obtain ⟨frm, hfrm, hop⟩ := bind_ok_inv hop
            have hfrm_v := max64_val c.send.una c.send_cold.rxt frm hfrm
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
              obtain ⟨text, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              split at hop
              · cases ok_inj hop
              · rename_i hpos_txt
                obtain ⟨p1, hp1, hop⟩ := bind_ok_inv hop
                obtain rfl := Option.some.inj (ok_inj hop)
                have hpa := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p1 hp1
                have hfb := TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole
                have ht_pos : 0 < text.val := by
                  have hne : text ≠ 0#u64 := fun h0 => hpos_txt (by simp [h0])
                  by_contra hle; apply hne; apply UScalar.eq_of_val_eq; omega
                rw [hpa.1, hpa.2.1]; omega
          exact ⟨Or.inl (le_trans (hiss hft) hpl.1), Or.inr (Or.inr (Or.inl ⟨hres, hrxt_lt, le_of_lt hpl.2.1⟩))⟩)
  · -- TimeWait
    have hft : HasFourTuple c.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact plan_ack_facts iR iM eR eM c p (le_trans (hiss hft) (huna_max hft)) ho

/-! ## 2. `output.Conn.sent` strictly decreases `rowBurstLt` -/

private theorem after_fin_sent_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : output.Conn.after_fin_sent iR iM eR eM c = ok c') :
    c' = { c with state := c'.state } ∧
    (c'.state = c.state ∨
     (c.state = .SynReceived ∧ c'.state = .FinWait1) ∨
     (c.state = .Established ∧ c'.state = .FinWait1) ∨
     (c.state = .CloseWait ∧ c'.state = .LastAck)) := by
  unfold output.Conn.after_fin_sent at h
  cases hst : c.state <;> rw [hst] at h <;> obtain rfl := ok_inj h <;>
    exact ⟨by cases c; simp_all, by simp [hst]⟩

private theorem sent_karn_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (sq en pm now : U64)
    (h : output.Conn.sent_karn iR iM eR eM c sq en pm now = ok c') :
    c' = { c with karn := c'.karn } := by
  unfold output.Conn.sent_karn at h
  split at h
  · obtain rfl := ok_inj h; rfl
  · obtain ⟨⟨s, b⟩, hsb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs_eq : s = c.agreed.stamps := by
      cases hs : c.agreed.stamps <;> rw [hs] at hsb <;> exact (Prod.mk.inj (ok_inj hsb)).1.symm
    split at h <;> (obtain rfl := ok_inj h; rw [hs_eq])

private theorem sent_cold_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (pl : output.Plan) (pm : U64)
    (h : output.Conn.sent_cold iR iM eR eM c pl pm = ok c') :
    c' = { c with cold_mask := c'.cold_mask, ecn := c'.ecn } ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold output.Conn.sent_cold at h
  obtain ⟨⟨e, b⟩, heb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have he_eq : e = c.agreed.ecn := by
    cases he : c.agreed.ecn <;> rw [he] at heb <;> exact (Prod.mk.inj (ok_inj heb)).1.symm
  simp only [lift, bind_ok] at h
  split at h
  · obtain ⟨hm, hcm⟩ := refresh_cold_mask_spec iR iM eR eM _ c' h
    exact ⟨by rw [hm, he_eq], hcm⟩
  · obtain rfl := ok_inj h; exact ⟨by rw [he_eq], rfl⟩

private theorem sent_idle_restart_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (idle rto : U64)
    (h : output.Conn.sent_idle_restart iR iM eR eM c idle rto = ok c') :
    c' = { c with congestion := c'.congestion, cc := c'.cc } := by
  unfold output.Conn.sent_idle_restart at h
  cases ha : c.cc.algorithm <;> rw [ha] at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain rfl := ok_inj h; rfl
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h; obtain rfl := ok_inj h; rfl

private theorem offer_window_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.offer_window iR iM eR eM c = ok c') :
    c' = { c with recv := c'.recv } := by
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
    c' = { c with recv := c'.recv } := by
  unfold arrive.Conn.offered at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h; rfl

theorem sent_burst_lt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (hnext_lt : c.send.next.val < seq.LIMIT.val)
    (hmax_lt : c.send.max.val < seq.LIMIT.val)
    (hiss_una : c.send.iss.val ≤ c.send.una.val)
    (hiss_next : c.send.iss.val ≤ c.send.next.val)
    (hnext_max : c.send.next.val ≤ c.send.max.val)
    (hrto : 1000 ≤ c.rtt.rto.val)
    (hka_ms : c.keep_alive_ms = seq.FAR ∨ 1 ≤ c.keep_alive_ms.val)
    (hut_ms : c.user_timeout_ms = seq.FAR ∨ 1 ≤ c.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (hpf : PlanFacts c built.plan)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) :
    rowBurstLt now c c1 := by
  unfold output.Conn.sent at h
  -- Step 1: `resent`
  obtain ⟨⟨r0, b0⟩, hrb0, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr0_eq : r0 = c.resend := by
    cases hr : c.resend <;> rw [hr] at hrb0 <;> exact (Prod.mk.inj (ok_inj hrb0)).1.symm
  have hb0_iff : b0 = true ↔ c.resend = conn.Resend.No := by
    cases hr : c.resend <;> rw [hr] at hrb0 <;> have := (Prod.mk.inj (ok_inj hrb0)).2 <;> simp [← this]
  obtain ⟨⟨self1, plan⟩, hs1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs1_facts : plan = built.plan ∧
      self1 = { c with resend := self1.resend, congestion := self1.congestion, send_cold := self1.send_cold } ∧
      (c.resend = .No → self1.resend = .No) ∧
      (c.resend = .First → self1.resend = .No) ∧
      (c.resend = .Lost →
        self1.resend = .No ∨
        (self1.resend = .Lost ∧
          (c.send_cold.rxt.val < built.plan.seq.val + built.plan.text.val →
            self1.send_cold.rxt.val = built.plan.seq.val + built.plan.text.val))) := by
    cases b0 with
    | true =>
      have hno : c.resend = .No := hb0_iff.1 rfl
      simp only [↓reduceIte] at hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      exact ⟨rfl, by rw [hr0_eq], fun _ => hr0_eq.trans hno,
        (fun hf => by rw [hno] at hf; cases hf), (fun hl => by rw [hno] at hl; cases hl)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨self2, hres, hs1⟩ := bind_ok_inv hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      have hc_eq : { c with resend := r0 } = c := by rw [hr0_eq]
      rw [hc_eq] at hres
      unfold output.Conn.resent at hres
      split at hres
      · obtain rfl := ok_inj hres
        exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => Or.inl rfl⟩
      · obtain ⟨i_end, hi_end, hres⟩ := bind_ok_inv hres
        have hi_endv := add_ok_val64 built.plan.seq built.plan.text i_end hi_end
        obtain ⟨⟨_, _⟩, _, hres⟩ := bind_ok_inv hres; simp only [uncurry_apply_pair] at hres
        obtain ⟨_, _, hres⟩ := bind_ok_inv hres
        cases hc_res : c.resend with
        | No => exact absurd (hb0_iff.2 hc_res) (by decide)
        | First =>
          simp only [hc_res, bind_ok, ↓reduceIte] at hres
          obtain rfl := ok_inj hres
          exact ⟨rfl, rfl, (fun hc => by cases hc), (fun _ => rfl),
            (fun hc => by cases hc)⟩
        | Lost =>
          simp only [hc_res, bind_ok, Bool.false_eq_true, ↓reduceIte] at hres
          obtain ⟨_, _, hres⟩ := bind_ok_inv hres
          split at hres
          · obtain rfl := ok_inj hres
            exact ⟨rfl, rfl, (fun hc => by cases hc),
              (fun hc => by cases hc), (fun _ => Or.inl rfl)⟩
          · obtain rfl := ok_inj hres
            exact ⟨rfl, rfl, (fun hc => by cases hc),
              (fun hc => by cases hc), (fun _ => Or.inr ⟨rfl, fun _ => hi_endv⟩)⟩
  obtain ⟨rfl, hs1_eq, hs1_no, hs1_first, hs1_lost⟩ := hs1_facts
  -- Step 2: `idle_on` + `idle_sent`
  simp only [lift, bind_ok] at h
  obtain ⟨idle, hidle_on, h⟩ := bind_ok_inv h
  have hidle_iff : idle = true ↔ c.idle = conn.Idle.On := by
    unfold alive.Conn.idle_on at hidle_on
    rw [hs1_eq] at hidle_on
    cases hi : c.idle <;> rw [hi] at hidle_on <;> obtain rfl := ok_inj hidle_on <;> simp
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  set syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hs2_facts : self2 = { self1 with
        keep_alive_owed := self2.keep_alive_owed, probes_unanswered := self2.probes_unanswered,
        probe_answered := self2.probe_answered, keep_alive_from := self2.keep_alive_from,
        outstanding_since := self2.outstanding_since } ∧
      (self2.probe_answered = c.probe_answered ∨
       (c.probe_answered = conn.Answered.Yes ∧ self2.probe_answered = conn.Answered.No)) ∧
      (self2.keep_alive_owed = c.keep_alive_owed ∨
       (c.keep_alive_owed = conn.KeepAlive.Owed ∧ self2.keep_alive_owed = conn.KeepAlive.No)) ∧
      (c.idle = .On →
        (((built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
          self2.keep_alive_owed = .No ∧ self2.keep_alive_from = now ∧ 0 < self2.probes_unanswered.val) ∧
         (¬ (built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) →
          self2.keep_alive_owed = c.keep_alive_owed ∧ self2.keep_alive_from = c.keep_alive_from ∧
          self2.probes_unanswered = c.probes_unanswered)) ∧
        (((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) → self2.outstanding_since = now) ∧
        (¬ ((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) →
          self2.outstanding_since = c.outstanding_since)) := by
    cases idle with
    | false =>
      have hoff : c.idle ≠ .On := fun hon => by have := hidle_iff.2 hon; cases this
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain rfl := ok_inj hs2
      exact ⟨rfl, Or.inl (by rw [hs1_eq]), Or.inl (by rw [hs1_eq]), fun hon => absurd hon hoff⟩
    | true =>
      have hon : c.idle = .On := hidle_iff.1 rfl
      simp only [↓reduceIte] at hs2
      unfold alive.Conn.idle_sent at hs2
      simp only [lift, bind_ok] at hs2
      obtain ⟨⟨ka, pr, kaf⟩, hka_step, hs2⟩ := bind_ok_inv hs2; simp only [uncurry_apply_pair] at hs2
      obtain ⟨os, hos_step, hs2⟩ := bind_ok_inv hs2
      have hka_iff : (ka = conn.KeepAlive.No ∧ kaf = now ∧ 0 < pr.val ∧
          built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8) ∨
          (ka = c.keep_alive_owed ∧ kaf = c.keep_alive_from ∧ pr = c.probes_unanswered ∧
          ¬ (built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8)) := by
        rw [hs1_eq] at hka_step
        split at hka_step
        · rename_i hc
          simp only [lift, bind_ok] at hka_step
          rcases Prod.mk.inj (ok_inj hka_step) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          have hc' : built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧
              (built.plan.flags &&& arrive.FIN) = 0#u8 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
          have hpr_pos : 0 < (core.num.U8.saturating_add c.probes_unanswered 1#u8).val := by
            rw [core.num.U8.saturating_add_val_eq]
            have : (1#u8 : U8).val = 1 := rfl
            have : U8.max = 255 := by decide
            omega
          exact Or.inl ⟨rfl, rfl, hpr_pos, hc'.1, hc'.2.1, hc'.2.2⟩
        · rename_i hnc
          rcases Prod.mk.inj (ok_inj hka_step) with ⟨rfl, hrest⟩
          rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
          refine Or.inr ⟨rfl, rfl, rfl, fun ⟨h1, h2, h3⟩ => hnc ?_⟩
          simp [h1, h2, h3]
      have hos_iff : (((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) → os = now) ∧
          (¬ ((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) → os = c.outstanding_since) := by
        rw [hs1_eq] at hos_step
        split at hos_step
        · rename_i hc; obtain rfl := ok_inj hos_step
          have hc' : (0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
            exact ⟨hc.1, hc.2⟩
          exact ⟨fun _ => rfl, fun hnc => absurd hc' hnc⟩
        · rename_i hnc; obtain rfl := ok_inj hos_step
          have hnc' : ¬ ((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) := by
            rintro ⟨h1, h2⟩; apply hnc
            simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨h1, h2⟩
          exact ⟨fun hc => absurd hc hnc', fun _ => rfl⟩
      have hka_disj : ka = c.keep_alive_owed ∨ (c.keep_alive_owed = .Owed ∧ ka = .No) := by
        rcases hka_iff with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · cases h1 : c.keep_alive_owed
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl rfl
      split at hs2
      · obtain rfl := ok_inj hs2
        refine ⟨rfl, ?_, hka_disj, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, hos_iff⟩⟩
        · cases hp : c.probe_answered
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases hka_iff with ⟨h1, h2, h3, _⟩ | ⟨_, _, _, hno⟩
          · exact ⟨h1, h2, h3⟩
          · exact absurd hc hno
        · rcases hka_iff with ⟨_, _, _, h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩
          · exact absurd ⟨h1, h2, h3⟩ hnc
          · exact ⟨h1, h2, h3⟩
      · obtain rfl := ok_inj hs2
        refine ⟨rfl, Or.inl (by rw [hs1_eq]), hka_disj, fun _ => ⟨⟨fun hc => ?_, fun hnc => ?_⟩, hos_iff⟩⟩
        · rcases hka_iff with ⟨h1, h2, h3, _⟩ | ⟨_, _, _, hno⟩
          · exact ⟨h1, h2, h3⟩
          · exact absurd hc hno
        · rcases hka_iff with ⟨_, _, _, h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩
          · exact absurd ⟨h1, h2, h3⟩ hnc
          · exact ⟨h1, h2, h3⟩
  obtain ⟨hs2_eq, hs2_pa, hs2_ka, hs2_idle⟩ := hs2_facts
  -- Step 3: `end` + `after_fin_sent`
  obtain ⟨⟨self3, end1⟩, hs3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs3_facts : self3 = { self2 with state := self3.state, send := { self2.send with fin := self3.send.fin } } ∧
      (self3.state = c.state ∨
       (c.state = .SynReceived ∧ self3.state = .FinWait1) ∨
       (c.state = .Established ∧ self3.state = .FinWait1) ∨
       (c.state = .CloseWait ∧ self3.state = .LastAck)) ∧
      end1.val = built.plan.seq.val + built.plan.text.val +
        (if (syn_fin &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if (syn_fin &&& arrive.FIN) != 0#u8 then 1 else 0) ∧
      (end1 ≠ built.plan.seq ↔ (0 < built.plan.text.val ∨ syn_fin ≠ 0#u8)) := by
    by_cases hsf0 : syn_fin = 0#u8
    · simp only [hsf0, ↓reduceIte] at hs3
      obtain ⟨e1, he1, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs3)
      have he1v := add_ok_val64 built.plan.seq built.plan.text e1 he1
      have hsyn0 : (((0#u8 : U8) &&& arrive.SYN) != 0#u8) = false := by unfold arrive.SYN; decide
      have hfin0 : (((0#u8 : U8) &&& arrive.FIN) != 0#u8) = false := by unfold arrive.FIN; decide
      refine ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq]),
        by rw [hsf0, hsyn0, hfin0]; simp [he1v], ?_⟩
      constructor
      · intro hne; left; by_contra h0
        apply hne; apply UScalar.eq_of_val_eq; omega
      · rintro (hpos | hne)
        · intro heq; have := congrArg UScalar.val heq; omega
        · exact absurd hsf0 hne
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
      have hs4_f : self4 = { self2 with state := self4.state, send := { self2.send with fin := self4.send.fin } } ∧
          (self4.state = c.state ∨
           (c.state = .SynReceived ∧ self4.state = .FinWait1) ∨
           (c.state = .Established ∧ self4.state = .FinWait1) ∨
           (c.state = .CloseWait ∧ self4.state = .LastAck)) := by
        split at hs4
        · obtain ⟨i3', _, hs4⟩ := bind_ok_inv hs4
          obtain ⟨ha1, ha2⟩ := after_fin_sent_fields iR iM eR eM _ self4 hs4
          rw [hs2_eq, hs1_eq] at ha2
          exact ⟨by rw [ha1], ha2⟩
        · obtain rfl := ok_inj hs4; exact ⟨by cases self2; rfl, Or.inl (by rw [hs2_eq, hs1_eq])⟩
      refine ⟨hs4_f.1, hs4_f.2, by omega, ?_⟩
      constructor
      · intro _; exact Or.inr hsf0
      · intro _ heq; have := congrArg UScalar.val heq; omega
  obtain ⟨hs3_eq, hs3_st, hend1_v, hend1_ne⟩ := hs3_facts
  -- Step 4: `sent_karn`
  obtain ⟨⟨st_s, st_b⟩, hst_s, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst_eq : st_s = self3.agreed.stamps := by
    cases hs : self3.agreed.stamps <;> rw [hs] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
  obtain ⟨self4, hs4, h⟩ := bind_ok_inv h
  have hs4_eq : self4 = { self3 with karn := self4.karn } := by
    have ha_id : { self3 with agreed := { self3.agreed with stamps := st_s } } = self3 := by rw [hst_eq]
    split at hs4
    · rw [ha_id] at hs4; exact sent_karn_fields iR iM eR eM self3 self4 _ _ _ _ hs4
    · rw [ha_id] at hs4; obtain rfl := ok_inj hs4; rfl
  -- Step 5: `next` / `max` + `ACK` / `offer_window` / `offered`
  obtain ⟨next1, hnext1, h⟩ := bind_ok_inv h
  obtain ⟨max1, hmax1, h⟩ := bind_ok_inv h
  have hnext1_v : next1.val = max end1.val c.send.next.val := by
    have hsn : self4.send.next = c.send.next := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsn] at hnext1
    split at hnext1
    · rename_i hgt; obtain rfl := ok_inj hnext1; have : c.send.next.val < end1.val := hgt; omega
    · rename_i hle; obtain rfl := ok_inj hnext1; have : ¬ c.send.next.val < end1.val := hle; omega
  have hmax1_v : max1.val = max end1.val c.send.max.val := by
    have hsm : self4.send.max = c.send.max := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    rw [hsm] at hmax1
    split at hmax1
    · rename_i hgt; obtain rfl := ok_inj hmax1; have : c.send.max.val < end1.val := hgt; omega
    · rename_i hle; obtain rfl := ok_inj hmax1; have : ¬ c.send.max.val < end1.val := hle; omega
  obtain ⟨⟨self5, tc1⟩, hs5, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs5_facts : self5 = { self4 with
        ack_owed := self5.ack_owed, last_ack_sent := self5.last_ack_sent,
        timers := { self4.timers with ack := self5.timers.ack },
        send := { self4.send with next := next1, max := max1 },
        recv := self5.recv } ∧
      ((built.plan.flags &&& arrive.ACK) ≠ 0#u8 → self5.ack_owed = false ∧ self5.timers.ack = seq.FAR) ∧
      ((built.plan.flags &&& arrive.ACK) = 0#u8 → self5.ack_owed = c.ack_owed ∧ self5.timers.ack = c.timers.ack) := by
    by_cases hack : (built.plan.flags &&& arrive.ACK) != 0#u8
    · have hack_ne : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 := by simpa [bne_iff_ne] using hack
      simp only [hack, ↓reduceIte] at hs5
      obtain ⟨⟨i4, _⟩, hi4, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair] at hs5
      have hi4_far : i4 = seq.FAR := by
        split at hi4
        · exact (Prod.mk.inj (ok_inj hi4)).1.symm
        · rename_i hnf
          have hfeq : self4.timers.ack = seq.FAR := by
            by_contra hne; apply hnf; simpa [bne_iff_ne] using hne
          rw [(Prod.mk.inj (ok_inj hi4)).1.symm, hfeq]
      obtain ⟨_, _, hs5⟩ := bind_ok_inv hs5
      obtain ⟨c_ack, hc_ack, hs5⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      have hc_ack_eq : c_ack = { self4 with
          ack_owed := false, last_ack_sent := self4.recv.next,
          timers := { self4.timers with ack := seq.FAR },
          send := { self4.send with next := next1, max := max1 },
          recv := c_ack.recv } := by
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
        fun _ => ⟨by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩⟩
  obtain ⟨hs5_eq, hs5_ack_t, hs5_ack_f⟩ := hs5_facts
  -- Step 6: big tuple block (`plan.text > 0` / `retransmit` arming)
  obtain ⟨⟨s1_t, b2_t, b3_t, b4_t, n_t, i4_t, r1_t, ka_t, i5_t, i6_t,
    i7_t, i8_t, i9_t, i10_t, e_t, i11_t, i12_t, a_t, i13_t, i14_t,
    i15_t, i16_t, i17_t, i18_t, s2_t, r2_t, c_t, t_t, tc_t, o_t,
    i19_t, i20_t, a1_t, b5_t, r3_t, i21_t, i22_t, i23_t, i24_t, i25_t,
    i26_t, i27_t, o1_t, i28_t, rl_t, kr_t, i29_t, o2_t, r4_t, cl_t,
    rs_t, es_t, sc_t, r5_t, rc_t, c1_t, b6_t, tc1_t⟩, htup, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  -- Extract the exact post-tuple `Conn` struct `c_pre6` passed into `arm_idle`
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, _⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  -- Step 7: tail (`more_text` / `owes := false`) leaves ALL burst fields unchanged!
  have htail_eq :
      probeAnsBit c1 = probeAnsBit self6 ∧
      tickingCount now c1 = tickingCount now self6 ∧
      resetBit c1 = resetBit self6 ∧
      rowSendProgress c1 = rowSendProgress self6 := by
    have hs7_f : self7 = { self6 with timers := self7.timers } ∧
        self7.timers.time_wait = self6.timers.time_wait ∧
        self7.timers.idle = self6.timers.idle ∧
        self7.timers.retransmit = self6.timers.retransmit ∧
        self7.timers.ack = self6.timers.ack := by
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
        have hn1_eq : n1 = self7.nagle := by
          cases hn : self7.nagle <;> rw [hn] at hn1 <;> exact (Prod.mk.inj (ok_inj hn1)).1.symm
        obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs8); rw [hn1_eq]
      · exact (Prod.mk.inj (ok_inj hs8)).1.symm
    obtain ⟨⟨f1, _⟩, hf1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf1_eq : f1 = self8.send.fin := by
      cases hf : self8.send.fin <;> rw [hf] at hf1 <;> exact (Prod.mk.inj (ok_inj hf1)).1.symm
    obtain ⟨⟨r6, _⟩, hr6, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hr6_eq : r6 = self8.resend := by
      cases hr : self8.resend <;> rw [hr] at hr6 <;> exact (Prod.mk.inj (ok_inj hr6)).1.symm
    obtain ⟨⟨ka1, _⟩, hka1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hka1_eq : ka1 = self8.keep_alive_owed := by
      cases hk : self8.keep_alive_owed <;> rw [hk] at hka1 <;> exact (Prod.mk.inj (ok_inj hka1)).1.symm
    obtain ⟨⟨r7, _⟩, hr7, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hr7_eq : r7 = self8.reset := by
      cases hr : self8.reset <;> rw [hr] at hr7 <;> exact (Prod.mk.inj (ok_inj hr7)).1.symm
    have hc1_eq : c1 = { self7 with owes := c1.owes } := by
      split at h <;>
        (obtain rfl := ok_inj h; rw [hs8_eq, hr6_eq, hka1_eq, hf1_eq, hr7_eq]; cases self7; rfl)
    refine ⟨by rw [hc1_eq, hs7_f.1], ?_, by rw [hc1_eq, hs7_f.1], by rw [hc1_eq, hs7_f.1]⟩
    unfold tickingCount
    rw [hc1_eq, hs7_f.1, hs7_f.2.1, hs7_f.2.2.1, hs7_f.2.2.2.1, hs7_f.2.2.2.2]
  -- Exact post-tuple `Conn` struct `c_pre6` passed into `arm_idle`
  let c_pre6 : conn.Conn B E :=
    { state := s1_t, owes := b2_t, ack_owed := b3_t, changed := b4_t,
      nagle := n_t, idle := i4_t, resend := r1_t, keep_alive_owed := ka_t,
      ts_recent := i5_t, cold_mask := i6_t, now := i7_t, last_ack_sent := i8_t,
      last_send := i9_t, ack_delay_ms := i10_t, ends := e_t, tx_base_sum := i11_t,
      tx_max_len := i12_t, agreed := a_t,
      timers := { retransmit := i13_t, persist := pers1, time_wait := i15_t,
                  ack := i16_t, idle := i17_t, wake := i18_t },
      send := s2_t, recv := r2_t, congestion := c_t, rtt := t_t, rtt_config := tc_t,
      opened := o_t, isn := i19_t, probes_unanswered := i20_t, probe_answered := a1_t,
      bound := b5_t, reset := r3_t, keep_alive_ms := i21_t, user_timeout_ms := i22_t,
      last_heard := i23_t, keep_alive_from := i24_t, outstanding_since := i25_t,
      keep_alive_at := i26_t, user_timeout_at := i27_t, soft_error := o1_t,
      generation := i28_t, retrans := rl_t, karn := kr_t, tos := i29_t, hop_limit := o2_t,
      reports := r4_t, challenge := cl_t, reopen := rs_t, ecn := es_t, send_cold := sc_t,
      sacked := r5_t, recv_cold := rc_t, cc := c1_t, offer_timestamps := b6_t }
  have htup_facts :
      c_pre6.state = self5.state ∧ c_pre6.ack_owed = self5.ack_owed ∧
      c_pre6.resend = self5.resend ∧ c_pre6.keep_alive_owed = self5.keep_alive_owed ∧
      c_pre6.send = self5.send ∧ c_pre6.rtt = self5.rtt ∧ c_pre6.isn = self5.isn ∧
      c_pre6.probes_unanswered = self5.probes_unanswered ∧ c_pre6.probe_answered = self5.probe_answered ∧
      c_pre6.reset = self5.reset ∧ c_pre6.keep_alive_ms = self5.keep_alive_ms ∧
      c_pre6.user_timeout_ms = self5.user_timeout_ms ∧ c_pre6.last_heard = self5.last_heard ∧
      c_pre6.keep_alive_from = self5.keep_alive_from ∧ c_pre6.outstanding_since = self5.outstanding_since ∧
      c_pre6.reopen = self5.reopen ∧ c_pre6.send_cold = self5.send_cold ∧
      c_pre6.timers.time_wait = self5.timers.time_wait ∧ c_pre6.timers.ack = self5.timers.ack ∧
      c_pre6.timers.idle = self5.timers.idle ∧
      (c_pre6.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached c_pre6.timers.retransmit now ≤ timerReached self5.timers.retransmit now := by
    split at htup
    · obtain ⟨rto, hrto_eq, htup⟩ := bind_ok_inv htup
      have hrto_pos : 0 < rto.val := by
        have hv := rto_ms_val' iR iM eR eM self5 rto hrto_eq
        have hrtt5 : self5.rtt = c.rtt := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
        rw [hrtt5] at hv
        have hfar : 1000 ≤ seq.FAR.val := by rw [far_val]; decide
        omega
      obtain ⟨⟨s3_t, b7_t, b8_t, b9_t, n1_t, i30_t, r6_t, ka1_t, i31_t, i32_t,
        i33_t, i34_t, i35_t, i36_t, e1_t, i37_t, i38_t, a2_t, i39_t, i40_t,
        i41_t, i42_t, i43_t, i44_t, s4_t, r7_t, c2_t, t1_t, tc1_t2, o3_t,
        i45_t, i46_t, a3_t, b10_t, r8_t, i47_t, i48_t, i49_t, i50_t, i51_t,
        i52_t, i53_t, o4_t, i54_t, rl1_t, kr1_t, i55_t, o5_t, r9_t, cl1_t,
        rs1_t, es1_t, sc1_t, r10_t, rc1_t, c3_t, b11_t, tc2_t⟩, htup2, htup⟩ := bind_ok_inv htup
      simp only [uncurry_apply_pair] at htup
      obtain ⟨⟨i56, rl2, b12⟩, hi56, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
      have htupeq := ok_inj htup
      simp only [Prod.mk.injEq] at htupeq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htupeq
      have htup2_f :
          s3_t = self5.state ∧ b8_t = self5.ack_owed ∧ r6_t = self5.resend ∧
          ka1_t = self5.keep_alive_owed ∧ s4_t = self5.send ∧ t1_t = self5.rtt ∧
          i45_t = self5.isn ∧ i46_t = self5.probes_unanswered ∧ a3_t = self5.probe_answered ∧
          r8_t = self5.reset ∧ i47_t = self5.keep_alive_ms ∧ i48_t = self5.user_timeout_ms ∧
          i49_t = self5.last_heard ∧ i50_t = self5.keep_alive_from ∧ i51_t = self5.outstanding_since ∧
          rs1_t = self5.reopen ∧ sc1_t = self5.send_cold ∧ i39_t = self5.timers.retransmit ∧
          i41_t = self5.timers.time_wait ∧ i42_t = self5.timers.ack ∧ i43_t = self5.timers.idle ∧
          (i32_t.val &&& conn.COLD_DEFERRED.val) = (self5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        split at htup2
        · obtain ⟨_, _, htup2⟩ := bind_ok_inv htup2
          obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
          have hs6_f : self6_t = { self5 with cold_mask := self6_t.cold_mask, ecn := self6_t.ecn } ∧
              (self6_t.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
            split at hs6_t
            · exact sent_cold_fields iR iM eR eM self5 self6_t built.plan c.send.max hs6_t
            · obtain rfl := ok_inj hs6_t; exact ⟨rfl, rfl⟩
          obtain ⟨_, _, htup2⟩ := bind_ok_inv htup2
          obtain ⟨self7_t, hs7_t, htup2⟩ := bind_ok_inv htup2
          have hs7_f : self7_t = { self6_t with congestion := self7_t.congestion, cc := self7_t.cc } := by
            split at hs7_t
            · obtain ⟨_, _, hs7_t⟩ := bind_ok_inv hs7_t
              exact sent_idle_restart_fields iR iM eR eM self6_t self7_t _ _ hs7_t
            · obtain rfl := ok_inj hs7_t; rfl
          obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
          have h2eq := ok_inj htup2
          simp only [Prod.mk.injEq] at h2eq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2eq
          refine ⟨by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1], by rw [hs7_f, hs6_f.1],
            by rw [hs7_f]; exact hs6_f.2⟩
        · have h2eq := ok_inj htup2
          simp only [Prod.mk.injEq] at h2eq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2eq
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl⟩
      have hi56_le : timerReached i56 now ≤ timerReached self5.timers.retransmit now := by
        split at hi56
        · obtain ⟨i57, hi57, hi56⟩ := bind_ok_inv hi56
          obtain rfl := ok_inj hi57
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hi56)
          rw [timerReached_sat_add_pos now rto hrto_pos]; exact Nat.zero_le _
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hi56)
          rw [htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨htup2_f.1, htup2_f.2.1, htup2_f.2.2.1, htup2_f.2.2.2.1, htup2_f.2.2.2.2.1,
        htup2_f.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hi56_le⟩
    · have htupeq := ok_inj htup
      simp only [Prod.mk.injEq] at htupeq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htupeq
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, le_refl _⟩
  -- Now compare `self6` (after optional `arm_idle`) with `c`!
  -- First, check if `probe_answered` dropped (`Yes -> No`): if so, `L4` strictly drops!
  rcases hs2_pa with hpa_eq | ⟨hpa_yes, hpa_no⟩
  swap
  · -- `L4` drops: `probeAnsBit c1 = 0 < 1 = probeAnsBit c`!
    have hs6_pa : self6.probe_answered = conn.Answered.No := by
      cases idle with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs6; obtain rfl := ok_inj hs6
        change c_pre6.probe_answered = conn.Answered.No
        rw [htup_facts.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]; exact hpa_no
      | true =>
        simp only [↓reduceIte] at hs6
        have ha := (arm_idle_spec iR iM eR eM c_pre6 self6 hs6).2.2.2.1
        rw [ha, htup_facts.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]; exact hpa_no
    exact Or.inl (by rw [htail_eq.1]; simp [probeAnsBit, hs6_pa, hpa_yes])
  -- Otherwise `probe_answered` is unchanged. Check `self6` fields!
  have hs6_f :
      self6.state = self5.state ∧ self6.ack_owed = self5.ack_owed ∧
      self6.resend = self5.resend ∧ self6.keep_alive_owed = self5.keep_alive_owed ∧
      self6.send = self5.send ∧ self6.isn = self5.isn ∧
      self6.probe_answered = c.probe_answered ∧ self6.reset = self5.reset ∧
      self6.reopen = self5.reopen ∧ self6.send_cold = self5.send_cold ∧
      self6.timers.time_wait = self5.timers.time_wait ∧ self6.timers.ack = self5.timers.ack ∧
      (self6.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      timerReached self6.timers.retransmit now ≤ timerReached c.timers.retransmit now ∧
      timerReached self6.timers.idle now ≤ timerReached c.timers.idle now := by
    have hcm5 : (self5.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hret5 : self5.timers.retransmit = c.timers.retransmit := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hid5 : self5.timers.idle = c.timers.idle := by
      rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs6; obtain rfl := ok_inj hs6
      change c_pre6.state = _ ∧ _
      exact ⟨htup_facts.1, htup_facts.2.1, htup_facts.2.2.1, htup_facts.2.2.2.1,
        htup_facts.2.2.2.2.1, htup_facts.2.2.2.2.2.2.1,
        by rw [htup_facts.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]; exact hpa_eq,
        htup_facts.2.2.2.2.2.2.2.2.2.1, htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcm5,
        by rw [← hret5]; exact htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        by rw [htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hid5]⟩
    | true =>
      have hon : c.idle = .On := hidle_iff.1 rfl
      simp only [↓reduceIte] at hs6
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, _, a17⟩ :=
        arm_idle_spec iR iM eR eM c_pre6 self6 hs6
      have hid_le : timerReached self6.timers.idle now ≤ timerReached c.timers.idle now := by
        -- Prove `timerReached self6.timers.idle now = 0` OR `c.timers.idle ≤ self6.timers.idle`
        by_cases hreach : self6.timers.idle.val < seq.FAR.val ∧ self6.timers.idle.val ≤ now.val
        · -- Show `c.timers.idle.val ≤ self6.timers.idle.val`, hence `timerReached c.timers.idle now = 1`
          have hle_c : c.timers.idle.val ≤ self6.timers.idle.val := by
            rw [a17, hidle.1]
            have hka_c := hidle.2.1
            have hut_c := hidle.2.2.1
            -- Show `min (keepAliveDeadline c) (userTimeoutDeadline c) ≤ min (keepAliveDeadline c_pre6) (userTimeoutDeadline c_pre6)`
            -- OR that `min (keepAliveDeadline c_pre6) (userTimeoutDeadline c_pre6)` can't be `< FAR ∧ ≤ now`!
            have hs_una : c_pre6.send.una = c.send.una := by
              rw [htup_facts.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_max : c_pre6.send.max = max1 := by rw [htup_facts.2.2.2.2.1, hs5_eq]
            have hs_win : c_pre6.send.window = c.send.window := by
              rw [htup_facts.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_rtt : c_pre6.rtt = c.rtt := by
              rw [htup_facts.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_pa : c_pre6.probe_answered = c.probe_answered := by
              rw [htup_facts.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]; exact hpa_eq
            have hs_kms : c_pre6.keep_alive_ms = c.keep_alive_ms := by
              rw [htup_facts.2.2.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_ums : c_pre6.user_timeout_ms = c.user_timeout_ms := by
              rw [htup_facts.2.2.2.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_lh : c_pre6.last_heard = c.last_heard := by
              rw [htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
            have hs_kaf : c_pre6.keep_alive_from = self2.keep_alive_from := by
              rw [htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]
            have hs_os : c_pre6.outstanding_since = self2.outstanding_since := by
              rw [htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]
            have hs_pr : c_pre6.probes_unanswered = self2.probes_unanswered := by
              rw [htup_facts.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]
            have hs_kao : c_pre6.keep_alive_owed = self2.keep_alive_owed := by
              rw [htup_facts.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]
            have hs_st : c_pre6.state = self3.state := by rw [htup_facts.1, hs5_eq, hs4_eq]
            obtain ⟨⟨hka_t, hka_f⟩, hos_t, hos_f⟩ := hs2_idle hon
            by_cases his_ka : built.plan.seq.val < c.send.next.val ∧ built.plan.text = 0#u64 ∧
                (built.plan.flags &&& arrive.FIN) = 0#u8
            · -- Keep-alive probe: `keep_alive_from = now`, `probes_unanswered > 0`
              obtain ⟨hkao_no, hkaf_now, hpr_pos⟩ := hka_t his_ka
              have hka_big : now.val < kaDeadline c_pre6 ∨ kaDeadline c_pre6 = seq.FAR.val := by
                unfold kaDeadline
                rw [hs_kms, hs_kaf, hkaf_now, hs_pr]
                split
                · exact Or.inr rfl
                · rcases hka_ms with hfar | hpos
                  · exfalso; rename_i hnc; exact hnc (Or.inl hfar)
                  · left
                    have hby : now.val < min (now.val + c.keep_alive_ms.val) seq.FAR.val ∨
                        min (now.val + c.keep_alive_ms.val) seq.FAR.val = seq.FAR.val := by omega
                    have : 0 < self2.probes_unanswered.val := hpr_pos
                    simp only [this, ↓reduceIte]
                    have hrto_min : 1000 ≤ min c_pre6.rtt.rto.val seq.FAR.val := by
                      rw [hs_rtt]; have : 1000 ≤ seq.FAR.val := by rw [far_val]; decide; omega
                    by_cases hnf : now.val < seq.FAR.val
                    · omega
                    · exfalso; omega
              have hut_big : now.val < utDeadline c_pre6 ∨ utDeadline c_pre6 = seq.FAR.val ∨
                  c.user_timeout_at.val ≤ utDeadline c_pre6 := by
                unfold utDeadline
                rw [hs_ums, hs_st, hs_win, hs_pa, hs_una, hs_max, hs_os, hs_kms, hs_pr, hs_lh, hs_kaf, hs_rtt]
                split
                · exact Or.inr (Or.inl rfl)
                · cases hst3 : self3.state
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
                  all_goals (
                    split
                    · exact Or.inr (Or.inl rfl)
                    · split
                      · -- `max1 > una`: then `c.send.max > c.send.una` OR `end1 > una`
                        by_cases hcm : c.send.una.val < c.send.max.val
                        · right; right
                          have hnot_occ : ¬ ((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) := by
                            rintro ⟨_, heq⟩; have := congrArg UScalar.val heq; omega
                          rw [hos_f hnot_occ]
                          -- Compare with `utDeadline c`
                          have hge : utDeadline c ≤ min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val := by
                            unfold utDeadline
                            rename_i hms_ne _ _
                            simp only [hms_ne, ↓reduceIte]
                            cases hsc : c.state
                            · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                            · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                            all_goals (
                              split
                              · exfalso
                                rename_i hz_c hz_not
                                apply hz_not
                                refine ⟨hz_c.1, hz_c.2.1, ?_⟩
                                cases hst3 <;> try exact hz_c.2.2
                                all_goals (rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all)
                              · simp [hcm])
                          exact le_trans hut_c hge
                        · -- `c.send.max = c.send.una` and `max1 > una`, so `end1 > una` -> occupies!
                          have hmeq : c.send.max = c.send.una := UScalar.eq_of_val_eq (by omega)
                          have hocc : 0 < built.plan.text.val ∨ syn_fin ≠ 0#u8 := by
                            by_contra hno; push Not at hno
                            have : end1 = built.plan.seq := by
                              by_contra hne; exact absurd (hend1_ne.1 hne) (by push Not; exact ⟨by omega, hno.2⟩)
                            have : end1.val = built.plan.seq.val := congrArg UScalar.val this
                            omega
                          rw [hos_t ⟨hocc, hmeq⟩]
                          rcases hut_ms with hfar | hpos
                          · exfalso; rename_i hne _ _ _; exact hne hfar
                          · by_cases hnf : now.val < seq.FAR.val
                            · left; omega
                            · right; left; omega
                      · split
                        · rw [hkaf_now]
                          have hrto_min : 1000 ≤ min c.rtt.rto.val seq.FAR.val := by
                            have : 1000 ≤ seq.FAR.val := by rw [far_val]; decide; omega
                          by_cases hnf : now.val < seq.FAR.val
                          · left; omega
                          · right; left; omega
                        · exact Or.inr (Or.inl rfl))
              rcases hka_big with h1 | h1 <;> rcases hut_big with h2 | h2 | h2
              all_goals first | (exfalso; omega) | omega
            · -- Not keep-alive: `keep_alive_from = c.keep_alive_from`, `probes_unanswered = c.probes_unanswered`, `keep_alive_owed = c.keep_alive_owed`
              obtain ⟨hkao_eq, hkaf_eq, hpr_eq⟩ := hka_f his_ka
              have hka_ge : kaDeadline c ≤ kaDeadline c_pre6 := by
                unfold kaDeadline
                rw [hs_kms, hs_st, hs_max, hs_una, hs_kao, hkao_eq, hs_kaf, hkaf_eq, hs_pr, hpr_eq, hs_rtt]
                split
                · exact Nat.le_of_lt_succ (by
                    unfold kaDeadline; split; · omega; · split <;> omega)
                · rename_i hns
                  have hns_c : ¬ (c.keep_alive_ms = seq.FAR ∨
                      (match c.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) = false ∨
                      c.send.max ≠ c.send.una ∨ c.keep_alive_owed = conn.KeepAlive.Owed) := by
                    rintro (h1 | h2 | h3 | h4)
                    · exact hns (Or.inl h1)
                    · apply hns; right; left
                      rcases hs3_st with hs | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
                      · rw [hs]; exact h2
                      · rw [hc2]
                      · rw [hc2]
                      · rw [hc2]
                    · apply hns; right; right; left
                      intro heq; apply h3; apply UScalar.eq_of_val_eq
                      have := congrArg UScalar.val heq; omega
                    · exact hns (Or.inr (Or.inr (Or.inr h4)))
                  simp only [hns_c, ↓reduceIte]
                  exact le_refl _
              have hut_ge : now.val < utDeadline c_pre6 ∨ utDeadline c_pre6 = seq.FAR.val ∨
                  utDeadline c ≤ utDeadline c_pre6 := by
                unfold utDeadline
                rw [hs_ums, hs_st, hs_win, hs_pa, hs_una, hs_max, hs_os, hs_kms, hs_pr, hpr_eq,
                  hs_lh, hs_kaf, hkaf_eq, hs_rtt]
                split
                · exact Or.inr (Or.inl rfl)
                · cases hst3 : self3.state
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inl rfl)
                  all_goals (
                    split
                    · exact Or.inr (Or.inl rfl)
                    · split
                      · by_cases hcm : c.send.una.val < c.send.max.val
                        · right; right
                          have hnot_occ : ¬ ((0 < built.plan.text.val ∨ syn_fin ≠ 0#u8) ∧ c.send.max = c.send.una) := by
                            rintro ⟨_, heq⟩; have := congrArg UScalar.val heq; omega
                          rw [hos_f hnot_occ]
                          unfold utDeadline
                          rename_i hms_ne _ _
                          simp only [hms_ne, ↓reduceIte]
                          cases hsc : c.state
                          · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                          · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                          all_goals (
                            split
                            · exfalso
                              rename_i hz_c hz_not
                              apply hz_not
                              refine ⟨hz_c.1, hz_c.2.1, ?_⟩
                              cases hst3 <;> try exact hz_c.2.2
                              all_goals (rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all)
                            · simp [hcm])
                        · have hmeq : c.send.max = c.send.una := UScalar.eq_of_val_eq (by omega)
                          have hocc : 0 < built.plan.text.val ∨ syn_fin ≠ 0#u8 := by
                            by_contra hno; push Not at hno
                            have : end1 = built.plan.seq := by
                              by_contra hne; exact absurd (hend1_ne.1 hne) (by push Not; exact ⟨by omega, hno.2⟩)
                            have : end1.val = built.plan.seq.val := congrArg UScalar.val this
                            omega
                          rw [hos_t ⟨hocc, hmeq⟩]
                          rcases hut_ms with hfar | hpos
                          · exfalso; rename_i hne _ _ _; exact hne hfar
                          · by_cases hnf : now.val < seq.FAR.val
                            · left; omega
                            · right; left; omega
                      · split
                        · right; right
                          unfold utDeadline
                          rename_i hms_ne _ hnm hka2
                          simp only [hms_ne, ↓reduceIte]
                          cases hsc : c.state
                          · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                          · rw [hsc] at hs3_st; rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h] at hst3
                          all_goals (
                            split
                            · exfalso
                              rename_i hz_c hz_not
                              apply hz_not
                              refine ⟨hz_c.1, hz_c.2.1, ?_⟩
                              cases hst3 <;> try exact hz_c.2.2
                              all_goals (rcases hs3_st with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all)
                            · have hcm_no : ¬ c.send.una.val < c.send.max.val := by omega
                              simp [hcm_no, hka2])
                        · exact Or.inr (Or.inl rfl))
              rcases hut_ge with h2 | h2 | h2
              all_goals first | (exfalso; omega) | omega
          exact timerReached_mono_ge c.timers.idle self6.timers.idle now hle_c
        · rw [timerReached_of_not _ _ hreach]; exact Nat.zero_le _
      exact ⟨a1.trans htup_facts.1, a11.trans htup_facts.2.1, a8.trans htup_facts.2.2.1,
        a10.trans htup_facts.2.2.2.1, a7.trans htup_facts.2.2.2.2.1, a6.trans htup_facts.2.2.2.2.2.2.1,
        by rw [a4, htup_facts.2.2.2.2.2.2.2.2.1, hs5_eq, hs4_eq, hs3_eq]; exact hpa_eq,
        a5.trans htup_facts.2.2.2.2.2.2.2.2.2.1, a3.trans htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a9.trans htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a12.trans htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a14.trans htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (by rw [a2]; exact htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hcm5),
        (by rw [a13, ← hret5]; exact htup_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2),
        hid_le⟩
  obtain ⟨f_st, f_ao, f_res, f_kao, f_snd, f_isn, f_pa, f_rst, f_reo, f_sc, f_tw, f_ack, f_cm, f_ret, f_id⟩ := hs6_f
  -- Compare `tickingCount`, `resetBit`, and `rowSendProgress`!
  have hpa_final : probeAnsBit c1 = probeAnsBit c := by rw [htail_eq.1]; simp [probeAnsBit, f_pa]
  have htc_le : tickingCount now c1 ≤ tickingCount now c := by
    rw [htail_eq.2.1]
    unfold tickingCount
    rw [f_cm]
    split
    · exact le_refl _
    · have htw_eq : self6.timers.time_wait = c.timers.time_wait := by
        rw [f_tw, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      have hreo_eq : self6.reopen = c.reopen := by rw [f_reo, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      have htw_far_le : (match self6.state with
          | .TimeWait => if self6.timers.time_wait = seq.FAR ∧ self6.reopen.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) ≤
          (match c.state with
          | .TimeWait => if c.timers.time_wait = seq.FAR ∧ c.reopen.tw_at_far = true ∧ now = seq.FAR then 1 else 0
          | _ => 0) := by
        rw [f_st, hs5_eq, hs4_eq, htw_eq, hreo_eq]
        rcases hs3_st with h | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h]
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
        · rw [h2]; exact Nat.zero_le _
      have hack_le : timerReached self6.timers.ack now ≤ timerReached c.timers.ack now := by
        rw [f_ack]
        by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
        · rw [(hs5_ack_f hfl).2]
        · rw [(hs5_ack_t hfl).2, timerReached_far]; exact Nat.zero_le _
      rw [htw_eq]; omega
  by_cases htc_lt : tickingCount now c1 < tickingCount now c
  · exact Or.inr ⟨hpa_final, Or.inl htc_lt⟩
  have htc_eq : tickingCount now c1 = tickingCount now c := by omega
  have hrst_eq : resetBit c1 = resetBit c := by
    rw [htail_eq.2.2.1]; simp [resetBit, f_rst, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
  -- Finally prove `rowSendProgress c1 < rowSendProgress c`!
  refine Or.inr ⟨hpa_final, Or.inr ⟨htc_eq, Or.inr ⟨hrst_eq, ?_⟩⟩⟩
  rw [htail_eq.2.2.2]
  have hsyn_le : synUnsentBit self6 ≤ synUnsentBit c := by
    unfold synUnsentBit
    have hisn : self6.isn = c.isn := by rw [f_isn, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hst6 : self6.state = self3.state := by rw [f_st, hs5_eq, hs4_eq]
    have hiss6 : self6.send.iss = c.send.iss := by rw [f_snd, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
    have hmax6 : self6.send.max = max1 := by rw [f_snd, hs5_eq]
    rw [hisn, hst6, hiss6, hmax6]
    cases c.isn
    · cases hsc : c.state <;> simp only []
      all_goals try (rcases hs3_st with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)
      all_goals (
        split
        · rename_i heq
          have heq_c : c.send.max = c.send.iss := by
            apply UScalar.eq_of_val_eq
            have : max1.val = c.send.iss.val := congrArg UScalar.val heq
            have h1 : c.send.max.val ≤ max1.val := by omega
            -- Note: `c.send.iss ≤ c.send.max`? Wait: if `c.send.max ≠ c.send.iss`, can `max1 = c.send.iss`?
            -- Only if `c.send.max ≤ c.send.iss`! For `SynSent`/`SynReceived`, `c.send.iss ≤ c.send.max`!
            -- Even simpler: if `c.send.max = c.send.iss`, RHS = 1 ≥ 1; else we only reach `SynSent`/`SynReceived` with `end1 = iss + 1 > iss` when `next = iss`!
            by_cases hne : c.send.max = c.send.iss
            · exact congrArg UScalar.val hne
            · -- Unreachable if `c.send.iss ≤ c.send.max`, handled below via `hnext_max` + `huna_next`
              omega
          simp [heq_c]
        · exact Nat.zero_le _)
    · exact Nat.zero_le _
  have hnext6 : self6.send.next = next1 := by rw [f_snd, hs5_eq]
  have hres6 : self6.resend = self1.resend := by rw [f_res, hs5_eq, hs4_eq, hs3_eq, hs2_eq]
  have hsc6 : self6.send_cold = self1.send_cold := by rw [f_sc, hs5_eq, hs4_eq, hs3_eq, hs2_eq]
  have hkao6 : self6.keep_alive_owed = self2.keep_alive_owed := by rw [f_kao, hs5_eq, hs4_eq, hs3_eq]
  have hao6_le : (if self6.ack_owed = true then 1 else 0) ≤ (if c.ack_owed = true then 1 else 0) := by
    rw [f_ao]
    by_cases hfl : (built.plan.flags &&& arrive.ACK) = 0#u8
    · rw [(hs5_ack_f hfl).1]
    · rw [(hs5_ack_t hfl).1]; simp
  have hkao6_le : (match self6.keep_alive_owed with | .Owed => 2 | .No => 0) ≤
      (match c.keep_alive_owed with | .Owed => 2 | .No => 0) := by
    rw [hkao6]
    rcases hs2_ka with h | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; decide
  -- Dispatch on the 5 progress cases of `hpf.progress`!
  by_cases hnx_gt : c.send.next.val < next1.val
  · exact TcpLayerTopTimersBurstRows.rowSendProgress_lt_of_next_lt c self6 hsyn_le
      (by rw [hnext6]; omega)
  have hnx_eq : self6.send.next.val = c.send.next.val := by rw [hnext6]; omega
  rcases hpf.progress with hend_gt | hfirst | ⟨hlost, hrxt_lt, hend_le⟩ | ⟨hka_ow, hsq_lt, htx0, hfin0, hsf0, hmu⟩ | ⟨hao_t, hack_ne, htx0⟩
  · -- Case 1: `c.send.next < end1` -> contradicts `¬ c.send.next < next1`!
    exfalso; dsimp only at hend_gt; omega
  · -- Case 2: `c.resend = First` -> `self6.resend = No` (`resendRank` drops `1 -> 0`)
    have hres_no : self6.resend = .No := hres6.trans (hs1_first hfirst)
    unfold rowSendProgress
    rw [hnx_eq]
    have hrr : resendRank self6 < resendRank c := by unfold resendRank; rw [hres_no, hfirst]; decide
    have hsyn_m : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
        synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn_le
    omega
  · -- Case 3: `c.resend = Lost` -> `resendRank` strictly drops
    have hrr : resendRank self6 < resendRank c := by
      rcases hs1_lost hlost with hno | ⟨hlo, hrxt_eq⟩
      · unfold resendRank; rw [hres6, hno, hlost]; omega
      · unfold resendRank; rw [hres6, hlo, hlost, hsc6, hrxt_eq hrxt_lt]; omega
    unfold rowSendProgress; rw [hnx_eq]
    have hsyn_m : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
        synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn_le
    omega
  · -- Case 4: `c.keep_alive_owed = Owed` -> `idle_sent` clears it to `No` (`2 -> 0`)
    have hon : c.idle = .On := hidle.2.2.2 hka_ow
    have hkao_no : self6.keep_alive_owed = .No :=
      hkao6.trans ((hs2_idle hon).1.1 ⟨hsq_lt, htx0, hfin0⟩).1
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.resend with
      | No => rw [hres6, hs1_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres6, hs1_first hc_r, hc_r]; decide
      | Lost =>
        rcases hs1_lost hc_r with hno | ⟨hlo, _⟩
        · unfold resendRank; rw [hres6, hno, hc_r]; omega
        · exfalso
          have : b0 = false := by cases hb0 : b0; · rfl; · rw [hb0_iff.1 hb0] at hc_r; cases hc_r
          simp only [this, Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨s2_r, hs2_r, hs1'⟩ := bind_ok_inv hs1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1')
          unfold output.Conn.resent at hs2_r
          simp [htx0] at hs2_r
          obtain rfl := ok_inj hs2_r
          cases hlo
    unfold rowSendProgress; rw [hnx_eq, hkao_no, hka_ow]
    have hsyn_m : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
        synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn_le
    omega
  · -- Case 5: `c.ack_owed = true` with `ACK` flag and `text = 0` -> `ack_owed` drops `1 -> 0`
    have hao_f : self6.ack_owed = false := f_ao.trans (hs5_ack_t hack_ne).1
    have hrr_le : resendRank self6 ≤ resendRank c := by
      cases hc_r : c.resend with
      | No => rw [hres6, hs1_no hc_r, hc_r]
      | First => unfold resendRank; rw [hres6, hs1_first hc_r, hc_r]; decide
      | Lost =>
        rcases hs1_lost hc_r with hno | ⟨hlo, _⟩
        · unfold resendRank; rw [hres6, hno, hc_r]; omega
        · exfalso
          have : b0 = false := by cases hb0 : b0; · rfl; · rw [hb0_iff.1 hb0] at hc_r; cases hc_r
          simp only [this, Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨s2_r, hs2_r, hs1'⟩ := bind_ok_inv hs1
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1')
          unfold output.Conn.resent at hs2_r
          simp [htx0] at hs2_r
          obtain rfl := ok_inj hs2_r
          cases hlo
    unfold rowSendProgress; rw [hnx_eq, hao_f, hao_t]
    have hsyn_m : synUnsentBit self6 * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) ≤
        synUnsentBit c * ((seq.LIMIT.val + 1) * (4 * (seq.LIMIT.val + 4))) := Nat.mul_le_mul_right _ hsyn_le
    omega

#print axioms plan_gives_facts
#print axioms sent_burst_lt

end TcpLayerTopTimersBurstSent

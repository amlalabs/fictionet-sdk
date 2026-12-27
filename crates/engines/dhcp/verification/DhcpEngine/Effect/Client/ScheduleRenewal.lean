import FictionetEngineDhcp.Groups.Client_schedule_renewal
import DhcpEngine.Effect.Result

/-! # `Client::schedule_renewal`, the one place proofs read it

Form: Run + iff (`ScheduleRenewalRun`, `schedule_renewal_effect`), one
constructor per outcome. `schedule_renewal` sets only the retransmission
moment: none without a target, else half the time left to the target from
now, at least 60 s (RFC 2131 §4.4.5). `schedule_renewal_effect` is the only
proof that unfolds `Client.schedule_renewal`; `schedule_renewal_reads`,
`schedule_renewal_none_eq` and `schedule_renewal_some_ok` read it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::schedule_renewal`: one constructor per outcome. -/
inductive ScheduleRenewalRun (c : Client B M V D W S OFFERS OUT) :
    Option U64 → Client B M V D W S OFFERS OUT → Prop
  /-- No target: no retransmission moment. -/
  | none : ScheduleRenewalRun c none { c with next_at := none }
  /-- Half the time left to the target, when that is at least 60 s. -/
  | half {t left half i : U64} (ahead : t ≥ c.now) (diff : t - c.now = ok left)
      (div : left / 2#u64 = ok half) (long : half ≥ 60000#u64) (sum : c.now + half = ok i) :
      ScheduleRenewalRun c (some t) { c with next_at := some i }
  /-- 60 s, when half the time left is less. -/
  | least {t left half i : U64} (ahead : t ≥ c.now) (diff : t - c.now = ok left)
      (div : left / 2#u64 = ok half) (short : ¬ half ≥ 60000#u64)
      (sum : c.now + 60000#u64 = ok i) :
      ScheduleRenewalRun c (some t) { c with next_at := some i }
  /-- 60 s, when the target has passed. -/
  | passed {t i : U64} (behind : ¬ t ≥ c.now) (sum : c.now + 60000#u64 = ok i) :
      ScheduleRenewalRun c (some t) { c with next_at := some i }

/-- The effect lemma of `Client::schedule_renewal`. -/
theorem schedule_renewal_effect (c : Client B M V D W S OFFERS OUT) (tg : Option U64)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal asRef cl inst c tg = ok c' ↔ ScheduleRenewalRun c tg c' := by
  have h0 : ¬ ((0#u64 : U64) ≥ 60000#u64) := by decide
  unfold Client.schedule_renewal
  constructor
  · intro h
    cases tg with
    | none =>
      rw [← ok_inj h]
      exact .none
    | some t =>
      dsimp only at h
      by_cases hge : t ≥ c.now
      · simp only [hge, ↓reduceIte] at h
        obtain ⟨hf, hh, h⟩ := bind_eq_ok.mp h
        obtain ⟨left, hl, hh⟩ := bind_eq_ok.mp hh
        by_cases h60 : hf ≥ 60000#u64
        · simp only [h60, ↓reduceIte, bind_ok] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          exact .half hge hl hh h60 hi
        · simp only [h60, ↓reduceIte, bind_ok] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          rw [← ok_inj h]
          exact .least hge hl hh h60 hi
      · simp only [hge, ↓reduceIte, bind_ok, h0] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
        rw [← ok_inj h]
        exact .passed hge hi
  · intro run
    cases run with
    | none => rfl
    | half hge hl hh h60 hi => simp only [hge, ↓reduceIte, hl, hh, bind_ok, h60, hi]
    | least hge hl hh h60 hi => simp only [hge, ↓reduceIte, hl, hh, bind_ok, h60, hi]
    | passed hge hi => simp only [hge, ↓reduceIte, bind_ok, h0, hi]

/-- A `schedule_renewal` that answered `ok`, read back: only the
retransmission moment changed, and a moment it set is at least 60 s from
now. -/
theorem schedule_renewal_reads {c c' : Client B M V D W S OFFERS OUT} {tg : Option U64}
    (h : Client.schedule_renewal asRef cl inst c tg = ok c') :
    ∃ na, c' = { c with next_at := na } ∧ ∀ i, na = some i → c.now.val + 60000 ≤ i.val := by
  have h6 : (60000#u64).val = 60000 := rfl
  cases (schedule_renewal_effect asRef cl inst c tg c').mp h with
  | none => exact ⟨none, rfl, fun _ e => nomatch e⟩
  | half _ _ _ h60 hi =>
    refine ⟨_, rfl, fun j e => ?_⟩
    obtain rfl := Option.some.inj e
    have := add_val hi
    have := (UScalar.le_equiv _ _).1 h60
    omega
  | least _ _ _ _ hi =>
    refine ⟨_, rfl, fun j e => ?_⟩
    obtain rfl := Option.some.inj e
    have := add_val hi
    omega
  | passed _ hi =>
    refine ⟨_, rfl, fun j e => ?_⟩
    obtain rfl := Option.some.inj e
    have := add_val hi
    omega

/-- `schedule_renewal` with no target clears the retransmission moment. -/
theorem schedule_renewal_none_eq (c : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal asRef cl inst c none = ok { c with next_at := none } :=
  (schedule_renewal_effect asRef cl inst c none _).mpr .none

/-- `schedule_renewal` toward a target within reach sets the moment half
the time left from now, at least 60 s. -/
theorem schedule_renewal_some_ok (c : Client B M V D W S OFFERS OUT) (tg : U64)
    (hn : c.now.val ≤ 2 ^ 62) :
    ∃ t, Client.schedule_renewal asRef cl inst c (some tg) = ok { c with next_at := some t } ∧
      t.val = c.now.val + max ((tg.val - c.now.val) / 2) 60000 := by
  have h60k : (60000#u64).val = 60000 := rfl
  have h2 : (2#u64).val = 2 := rfl
  by_cases hge : tg ≥ c.now
  · have hgev : c.now.val ≤ tg.val := (UScalar.le_equiv _ _).1 hge
    obtain ⟨left, hl, hlv⟩ := ok_of_spec (U64.sub_spec (x := tg) (y := c.now) hgev)
    obtain ⟨half, hh, hhv⟩ := ok_of_spec (U64.div_spec (x := left) (y := 2#u64) (by decide))
    have hhalf : half.val = (tg.val - c.now.val) / 2 := by rw [hhv, hlv.1, h2]
    by_cases h60 : half ≥ 60000#u64
    · have h60v : 60000 ≤ half.val := (UScalar.le_equiv _ _).1 h60
      obtain ⟨t, ht, htv⟩ := ok_of_spec (U64.add_spec (x := c.now) (y := half) (by scalar_tac))
      exact ⟨t, (schedule_renewal_effect asRef cl inst c _ _).mpr (.half hge hl hh h60 ht),
        by omega⟩
    · have h60v : half.val < 60000 := by
        have : ¬ (60000 ≤ half.val) := fun h => h60 ((UScalar.le_equiv _ _).2 h)
        omega
      obtain ⟨t, ht, htv⟩ :=
        ok_of_spec (U64.add_spec (x := c.now) (y := 60000#u64) (by scalar_tac))
      exact ⟨t, (schedule_renewal_effect asRef cl inst c _ _).mpr (.least hge hl hh h60 ht),
        by omega⟩
  · have hlt : tg.val < c.now.val := by
      have : ¬ (c.now.val ≤ tg.val) := fun h => hge ((UScalar.le_equiv _ _).2 h)
      omega
    obtain ⟨t, ht, htv⟩ := ok_of_spec (U64.add_spec (x := c.now) (y := 60000#u64) (by scalar_tac))
    exact ⟨t, (schedule_renewal_effect asRef cl inst c _ _).mpr (.passed hge ht), by omega⟩

end DhcpEffect

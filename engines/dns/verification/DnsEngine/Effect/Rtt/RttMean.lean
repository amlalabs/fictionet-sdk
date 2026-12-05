import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::rtt_mean`, the one place proofs read it

`rtt_mean` is the RTT estimate a UDP reply on `route` to the lookup in slot
`slot` gives: none for a slot out of range or with no sample
(`sole_send`); otherwise the sample `now - sent` (`rttMeanSample`, saturating),
averaged with the value remembered for the pair when there is one.
`rtt_mean_effect` states a run as `RttMeanRun`; it is the only proof that
unfolds `rtt.Dns.rtt_mean`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

variable {L S A C Q P X : Usize}

/-- The RTT sample of a transmission sent at `sent`: the time since, zero
when the clock is behind. -/
def rttMeanSample (s : Dns L S A C Q P X) (sent : U64) : U64 :=
  core.num.U64.saturating_sub s.now sent

/-- What a run of `rtt_mean` answered. -/
inductive RttMeanRun (s : Dns L S A C Q P X) (slot : Usize) (route : Route)
    (loc rem : Endpoint) : Option U64 → Prop
  | outside
      (big : slot ≥ L) :
      RttMeanRun s slot route loc rem none
  | noSample {p : Pending S A}
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (sole : rtt.sole_send p route = ok none) :
      RttMeanRun s slot route loc rem none
  | first {p : Pending S A} {sent : U64}
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (sole : rtt.sole_send p route = ok (some sent))
      (past : rtt.Dns.remembered s loc rem = ok none) :
      RttMeanRun s slot route loc rem (some (rttMeanSample s sent))
  | mean {p : Pending S A} {sent old sum half : U64}
      (inside : ¬ slot ≥ L)
      (read : Array.index_usize s.lookups.rows slot = ok p)
      (sole : rtt.sole_send p route = ok (some sent))
      (past : rtt.Dns.remembered s loc rem = ok (some old))
      (add : old + rttMeanSample s sent = ok sum)
      (halve : sum / 2#u64 = ok half) :
      RttMeanRun s slot route loc rem (some half)

private theorem rtt_mean_of_run {s : Dns L S A C Q P X} {slot : Usize} {route : Route}
    {loc rem : Endpoint} {o : Option U64} (run : RttMeanRun s slot route loc rem o) :
    rtt.Dns.rtt_mean s slot route loc rem = ok o := by
  cases run with
  | outside big =>
    unfold rtt.Dns.rtt_mean
    simp only [big, ↓reduceIte]
  | noSample inside read sole =>
    unfold rtt.Dns.rtt_mean
    simp only [inside, ↓reduceIte, read, bind_ok, bind_tc_ok, sole]
  | first inside read sole past =>
    unfold rtt.Dns.rtt_mean
    simp only [inside, ↓reduceIte, read, bind_ok, bind_tc_ok, sole, lift, past]
    rfl
  | mean inside read sole past add halve =>
    unfold rtt.Dns.rtt_mean
    simp only [rttMeanSample] at add
    simp only [inside, ↓reduceIte, read, bind_ok, bind_tc_ok, sole, lift, past, add, halve]

private theorem run_of_rtt_mean {s : Dns L S A C Q P X} {slot : Usize} {route : Route}
    {loc rem : Endpoint} {o : Option U64} (h : rtt.Dns.rtt_mean s slot route loc rem = ok o) :
    RttMeanRun s slot route loc rem o := by
  unfold rtt.Dns.rtt_mean at h
  by_cases big : slot ≥ L
  · simp only [big, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .outside big
  · simp only [big, ↓reduceIte] at h
    obtain ⟨p, read, h⟩ := bind_ok_inv h
    obtain ⟨so, sole, h⟩ := bind_ok_inv h
    cases so with
    | none =>
      simp only at h
      rw [← ok_inj h]
      exact .noSample big read sole
    | some sent =>
      simp only [lift, bind_ok, bind_tc_ok] at h
      obtain ⟨po, past, h⟩ := bind_ok_inv h
      cases po with
      | none =>
        simp only at h
        rw [← ok_inj h]
        exact .first big read sole past
      | some old =>
        simp only at h
        obtain ⟨sum, add, h⟩ := bind_ok_inv h
        obtain ⟨half, halve, h⟩ := bind_ok_inv h
        rw [← ok_inj h]
        exact .mean big read sole past add halve

/-- The effect lemma of `Dns::rtt_mean`. -/
theorem rtt_mean_effect (s : Dns L S A C Q P X) (slot : Usize) (route : Route)
    (loc rem : Endpoint) (o : Option U64) :
    rtt.Dns.rtt_mean s slot route loc rem = ok o ↔ RttMeanRun s slot route loc rem o :=
  ⟨run_of_rtt_mean, rtt_mean_of_run⟩

theorem rttMeanSample_val (s : Dns L S A C Q P X) (sent : U64) :
    (rttMeanSample s sent).val = s.now.val - sent.val := by
  have ha : s.now.val < 2 ^ 64 := by scalar_tac
  show (BitVec.ofNat 64 (max 0 (s.now.val - sent.val))).toNat = s.now.val - sent.val
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) ha)

end DnsEffect.Rtt

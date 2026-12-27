import FictionetLayerTcp.Groups.output_round_sent
import Library

/-! # `output::round_sent`, the one place proofs read it

`round_sent` advances the episode tracking fields of `SendCold` (`ep_seg_sent`,
`ep_last_seq`, `ep_min_until`, `ep_round_until`) from `rtt`, `min_rtt_sample`,
`start`, and `now`.

`round_sent_effect` states both RTT branches (smoothed RTT present, or fallback
to clamped `rto` maxed with `min_rtt`) as `RoundSentRun`. This is the only file
that unfolds `output.round_sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Minimum RTT sample in milliseconds (`0` when absent). -/
def roundMinRtt (minRttSample : Option U64) : U64 :=
  match minRttSample with
  | none => 0#u64
  | some r => r

/-- `rto` clamped to `seq.FAR` as `U64`. -/
def clampRto64 (rto : U128) : U64 :=
  if rto > UScalar.cast .U128 seq.FAR then seq.FAR else UScalar.cast .U64 rto

/-- Updated `SendCold` produced by `round_sent`. -/
abbrev roundSentCold (cold : conn.SendCold) (start minUntil roundUntil : U64) : conn.SendCold :=
  { cold with
    ep_seg_sent := core.num.U64.saturating_add cold.ep_seg_sent 1#u64,
    ep_last_seq := start,
    ep_min_until := minUntil,
    ep_round_until := roundUntil }

/-- What a run of `round_sent` answers. -/
inductive RoundSentRun (cold : conn.SendCold) (rtt : fictionet_core.rtt.Tcp)
    (minRttSample : Option U64) (start now : U64) : conn.SendCold → Prop
  | smoothed {srtt minUntil rtt1 roundUntil : U64}
      (srtt_ok : fictionet_core.rtt.Tcp.smoothed_rtt rtt = ok (some srtt))
      (min_until_ok : seq.max64 cold.ep_min_until
        (core.num.U64.saturating_add now (roundMinRtt minRttSample)) = ok minUntil)
      (rtt1_ok : seq.max64 srtt 1#u64 = ok rtt1)
      (round_until_ok : seq.max64 cold.ep_round_until
        (core.num.U64.saturating_add now rtt1) = ok roundUntil) :
      RoundSentRun cold rtt minRttSample start now (roundSentCold cold start minUntil roundUntil)
  | fallback {rto : U128} {roundRtt minUntil rtt1 roundUntil : U64}
      (no_srtt : fictionet_core.rtt.Tcp.smoothed_rtt rtt = ok none)
      (rto_ok : fictionet_core.rtt.Tcp.impl.rto rtt = ok rto)
      (round_rtt_ok : seq.max64 (clampRto64 rto) (roundMinRtt minRttSample) = ok roundRtt)
      (min_until_ok : seq.max64 cold.ep_min_until
        (core.num.U64.saturating_add now (roundMinRtt minRttSample)) = ok minUntil)
      (rtt1_ok : seq.max64 roundRtt 1#u64 = ok rtt1)
      (round_until_ok : seq.max64 cold.ep_round_until
        (core.num.U64.saturating_add now rtt1) = ok roundUntil) :
      RoundSentRun cold rtt minRttSample start now (roundSentCold cold start minUntil roundUntil)

/-- `RoundSentRun` is deterministic. -/
theorem RoundSentRun.det {cold : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {minRttSample : Option U64} {start now : U64} {r1 r2 : conn.SendCold}
    (h1 : RoundSentRun cold rtt minRttSample start now r1)
    (h2 : RoundSentRun cold rtt minRttSample start now r2) : r1 = r2 := by
  match h1, h2 with
  | .smoothed (srtt_ok := hs1) (min_until_ok := hm1) (rtt1_ok := hr1) (round_until_ok := hu1),
    .smoothed (srtt_ok := hs2) (min_until_ok := hm2) (rtt1_ok := hr2) (round_until_ok := hu2) =>
    rw [hs1, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rfl
  | .smoothed (srtt_ok := hs) .., .fallback (no_srtt := hn) ..
  | .fallback (no_srtt := hn) .., .smoothed (srtt_ok := hs) .. =>
    rw [hs, Result.ok.injEq] at hn; cases hn
  | .fallback (rto_ok := hrt1) (round_rtt_ok := hrr1) (min_until_ok := hm1)
      (rtt1_ok := hr1) (round_until_ok := hu1) ..,
    .fallback (rto_ok := hrt2) (round_rtt_ok := hrr2) (min_until_ok := hm2)
      (rtt1_ok := hr2) (round_until_ok := hu2) .. =>
    rw [hrt1, Result.ok.injEq] at hrt2; subst hrt2
    rw [hrr1, Result.ok.injEq] at hrr2; subst hrr2
    rw [hm1, Result.ok.injEq] at hm2; subst hm2
    rw [hr1, Result.ok.injEq] at hr2; subst hr2
    rw [hu1, Result.ok.injEq] at hu2; subst hu2
    rfl

private theorem clamp_rto64_step (rto : U128) :
    (if rto > UScalar.cast .U128 seq.FAR then ok seq.FAR else ok (UScalar.cast .U64 rto)) =
      ok (clampRto64 rto) := by
  unfold clampRto64
  split <;> rfl

theorem round_sent_to_run {cold : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {minRttSample : Option U64} {start now : U64} {out : conn.SendCold}
    (h : output.round_sent cold rtt minRttSample start now = ok out) :
    RoundSentRun cold rtt minRttSample start now out := by
  unfold output.round_sent at h
  obtain ⟨minRtt, hmin, h0⟩ := Library.bind_ok_inv h
  have hminEq : minRtt = roundMinRtt minRttSample := by
    cases minRttSample <;>
      (dsimp only [roundMinRtt] at hmin ⊢; exact (Library.ok_inj hmin).symm)
  subst hminEq
  obtain ⟨o, ho, h1⟩ := Library.bind_ok_inv h0
  cases o with
  | some srtt =>
    simp only [bind_ok, lift] at h1
    obtain ⟨minUntil, hm, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨rtt1, hr1, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨roundUntil, hru, hret⟩ := Library.bind_ok_inv h3
    have hout := Library.ok_inj hret
    subst hout
    exact .smoothed ho hm hr1 hru
  | none =>
    obtain ⟨roundRtt, hround, h2⟩ := Library.bind_ok_inv h1
    dsimp only at hround
    obtain ⟨rto, hrto, hround1⟩ := Library.bind_ok_inv hround
    simp only [lift, bind_ok] at hround1
    rw [clamp_rto64_step rto, bind_ok] at hround1
    simp only [lift, bind_ok] at h2
    obtain ⟨minUntil, hm, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨rtt1, hr1, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨roundUntil, hru, hret⟩ := Library.bind_ok_inv h4
    have hout := Library.ok_inj hret
    subst hout
    exact .fallback ho hrto hround1 hm hr1 hru

theorem round_sent_of_run {cold : conn.SendCold} {rtt : fictionet_core.rtt.Tcp}
    {minRttSample : Option U64} {start now : U64} {out : conn.SendCold}
    (run : RoundSentRun cold rtt minRttSample start now out) :
    output.round_sent cold rtt minRttSample start now = ok out := by
  unfold output.round_sent
  refine Library.bind_eq_ok.mpr ⟨roundMinRtt minRttSample, ?_, ?_⟩
  · cases minRttSample <;> rfl
  · match run with
    | .smoothed (srtt_ok := ho) (min_until_ok := hm) (rtt1_ok := hr1) (round_until_ok := hru) =>
      simp only [ho, lift, bind_ok]
      rw [hm, bind_ok, hr1, bind_ok, hru, bind_ok]
    | .fallback (no_srtt := ho) (rto_ok := hrto) (round_rtt_ok := hrr)
        (min_until_ok := hm) (rtt1_ok := hr1) (round_until_ok := hru) =>
      simp only [ho, hrto, lift, bind_ok]
      rw [clamp_rto64_step, bind_ok, hrr, bind_ok, hm, bind_ok, hr1, bind_ok, hru, bind_ok]

/-- The effect lemma of `round_sent`, the only proof that unfolds it. -/
theorem round_sent_effect (cold : conn.SendCold) (rtt : fictionet_core.rtt.Tcp)
    (minRttSample : Option U64) (start now : U64) (out : conn.SendCold) :
    output.round_sent cold rtt minRttSample start now = ok out ↔
      RoundSentRun cold rtt minRttSample start now out :=
  ⟨round_sent_to_run, round_sent_of_run⟩

end TcpEffect

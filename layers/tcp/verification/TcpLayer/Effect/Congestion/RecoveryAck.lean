import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::recovery_ack`, the one place proofs read it

`recovery_ack` handles a new acknowledgment while in fast recovery (RFC 6582
section 3.2 step 3; RFC 6675 section 5 steps A and B). It clears
`duplicate_acks`, then:
- on a full acknowledgment (`ack > recover`), deflates `cwnd` to `ssthresh` and
  exits fast recovery (`recovery := None`);
- on a partial acknowledgment with SACK repair, inflates `cwnd` by `mss` capped
  at `LARGEST_WINDOW`;
- on a partial acknowledgment with NewReno partial repair, deflates `cwnd` by
  `bytes` (saturating at zero) and adds back `mss` when `bytes ≥ mss`.

`recovery_ack_effect` states a run as `RecoveryAckRun`. It is the only proof
that unfolds `congestion.recovery_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The NewReno partial-ACK add-back: `mss` when `bytes ≥ mss`, else `0`. -/
def partialBack (bytes mss : U64) : U64 :=
  if mss.val ≤ bytes.val then mss else 0#u64

/-- What a run of `congestion::recovery_ack` answered. -/
inductive RecoveryAckRun (c : congestion.Congestion) (bytes ack : U64) :
    congestion.Congestion → Prop
  /-- Full acknowledgment (`ack > recover`): deflates `cwnd` to `ssthresh` and leaves fast recovery. -/
  | full (covered : c.recover.val < ack.val) :
      RecoveryAckRun c bytes ack
        { c with cwnd := c.ssthresh, duplicate_acks := 0#u64, recovery := .None }
  /-- Partial acknowledgment with SACK repair: inflates `cwnd` by `mss` capped at `LARGEST_WINDOW`. -/
  | partialSack {cwnd' : U64}
      (notFull : ack.val ≤ c.recover.val)
      (sack : c.repair = .Sack)
      (capped : seq.min64 (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64 = ok cwnd') :
      RecoveryAckRun c bytes ack { c with cwnd := cwnd', duplicate_acks := 0#u64 }
  /-- Partial acknowledgment with NewReno partial repair: deflates by `bytes` and adds back `partialBack`. -/
  | partialNewReno {deflated : U64}
      (notFull : ack.val ≤ c.recover.val)
      (partialRepair : c.repair = .Partial)
      (deflate : seq.sub0 c.cwnd bytes = ok deflated) :
      RecoveryAckRun c bytes ack
        { c with
          cwnd := core.num.U64.saturating_add deflated (partialBack bytes c.mss),
          duplicate_acks := 0#u64 }

/-- The effect lemma of `congestion::recovery_ack`, the only proof that unfolds it. -/
theorem recovery_ack_effect (c : congestion.Congestion) (bytes ack : U64)
    (out : congestion.Congestion) :
    congestion.recovery_ack c bytes ack = ok out ↔ RecoveryAckRun c bytes ack out := by
  unfold congestion.recovery_ack
  constructor
  · intro h
    by_cases hfull : c.recover.val < ack.val
    · have hfull' : ack > c.recover := hfull
      simp only [hfull', ↓reduceIte] at h
      cases Library.ok_inj h
      exact .full hfull
    · have hfull' : ¬ (ack > c.recover) := hfull
      simp only [hfull', ↓reduceIte] at h
      cases hrep : c.repair with
      | Sack =>
        simp only [hrep, bind_ok, ↓reduceIte, lift] at h
        rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h
        obtain ⟨cwnd', hcap, hok⟩ := Library.bind_ok_inv h
        cases Library.ok_inj hok
        have run := RecoveryAckRun.partialSack (bytes := bytes) (Nat.le_of_not_lt hfull) hrep hcap
        rwa [hrep] at run
      | Partial =>
        simp only [hrep, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hge : c.mss.val ≤ bytes.val
        · have hge' : bytes ≥ c.mss := hge
          simp only [hge', ↓reduceIte, bind_ok] at h
          obtain ⟨defl, hsub, h1⟩ := Library.bind_ok_inv h
          simp only [lift, bind_ok] at h1
          cases Library.ok_inj h1
          have hpb : partialBack bytes c.mss = c.mss := by simp [partialBack, hge]
          have run := RecoveryAckRun.partialNewReno (bytes := bytes) (Nat.le_of_not_lt hfull) hrep hsub
          rw [hrep, hpb] at run
          exact run
        · have hge' : ¬ (bytes ≥ c.mss) := hge
          simp only [hge', ↓reduceIte, bind_ok] at h
          obtain ⟨defl, hsub, h1⟩ := Library.bind_ok_inv h
          simp only [lift, bind_ok] at h1
          cases Library.ok_inj h1
          have hpb : partialBack bytes c.mss = 0#u64 := by simp [partialBack, hge]
          have run := RecoveryAckRun.partialNewReno (bytes := bytes) (Nat.le_of_not_lt hfull) hrep hsub
          rw [hrep, hpb] at run
          exact run
  · intro run
    cases run with
    | full covered =>
      have hfull' : ack > c.recover := covered
      simp only [hfull', ↓reduceIte]
    | partialSack notFull sack capped =>
      have hfull' : ¬ (ack > c.recover) := by show ¬ (c.recover.val < ack.val); omega
      simp only [hfull', ↓reduceIte, sack, bind_ok, lift]
      rw [congestion.LARGEST_WINDOW_eq, bind_ok, capped, bind_ok]
    | partialNewReno notFull partialRepair deflate =>
      have hfull' : ¬ (ack > c.recover) := by show ¬ (c.recover.val < ack.val); omega
      simp only [hfull', ↓reduceIte, partialRepair, bind_ok, Bool.false_eq_true]
      by_cases hge : c.mss.val ≤ bytes.val
      · have hge' : bytes ≥ c.mss := hge
        have hpb : partialBack bytes c.mss = c.mss := by simp [partialBack, hge]
        simp only [hge', ↓reduceIte, bind_ok, hpb]
        rw [deflate, bind_ok]
        simp only [lift, bind_ok]
      · have hge' : ¬ (bytes ≥ c.mss) := hge
        have hpb : partialBack bytes c.mss = 0#u64 := by simp [partialBack, hge]
        simp only [hge', ↓reduceIte, bind_ok, hpb]
        rw [deflate, bind_ok]
        simp only [lift, bind_ok]

end TcpEffect.Congestion

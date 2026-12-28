import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.HystartRound
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.Arrive.SampleOwnClock
import TcpLayer.Effect.Congestion.HystartSample

/-! # `Conn::sample_from_ack`, the one place proofs read it

The RTT sample of an ACK up to `ack` that advances SND.UNA. HyStart++ (RFC
9406 section 4.2) counts only ACKs past ISS + 1, the SYN (`passes`): such an
ACK first ends HyStart++'s round when it passes the round (`rounded`,
`hyRound`). Then this end's own clock is asked (`sample_own_clock`), even when
Timestamps were agreed. When it gives a sample, or there is no echo to read,
that is all (`own`); else, with Timestamps agreed (RFC 7323 section 4.1), the
echoed timestamp is sampled (`echoed`). Last, a sample taken on an ACK past
ISS + 1 is counted in HyStart++'s round (`sampled`, `hySampled`).

`sample_from_ack_effect` states a run as `SampleFromAckRun`; it is the only
proof that unfolds `arrive.Conn.sample_from_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after HyStart++'s round on an ACK up to `ack`, when the ACK counts (`pass`). -/
def rounded (x : conn.Conn B E) (ack : U64) (pass : Bool) : conn.Conn B E :=
  { x with incarnation := { x.incarnation with
      congestion := if pass then Congestion.hyRound x.incarnation.congestion ack x.incarnation.send.max
        else x.incarnation.congestion } }

/-- The row `y` after HyStart++ counts the sample `r` of an ACK that counts (`pass`), if one
was taken (`r ≠ NO_RTT`). -/
def sampled (y : conn.Conn B E) (pass : Bool) (r : U64) : conn.Conn B E :=
  if pass && (r != congestion.NO_RTT) then
    { y with incarnation := { y.incarnation with
        congestion := Congestion.hySampled y.incarnation.congestion r } }
  else y

/-- A run of `sample_from_ack`. `i` is ISS + 1: the ACK counts for HyStart++ when it passes
`i`. -/
inductive SampleFromAckRun (x : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64) :
    conn.Conn B E → Prop
  /-- This end's own clock gives the sample, or the ACK carries no echo to read. -/
  | own {i r : U64} {y : conn.Conn B E}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (sample : arrive.Conn.sample_own_clock iR iM eR eM (rounded x ack (decide (ack > i))) una ack
        = ok (r, y))
      (done : r ≠ congestion.NO_RTT ∨ x.incarnation.agreed.stamps = .Off ∨ stamps = none) :
      SampleFromAckRun x stamps una ack (sampled y (decide (ack > i)) r)
  /-- It gives none, Timestamps were agreed and the ACK carries an echo: that is sampled. -/
  | echoed {i r : U64} {value echo : U32} {y z : conn.Conn B E}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (none : arrive.Conn.sample_own_clock iR iM eR eM (rounded x ack (decide (ack > i))) una ack
        = ok (congestion.NO_RTT, y))
      (on : x.incarnation.agreed.stamps = .On)
      (carried : stamps = some (value, echo))
      (sample : arrive.Conn.sample iR iM eR eM y echo = ok (r, z)) :
      SampleFromAckRun x stamps una ack (sampled z (decide (ack > i)) r)

/-- The round step of `sample_from_ack`. -/
theorem round_step (x : conn.Conn B E) (ack i : U64) :
    (if ack > i then congestion.hystart_round x.incarnation.congestion ack x.incarnation.send.max
      else ok x.incarnation.congestion) =
      ok (rounded x ack (decide (ack > i))).incarnation.congestion := by
  unfold rounded
  by_cases p : ack > i
  · simp only [p, ↓reduceIte, decide_true, Congestion.hystart_round_eq]
  · simp only [p, ↓reduceIte, decide_false, Bool.false_eq_true]

/-- The row the round step leaves is `rounded`. -/
theorem rounded_row (x : conn.Conn B E) (ack : U64) (pass : Bool) :
    ({ x with incarnation := { x.incarnation with
        congestion := (rounded x ack pass).incarnation.congestion } } : conn.Conn B E) =
      rounded x ack pass := rfl

/-- The last step of `sample_from_ack`: HyStart++ counts a sample taken. -/
theorem sampled_step (y : conn.Conn B E) (pass : Bool) (r : U64) :
    (if pass && (r != congestion.NO_RTT) then do
        let c1 ← congestion.hystart_sample y.incarnation.congestion r
        ok { y with incarnation := { y.incarnation with congestion := c1 } }
      else ok y) = ok (sampled y pass r) := by
  unfold sampled
  split
  · rw [Congestion.hystart_sample_eq, bind_ok]
  · rfl

/-- What follows this end's own clock, which gave `r` and the row `y`: the echo when `r` is no
sample, and HyStart++'s count. -/
private def echoStep (pass : Bool) (stamps : Option (U32 × U32)) (r : U64) (y : conn.Conn B E) :
    Result (conn.Conn B E) :=
  match y.incarnation.agreed.stamps, stamps with
  | .On, some (_, echo) =>
    if r = congestion.NO_RTT then do
      let p ← arrive.Conn.sample iR iM eR eM y echo
      ok (sampled p.2 pass p.1)
    else ok (sampled y pass r)
  | _, _ => ok (sampled y pass r)

/-- What the translation computes: HyStart++'s round, this end's own clock, and the echo when
that gave no sample. -/
private theorem sample_from_ack_eq (x : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64) :
    arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = (do
      let i ← x.incarnation.send.iss + 1#u64
      let p ← arrive.Conn.sample_own_clock iR iM eR eM (rounded x ack (decide (ack > i))) una ack
      echoStep iR iM eR eM (decide (ack > i)) stamps p.1 p.2) := by
  unfold arrive.Conn.sample_from_ack
  refine congrArg (fun k => Std.bind (x.incarnation.send.iss + 1#u64) k) (funext fun i => ?_)
  rw [round_step, bind_ok, rounded_row]
  refine congrArg (fun k => Std.bind
    (arrive.Conn.sample_own_clock iR iM eR eM (rounded x ack (decide (ack > i))) una ack) k)
    (funext fun ⟨r, y⟩ => ?_)
  have same {st : conn.Stamps} (h : y.incarnation.agreed.stamps = st) :
      ({ y with incarnation := { y.incarnation with
          agreed := { y.incarnation.agreed with stamps := st } } } : conn.Conn B E) = y := by
    subst h; rfl
  simp only [uncurry_apply_pair, echoStep]
  cases on : y.incarnation.agreed.stamps with
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, same on,
      sampled_step]
  | On =>
    cases stamps with
    | none =>
      simp only [bind_ok, uncurry_apply_pair, same on, ite_self, sampled_step]
    | some p =>
      by_cases none : r = congestion.NO_RTT
      · obtain ⟨_, echo⟩ := p
        simp only [bind_ok, uncurry_apply_pair, none, decide_true, Bool.and_true, ↓reduceIte, same on]
        simp only [sampled_step]
        exact (Aeneas.Std.bind_assoc _ _ _).trans
          (congrArg (fun k => Std.bind (arrive.Conn.sample iR iM eR eM y echo) k)
            (funext fun ⟨_, _⟩ => by rw [uncurry_apply_pair, bind_ok, uncurry_apply_pair]))
      · simp only [bind_ok, uncurry_apply_pair, none, decide_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, same on, sampled_step]

/-- The effect lemma of `Conn::sample_from_ack`. -/
theorem sample_from_ack_effect (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64) :
    arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d ↔
      SampleFromAckRun iR iM eR eM x stamps una ack d := by
  have agreed {pass : Bool} {r : U64} {y : conn.Conn B E}
      (h : arrive.Conn.sample_own_clock iR iM eR eM (rounded x ack pass) una ack = ok (r, y)) :
      y.incarnation.agreed.stamps = x.incarnation.agreed.stamps := by
    obtain ⟨_, _, _, rfl⟩ := sample_own_clock_changes iR iM eR eM _ _ _ _ _ h
    rfl
  rw [sample_from_ack_eq]
  constructor
  · intro h
    obtain ⟨i, first, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨r, y⟩, own, h⟩ := Library.bind_ok_inv h
    dsimp only [echoStep] at h
    rw [agreed own] at h
    cases on : x.incarnation.agreed.stamps with
    | Off =>
      rw [on] at h
      cases Library.ok_inj h
      exact .own first own (.inr (.inl on))
    | On =>
      rw [on] at h
      cases stamps with
      | none =>
        cases Library.ok_inj h
        exact .own first own (.inr (.inr rfl))
      | some carried =>
        dsimp only at h
        split at h
        · rename_i none
          obtain ⟨⟨r', z⟩, sample, h⟩ := Library.bind_ok_inv h
          cases Library.ok_inj h
          exact .echoed first (none ▸ own) on rfl sample
        · rename_i some
          cases Library.ok_inj h
          exact .own first own (.inl some)
  · intro run
    cases run with
    | own first sample done =>
      rw [first, bind_ok, sample, bind_ok]
      dsimp only [echoStep]
      rw [agreed sample]
      split
      · rename_i on
        rw [ite_eq_right (done.resolve_right (by simp [on]))]
      · rfl
    | echoed first none on carried sample =>
      subst carried
      rw [first, bind_ok, none, bind_ok]
      dsimp only [echoStep]
      rw [agreed none, on]
      simp only [↓reduceIte, sample, bind_ok]

/-- The congestion state after an ACK up to `ack`, with SND.NXT at `next`: unchanged when the
ACK does not count (`pass` false); else HyStart++'s round, then the ACK's RTT sample `r` of
`elapsed` ms if one was taken. -/
def hyAcked (c : congestion.Congestion) (ack next : U64) (pass : Bool) (r : Option U64) :
    congestion.Congestion :=
  if pass then
    match r with
    | none => Congestion.hyRound c ack next
    | some elapsed => Congestion.hySampled (Congestion.hyRound c ack next) elapsed
  else c

/-- What a run does to the congestion state: nothing when the ACK does not pass ISS + 1;
else HyStart++'s round, then the sample if one was taken. -/
theorem sample_from_ack_congestion (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d) :
    ∃ p r, d.incarnation.congestion =
      hyAcked x.incarnation.congestion ack x.incarnation.send.max p r := by
  have counted {y : conn.Conn B E} (pass : Bool) (r : U64)
      (kept : y.incarnation.congestion = (rounded x ack pass).incarnation.congestion) :
      ∃ p q, (sampled y pass r).incarnation.congestion =
        hyAcked x.incarnation.congestion ack x.incarnation.send.max p q := by
    unfold sampled
    split
    · rename_i taken
      rw [Bool.and_eq_true] at taken
      exact ⟨true, some r, by rw [kept, taken.1]; rfl⟩
    · exact ⟨pass, none, by rw [kept]; cases pass <;> rfl⟩
  cases (sample_from_ack_effect iR iM eR eM x d stamps una ack).mp h with
  | own _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_own_clock_changes iR iM eR eM _ _ _ _ _ sample
    exact counted _ _ rfl
  | echoed _ none _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_own_clock_changes iR iM eR eM _ _ _ _ _ none
    obtain ⟨_, _, _, rfl⟩ := sample_changes iR iM eR eM _ _ _ _ sample
    exact counted _ _ rfl

/-- Only ssthresh and the HyStart++ state change, ssthresh never rises, and
when it changes HyStart++ has ended in congestion avoidance at cwnd. -/
theorem hyAcked_frame (c : congestion.Congestion) (ack next : U64) (pass : Bool) (r : Option U64) :
    hyAcked c ack next pass r =
      { c with ssthresh := (hyAcked c ack next pass r).ssthresh,
               hystart := (hyAcked c ack next pass r).hystart } ∧
    ((hyAcked c ack next pass r).ssthresh = c.ssthresh ∨
      ((hyAcked c ack next pass r).ssthresh = c.cwnd ∧ Congestion.hyStartOn c = true)) := by
  cases pass with
  | false => exact ⟨rfl, Or.inl rfl⟩
  | true =>
  have fr := Congestion.hyRound_frame c ack next
  have ss := Congestion.hyRound_ssthresh c ack next
  cases r with
  | none => exact ⟨fr, ss⟩
  | some e =>
    show Congestion.hySampled (Congestion.hyRound c ack next) e = _ ∧ _
    have sf := Congestion.hySampled_frame (Congestion.hyRound c ack next) e
    set s := Congestion.hySampled (Congestion.hyRound c ack next) e with hs
    set h := Congestion.hyRound c ack next with hh
    have hss : s.ssthresh = h.ssthresh := by rw [sf]
    refine ⟨?_, (by rw [hss]; exact ss :
      s.ssthresh = c.ssthresh ∨ (s.ssthresh = c.cwnd ∧ Congestion.hyStartOn c = true))⟩
    calc s = { h with hystart := s.hystart } := sf
      _ = { c with ssthresh := s.ssthresh, hystart := s.hystart } := by
          rw [hss]
          conv_lhs => rw [fr]

/-- What `sample_from_ack` changes: the RTT estimator, the least sample, Karn's timer, and
the congestion state, of which HyStart++ changes ssthresh and its own state only
(`hyAcked_frame`). -/
theorem sample_from_ack_changes (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (una ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
      incarnation.congestion := d.incarnation.congestion } := by
  cases (sample_from_ack_effect iR iM eR eM x d stamps una ack).mp h with
  | own _ sample =>
    obtain ⟨t, m, k, rfl⟩ := sample_own_clock_changes iR iM eR eM _ _ _ _ _ sample
    unfold sampled
    split <;> exact ⟨t, m, k, rfl⟩
  | echoed _ none _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_own_clock_changes iR iM eR eM _ _ _ _ _ none
    obtain ⟨t, m, _, rfl⟩ := sample_changes iR iM eR eM _ _ _ _ sample
    unfold sampled
    split <;> exact ⟨t, m, _, rfl⟩

/-- While HyStart++ is off, `hyAcked` changes nothing. -/
theorem hyAcked_of_off (c : congestion.Congestion) (ack next : U64) (pass : Bool) (r : Option U64)
    (off : Congestion.hyStartOn c = false) :
    hyAcked c ack next pass r = c := by
  unfold hyAcked
  cases pass with
  | false => rfl
  | true =>
  simp only [↓reduceIte]
  rw [Congestion.hyRound_of_off c ack next off]
  cases r with
  | none => rfl
  | some e =>
    show Congestion.hySampled c e = c
    unfold Congestion.hySampled
    simp [off]

end TcpEffect

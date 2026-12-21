import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.HystartRound
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.Congestion.HystartSample

/-! # `Conn::sample_from_ack`, the one place proofs read it

The RTT sample of an ACK up to `ack` that advances SND.UNA. HyStart++ (RFC
9406 section 4.2) counts only ACKs past ISS + 1, the SYN (`passes`): such an
ACK first ends HyStart++'s round when it passes the round (`rounded`,
`hyRound`). Then, when the timed segment is covered (`karn.active` and `ack ≥
karn.seq`) and it was never resent, Karn's own-clock sample is taken (`timed`,
RFC 6298 section 3), even when Timestamps were agreed. Only otherwise, with
Timestamps agreed (RFC 7323 section 4.1), the echoed timestamp is sampled
(`echoed`) when the ACK carries one (`unechoed` when not), and nothing is
sampled without Timestamps (`untimed`). Last, a sample taken on an ACK past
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
inductive SampleFromAckRun (x : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) :
    conn.Conn B E → Prop
  /-- Covered once-sent segment: Karn's own-clock sample. -/
  | timed {i r : U64} {y : conn.Conn B E}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (active : x.incarnation.karn.active = true)
      (reached : x.incarnation.karn.seq ≤ ack)
      (sample : arrive.Conn.sample_karn iR iM eR eM (rounded x ack (decide (ack > i))) = ok (r, y)) :
      SampleFromAckRun x stamps ack (sampled y (decide (ack > i)) r)
  /-- No covered Karn marker, Timestamps agreed, and an echo carried: the echo is sampled. -/
  | echoed {i r : U64} {value echo : U32} {y : conn.Conn B E}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (on : x.incarnation.agreed.stamps = .On)
      (carried : stamps = some (value, echo))
      (sample : arrive.Conn.sample iR iM eR eM (rounded x ack (decide (ack > i))) echo = ok (r, y)) :
      SampleFromAckRun x stamps ack (sampled y (decide (ack > i)) r)
  /-- No covered Karn marker, Timestamps agreed, and no echo: no sample. -/
  | unechoed {i : U64}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (on : x.incarnation.agreed.stamps = .On) (none : stamps = none) :
      SampleFromAckRun x stamps ack (rounded x ack (decide (ack > i)))
  /-- No covered Karn marker and no Timestamps: no sample. -/
  | untimed {i : U64}
      (first : x.incarnation.send.iss + 1#u64 = ok i)
      (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq)
      (off : x.incarnation.agreed.stamps = .Off) :
      SampleFromAckRun x stamps ack (rounded x ack (decide (ack > i)))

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

/-- No sample: HyStart++ counts nothing. -/
theorem sampled_none (y : conn.Conn B E) (pass : Bool) : sampled y pass congestion.NO_RTT = y := by
  unfold sampled
  simp

/-- The row the stamps step leaves, on the rounded row, is the rounded row. -/
theorem stamped_row (x : conn.Conn B E) (ack : U64) (pass : Bool) (st : conn.Stamps)
    (h : x.incarnation.agreed.stamps = st) :
    ({ x with incarnation := { x.incarnation with
        agreed := { x.incarnation.agreed with stamps := st },
        congestion := (rounded x ack pass).incarnation.congestion } } : conn.Conn B E) =
      rounded x ack pass := by
  subst h
  rfl

/-- The effect lemma of `Conn::sample_from_ack`. -/
theorem sample_from_ack_effect (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64) :
    arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d ↔
      SampleFromAckRun iR iM eR eM x stamps ack d := by
  unfold arrive.Conn.sample_from_ack
  constructor
  · intro h
    obtain ⟨i, first, h⟩ := Library.bind_ok_inv h
    rw [round_step, bind_ok, rounded_row] at h
    obtain ⟨⟨y, r⟩, hs, h⟩ := Library.bind_ok_inv h
    change (if (decide (ack > i) && (r != congestion.NO_RTT)) = true then _ else _) = ok d at h
    rw [sampled_step] at h
    obtain rfl := Library.ok_inj h
    by_cases go : (x.incarnation.karn.active && (ack >= x.incarnation.karn.seq)) = true
    · simp only [go, ↓reduceIte] at hs
      obtain ⟨⟨r1, y1⟩, hk, hs⟩ := Library.bind_ok_inv hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hs)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at go
      exact .timed first go.1 go.2 hk
    · have go' := go
      simp only [Bool.not_eq_true] at go'
      simp only [go', Bool.false_eq_true, ↓reduceIte] at hs
      have skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at go
        cases ha : x.incarnation.karn.active
        · exact Or.inl rfl
        · right
          have h1 := go ha
          have : ¬ x.incarnation.karn.seq.val ≤ ack.val := h1
          show ack.val < x.incarnation.karn.seq.val
          omega
      cases hst : x.incarnation.agreed.stamps with
      | On =>
        simp only [hst, bind_ok] at hs
        cases stamps with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hs)
          rw [sampled_none, stamped_row x ack _ .On hst]
          exact .unechoed first skip hst rfl
        | some p =>
          obtain ⟨value, echo⟩ := p
          dsimp only at hs
          obtain ⟨⟨r1, y1⟩, hk, hs⟩ := Library.bind_ok_inv hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hs)
          rw [stamped_row x ack _ .On hst] at hk
          exact .echoed first skip hst rfl hk
      | Off =>
        simp only [hst, bind_ok] at hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hs)
        rw [sampled_none, stamped_row x ack _ .Off hst]
        exact .untimed first skip hst
  · intro run
    have notTimed : ∀ (skip : x.incarnation.karn.active = false ∨ ack < x.incarnation.karn.seq),
        ¬ (x.incarnation.karn.active && (ack >= x.incarnation.karn.seq)) = true := by
      intro skip go
      simp only [Bool.and_eq_true, decide_eq_true_eq] at go
      rcases skip with s | s
      · rw [go.1] at s; cases s
      · have : ack.val < x.incarnation.karn.seq.val := s
        have : x.incarnation.karn.seq.val ≤ ack.val := go.2
        omega
    have step : ∀ {α β : Type} {m : Result α} {f : α → Result β} {v : α} {w : β},
        m = ok v → f v = ok w → (do let a ← m; f a) = ok w := by
      intro α β m f v w hm hf
      rw [hm, bind_ok]
      exact hf
    cases run with
    | @timed i r y first active reached sample =>
      have go : (x.incarnation.karn.active && (ack >= x.incarnation.karn.seq)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨active, reached⟩
      refine step first (step (round_step x ack i) (step (v := (y, r)) ?_ ?_))
      · simp only [go, ↓reduceIte]
        exact step sample rfl
      · exact sampled_step y (decide (ack > i)) r
    | @echoed i r value echo y first skip on carried sample =>
      subst carried
      have go := notTimed skip
      simp only [Bool.not_eq_true] at go
      refine step first (step (round_step x ack i) (step (v := (y, r)) ?_ ?_))
      · simp only [go, Bool.false_eq_true, ↓reduceIte]
        refine step (v := (conn.Stamps.On, true)) (by rw [on]) ?_
        show (do let (rtt1, self2) ← arrive.Conn.sample iR iM eR eM _ echo; ok (self2, rtt1)) = _
        exact step ((congrArg (fun z => arrive.Conn.sample iR iM eR eM z echo)
          (stamped_row x ack (decide (ack > i)) .On on)).trans sample) rfl
      · exact sampled_step y (decide (ack > i)) r
    | @unechoed i first skip on none =>
      subst none
      have go := notTimed skip
      simp only [Bool.not_eq_true] at go
      refine step first (step (round_step x ack i)
        (step (v := (rounded x ack (decide (ack > i)), congestion.NO_RTT)) ?_ ?_))
      · simp only [go, Bool.false_eq_true, ↓reduceIte]
        refine step (v := (conn.Stamps.On, true)) (by rw [on]) ?_
        exact congrArg (fun z => (ok (z, congestion.NO_RTT) : Result (conn.Conn B E × U64)))
          (stamped_row x ack (decide (ack > i)) .On on)
      · exact (sampled_step (rounded x ack (decide (ack > i))) (decide (ack > i))
          congestion.NO_RTT).trans (by rw [sampled_none])
    | @untimed i first skip off =>
      have go := notTimed skip
      simp only [Bool.not_eq_true] at go
      refine step first (step (round_step x ack i)
        (step (v := (rounded x ack (decide (ack > i)), congestion.NO_RTT)) ?_ ?_))
      · simp only [go, Bool.false_eq_true, ↓reduceIte]
        refine step (v := (conn.Stamps.Off, false)) (by rw [off]) ?_
        exact congrArg (fun z => (ok (z, congestion.NO_RTT) : Result (conn.Conn B E × U64)))
          (stamped_row x ack (decide (ack > i)) .Off off)
      · exact (sampled_step (rounded x ack (decide (ack > i))) (decide (ack > i))
          congestion.NO_RTT).trans (by rw [sampled_none])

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

/-- What a run does to the row `y` a sample left on the rounded row: the congestion state is
`hyAcked`. -/
theorem sampled_congestion (x y : conn.Conn B E) (ack : U64) (pass : Bool) (r : U64)
    (kept : y.incarnation.congestion = (rounded x ack pass).incarnation.congestion) :
    ∃ p q, (sampled y pass r).incarnation.congestion =
      hyAcked x.incarnation.congestion ack x.incarnation.send.max p q := by
  unfold sampled
  cases pass with
  | false =>
    refine ⟨false, none, ?_⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [kept]
    rfl
  | true =>
    by_cases taken : (r != congestion.NO_RTT) = true
    · refine ⟨true, some r, ?_⟩
      simp only [taken, Bool.true_and, ↓reduceIte]
      show Congestion.hySampled y.incarnation.congestion r = _
      rw [kept]
      rfl
    · refine ⟨true, none, ?_⟩
      simp only [taken, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [kept]
      rfl

/-- The congestion state of the rounded row is `hyAcked`. -/
theorem rounded_congestion (x : conn.Conn B E) (ack : U64) (pass : Bool) :
    ∃ p q, (rounded x ack pass).incarnation.congestion =
      hyAcked x.incarnation.congestion ack x.incarnation.send.max p q := by
  have := sampled_congestion x (rounded x ack pass) ack pass congestion.NO_RTT rfl
  rwa [sampled_none] at this

/-- What a run does to the congestion state: nothing when the ACK does not pass ISS + 1;
else HyStart++'s round, then the sample if one was taken. -/
theorem sample_from_ack_congestion (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ p r, d.incarnation.congestion =
      hyAcked x.incarnation.congestion ack x.incarnation.send.max p r := by
  cases (sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | timed _ _ _ sample =>
    exact sampled_congestion x _ ack _ _ (sample_karn_congestion iR iM eR eM _ _ _ sample)
  | echoed _ _ _ _ sample =>
    exact sampled_congestion x _ ack _ _ (sample_congestion iR iM eR eM _ _ _ _ sample)
  | unechoed | untimed => exact rounded_congestion x ack _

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
theorem sample_from_ack_changes (x d : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (h : arrive.Conn.sample_from_ack iR iM eR eM x stamps ack = ok d) :
    ∃ t m k, d = { x with
      incarnation.rtt := t, incarnation.min_rtt_sample := m, incarnation.karn := k,
      incarnation.congestion := d.incarnation.congestion } := by
  cases (sample_from_ack_effect iR iM eR eM x d stamps ack).mp h with
  | timed _ _ _ sample =>
    obtain ⟨t, m, s, rfl⟩ := sample_karn_changes iR iM eR eM _ _ _ sample
    unfold sampled
    split <;> exact ⟨t, m, _, rfl⟩
  | echoed _ _ _ _ sample =>
    obtain ⟨t, m, s, rfl⟩ := sample_changes iR iM eR eM _ _ _ _ sample
    unfold sampled
    split <;> exact ⟨t, m, _, rfl⟩
  | unechoed => exact ⟨_, _, _, rfl⟩
  | untimed => exact ⟨_, _, _, rfl⟩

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

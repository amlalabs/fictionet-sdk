import IpEngineSpec

/-!
# The ICMPv6 error rate limit over a trace

RFC 4443 2.4(f): "an IPv6 node MUST limit the rate of ICMPv6 error messages it
originates". The protocol spec states the limit over the times errors leave
(`FictionetSpec.Ip.Icmp6RateLimited`): in every window of `w` seconds at most
`burst + perSecond * w` errors. The engine states it as a token bucket
(`Machine.errorCredit`, `ErrorAction`, `Machine.tick`).

This file joins the two. `Trace` is a run of the engine with the time of every
ICMPv6 error it originated. `trace_limited` proves the protocol's limit for
every trace from a full bucket, and `Obligations.rate_limited` proves it for
everything an implementation that meets `Interface.Obligations` does from its
start.
-/

namespace IpSpec

open FictionetSpec.Ip (Icmp6RateLimited)

/-- The ICMPv6 errors waiting in the engine's semantic output queue. -/
def errors6 (s : Machine) : Nat := (s.icmpTransmitted.filter IcmpOutgoing.error6).length

/-- The ICMPv6 errors a step originated. Origination appends to the queue;
the only steps that shorten it (`Transition.emitIcmp4` and the other emit
rules) originate nothing, and there the difference is zero. -/
def originated (s s' : Machine) : Nat := errors6 s' - errors6 s

/-! ## Receiving leaves the bucket and the queue alone -/

/-- The rate-limit state: the bucket and the queue of originated messages. -/
def SameBucket (s s' : Machine) : Prop :=
  s'.errorCredit = s.errorCredit ∧ s'.icmpTransmitted = s.icmpTransmitted

theorem SameBucket.trans {a b c : Machine} (ab : SameBucket a b) (bc : SameBucket b c) :
    SameBucket a c :=
  ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

@[simp] theorem emit_credit (s : Machine) (o : Output) :
    (s.emit o).errorCredit = s.errorCredit := rfl
@[simp] theorem emit_icmp (s : Machine) (o : Output) :
    (s.emit o).icmpTransmitted = s.icmpTransmitted := rfl
@[simp] theorem drop_credit (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).errorCredit = s.errorCredit := rfl
@[simp] theorem drop_icmp (s : Machine) (r : Reason) (p : List UInt8) :
    (s.drop r p).icmpTransmitted = s.icmpTransmitted := rfl
@[simp] theorem report_credit (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).errorCredit = s.errorCredit := by
  unfold Machine.report; split <;> rfl
@[simp] theorem report_icmp (s : Machine) (a : Bool) (r : Report) :
    (s.report a r).icmpTransmitted = s.icmpTransmitted := by
  unfold Machine.report; split <;> rfl
@[simp] theorem put_credit (s : Machine) (k : Key) (v : Option Reassembly) :
    (s.put k v).errorCredit = s.errorCredit := rfl
@[simp] theorem put_icmp (s : Machine) (k : Key) (v : Option Reassembly) :
    (s.put k v).icmpTransmitted = s.icmpTransmitted := rfl
@[simp] theorem deliver_credit (s : Machine) (d : Delivery) :
    (s.deliver d).errorCredit = s.errorCredit := rfl
@[simp] theorem deliver_icmp (s : Machine) (d : Delivery) :
    (s.deliver d).icmpTransmitted = s.icmpTransmitted := rfl

theorem put_bucket (s : Machine) (k : Key) (v : Option Reassembly) :
    SameBucket s (s.put k v) := ⟨rfl, rfl⟩

theorem dispatch4_bucket {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : SameBucket s s' := by
  cases d <;> exact ⟨by simp, by simp⟩

theorem dispatch6_bucket {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    SameBucket s s' := by
  cases d <;> exact ⟨by simp, by simp⟩

theorem receive4_bucket {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : SameBucket s s' := by
  cases h with
  | whole =>
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
      · subst h1; exact dispatch4_bucket (by assumption)
      · subst h1
        exact (put_bucket s (key4 p) none).trans (dispatch4_bucket (by assumption))
  | finish =>
      rename_i dispatch
      exact (put_bucket s (key4 p) none).trans (dispatch4_bucket dispatch)
  | _ => exact ⟨by simp, by simp⟩

theorem receive6_bucket {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') :
    SameBucket s s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_bucket dispatch
  | atomic => rename_i ih; exact ih
  | finish => rename_i ih; exact (put_bucket _ _ none).trans ih
  | _ => exact ⟨by simp, by simp⟩

/-! ## What ICMP processing spends -/

/-- Handling a received ICMP message spends nothing and originates no ICMPv6
error: an Echo Reply is not an error, and RFC 4443 2.4(e.1) forbids an error
about an error. -/
theorem reportReceived_bucket (cfg : Config) (s : Machine) (c : Control) :
    (reportReceived cfg s c).credit = none ∧ (reportReceived cfg s c).outgoing = [] := by
  unfold reportReceived
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem icmpAction_bucket {cfg : Config} {s : Machine} {c : Control} {e : IcmpEffect}
    (a : IcmpAction cfg s c e) :
    e.credit = none ∧ e.outgoing.filter IcmpOutgoing.error6 = [] := by
  cases a with
  | error4 =>
      exact ⟨(reportReceived_bucket cfg s c).1, by simp [(reportReceived_bucket cfg s c).2]⟩
  | error6 =>
      exact ⟨(reportReceived_bucket cfg s c).1, by simp [(reportReceived_bucket cfg s c).2]⟩
  | _ => simp [echoReply4, echoReply6, IcmpOutgoing.error6]

theorem error6_kind (kind code pointer : Nat) (quote source destination options : List UInt8)
    (tos hop : Nat) (fragment : Bool) :
    (⟨source, destination, tos, hop, options,
      .v6 (match kind with
        | 1 => .destinationUnreachable (BitVec.ofNat 8 code) quote
        | 2 => .packetTooBig (BitVec.ofNat 32 pointer) quote
        | 3 => .timeExceeded (BitVec.ofNat 8 code) quote
        | _ => .parameterProblem (BitVec.ofNat 8 code) (BitVec.ofNat 32 pointer) quote),
      fragment⟩ : IcmpOutgoing).error6 = true := by
  match kind with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem errorMessage_error6 (r : Report) (quote source destination options : List UInt8)
    (tos hop : Nat) (fragment : Bool) :
    (⟨source, destination, tos, hop, options, errorMessage r quote, fragment⟩ :
      IcmpOutgoing).error6 = r.ipv6 := by
  unfold errorMessage
  cases r.ipv6
  · simp [IcmpOutgoing.error6]
  · simp only [ite_true]
    exact error6_kind r.kind r.code r.pointer quote source destination options tos hop fragment

/-- RFC 4443 2.4(f): every ICMPv6 error the engine originates takes one whole
token that is there. Nothing else changes the bucket. -/
theorem errorAction_bucket {cfg : Config} {s : Machine} {r : Report} {e : IcmpEffect}
    (a : ErrorAction cfg s r e) :
    e.credit.getD s.errorCredit + 1000 * (e.outgoing.filter IcmpOutgoing.error6).length =
      s.errorCredit := by
  cases a with
  | send source quote sourceValid enabled credit quoted bounded =>
      cases family : r.ipv6
      · simp [errorMessage_error6, family]
      · have room := credit family
        simp only [List.filter_cons, errorMessage_error6, family, ite_true, List.filter_nil,
          List.length_singleton, Option.getD_some]
        omega
  | limited => simp
  | disabled => simp
  | noSource => simp

/-- Draining the internal ICMP work of one input: the bucket pays 1000 for
each ICMPv6 error added to the queue, and the queue only grows. -/
theorem drain_bucket {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s') :
    errors6 s ≤ errors6 s' ∧
    s'.errorCredit + 1000 * (errors6 s' - errors6 s) = s.errorCredit := by
  induction h with
  | done => simp
  | control s after c rest effect head action drain ih =>
      obtain ⟨free, quiet⟩ := icmpAction_bucket action
      have queue : errors6 (effect.apply { s with controls := rest }) = errors6 s := by
        simp [errors6, IcmpEffect.apply, List.filter_append, quiet]
      have credit : (effect.apply { s with controls := rest }).errorCredit = s.errorCredit := by
        simp [IcmpEffect.apply, free]
      rw [queue, credit] at ih
      exact ih
  | error s after r rest effect head action drain ih =>
      have spent := errorAction_bucket action
      have queue : errors6 (effect.apply { s with errors := rest }) =
          errors6 s + (effect.outgoing.filter IcmpOutgoing.error6).length := by
        simp [errors6, IcmpEffect.apply, List.filter_append]
      have credit : (effect.apply { s with errors := rest }).errorCredit =
          effect.credit.getD s.errorCredit := rfl
      rw [queue, credit] at ih
      omega

theorem errors6_rest {s : Machine} {o : IcmpOutgoing} {rest : List IcmpOutgoing}
    (head : s.icmpTransmitted = o :: rest) :
    (rest.filter IcmpOutgoing.error6).length ≤
      (s.icmpTransmitted.filter IcmpOutgoing.error6).length := by
  simp only [head, List.filter_cons]
  split <;> simp

/-- One step of the engine against the bucket. What the step leaves in the
bucket, plus 1000 for every ICMPv6 error it originated, is at most what the
bucket held plus the refill for the time that passed, and never more than the
burst. -/
theorem credit_step {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (bounded : s.errorCredit ≤ cfg.errorBurst * 1000) :
    s'.errorCredit + 1000 * originated s s' ≤
      min (cfg.errorBurst * 1000) (s.errorCredit + (s'.now - s.now) * cfg.errorRate) := by
  have drained : ∀ middle, SameBucket s middle → IcmpDrain cfg middle s' →
      s'.errorCredit + 1000 * originated s s' = s.errorCredit := by
    intro middle same drain
    obtain ⟨_, spent⟩ := drain_bucket drain
    have queue : errors6 middle = errors6 s := by simp only [errors6, same.2]
    rw [queue, same.1] at spent
    exact spent
  have still : s'.errorCredit + 1000 * originated s s' = s.errorCredit →
      s'.errorCredit + 1000 * originated s s' ≤
        min (cfg.errorBurst * 1000) (s.errorCredit + (s'.now - s.now) * cfg.errorRate) := by
    intro same
    generalize (s'.now - s.now) * cfg.errorRate = refill
    omega
  cases h with
  | packet4 =>
      rename_i r handled
      exact still (drained _ (receive4_bucket r) handled)
  | packet6 =>
      rename_i r handled
      exact still (drained _ (receive6_bucket r) handled)
  | tick =>
      rename_i now later handled
      obtain ⟨_, spent⟩ := drain_bucket handled
      have clock : s'.now = now := (icmpDrain_keeps handled).1
      have queue : errors6 (s.tick cfg now) = errors6 s := rfl
      have credit : (s.tick cfg now).errorCredit =
          min (cfg.errorBurst * 1000) (s.errorCredit + (now - s.now) * cfg.errorRate) := rfl
      rw [queue, credit] at spent
      rw [clock]
      exact Nat.le_of_eq spent
  | tickFull =>
      exact Nat.le_of_eq (by simp [originated, errors6, Machine.expire_eq])
  | portUnreachable4 =>
      rename_i handled
      exact still (drained _ ⟨by simp [Machine.forgetDelivery], by simp [Machine.forgetDelivery]⟩
        handled)
  | portUnreachable6 =>
      rename_i handled
      exact still (drained _ ⟨by simp [Machine.forgetDelivery], by simp [Machine.forgetDelivery]⟩
        handled)
  | emitIcmp4 =>
      rename_i head _ _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6]; omega)
  | emitIcmp4Fragments =>
      rename_i head _ _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6]; omega)
  | emitIcmp6 =>
      rename_i head _ _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6]; omega)
  | emitIcmp6Fragments =>
      rename_i head _ _ _ _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6]; omega)
  | emitIcmpNoRoute =>
      rename_i head _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6, Machine.emit]; omega)
  | emitIcmpTooMany =>
      rename_i head _ _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6, Machine.emit]; omega)
  | emitIcmpTooLarge =>
      rename_i head _ _ _ _ _
      have less := errors6_rest head
      exact still (by dsimp only [originated, errors6, Machine.emit]; omega)
  | _ =>
      exact still (by
        simp [originated, errors6, Machine.forgetDelivery, Machine.probeSucceeded,
          Machine.redirect, Machine.markFailed])

/-! ## The bucket over a window -/

/-- Originations in the log at a time from `start` up to but not including
`stop`. Times are the engine's, in milliseconds. -/
def window (start stop : Nat) (log : List Nat) : Nat :=
  (log.filter (fun x => decide (start ≤ x ∧ x < stop))).length

theorem window_append (start stop : Nat) (a b : List Nat) :
    window start stop (a ++ b) = window start stop a + window start stop b := by
  simp [window, List.filter_append]

theorem window_replicate (start stop k t : Nat) :
    window start stop (List.replicate k t) = if start ≤ t ∧ t < stop then k else 0 := by
  unfold window
  by_cases inside : start ≤ t ∧ t < stop
  · rw [List.filter_eq_self.mpr]
    · simp [inside]
    · intro x member
      rw [List.eq_of_mem_replicate member]
      simpa using inside
  · rw [List.filter_eq_nil_iff.mpr]
    · simp [inside]
    · intro x member
      rw [List.eq_of_mem_replicate member]
      simpa using inside

theorem window_early (start stop : Nat) (log : List Nat) (early : ∀ x ∈ log, x < start) :
    window start stop log = 0 := by
  unfold window
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro x member
    have := early x member
    simp only [decide_eq_true_eq]
    omega

/-- The token bucket seen from one window. `past`: every origination so far
is no later than now. `capped`: the bucket never holds more than the burst.
`spent`: the tokens the window's originations took, plus what is still in the
bucket while the window is open, are at most the burst plus the refill since
the window opened. -/
structure Bucket (cfg : Config) (start stop : Nat) (log : List Nat) (s : Machine) : Prop where
  past : ∀ x ∈ log, x ≤ s.now
  capped : s.errorCredit ≤ cfg.errorBurst * 1000
  spent : 1000 * window start stop log + (if s.now < stop then s.errorCredit else 0) ≤
    cfg.errorBurst * 1000 + cfg.errorRate * (min s.now stop - start)

theorem bucket_start (cfg : Config) (start stop : Nat) (s : Machine)
    (full : s.errorCredit ≤ cfg.errorBurst * 1000) : Bucket cfg start stop [] s := by
  refine ⟨fun x member => (by cases member), full, ?_⟩
  generalize cfg.errorRate * (min s.now stop - start) = refill
  simp only [window, List.filter_nil, List.length_nil]
  split <;> omega

/-- One step keeps the bucket's account of every window. -/
theorem bucket_step {cfg : Config} {start stop : Nat} {log : List Nat} {mid after : Machine}
    (b : Bucket cfg start stop log mid) (later : mid.now ≤ after.now) (k : Nat)
    (step : after.errorCredit + 1000 * k ≤
      min (cfg.errorBurst * 1000) (mid.errorCredit + (after.now - mid.now) * cfg.errorRate)) :
    Bucket cfg start stop (log ++ List.replicate k after.now) after := by
  have past : ∀ x ∈ log ++ List.replicate k after.now, x ≤ after.now := by
    intro x member
    rcases List.mem_append.mp member with old | new
    · exact Nat.le_trans (b.past x old) later
    · exact Nat.le_of_eq (List.eq_of_mem_replicate new)
  have capped : after.errorCredit ≤ cfg.errorBurst * 1000 := by
    generalize (after.now - mid.now) * cfg.errorRate = refill at step
    omega
  refine ⟨past, capped, ?_⟩
  have account := b.spent
  rw [window_append, window_replicate]
  by_cases reached : start ≤ after.now
  · by_cases open' : after.now < stop
    · -- The window is open at this step: its originations count.
      have midOpen : mid.now < stop := by omega
      have afterMin : min after.now stop = after.now := by omega
      have midMin : min mid.now stop = mid.now := by omega
      simp only [reached, open', midOpen, and_self, ite_true, afterMin, midMin] at account ⊢
      by_cases began : start ≤ mid.now
      · have refill : cfg.errorRate * (mid.now - start) + (after.now - mid.now) * cfg.errorRate =
            cfg.errorRate * (after.now - start) := by
          rw [Nat.mul_comm (after.now - mid.now), ← Nat.mul_add]
          congr 1
          omega
        generalize cfg.errorRate * (mid.now - start) = before at account refill
        generalize (after.now - mid.now) * cfg.errorRate = during at step refill
        generalize cfg.errorRate * (after.now - start) = total at refill ⊢
        omega
      · have none : window start stop log = 0 :=
          window_early start stop log fun x member => by
            have := b.past x member
            omega
        rw [none]
        generalize (after.now - mid.now) * cfg.errorRate = during at step
        generalize cfg.errorRate * (after.now - start) = total
        omega
    · -- The window has closed: nothing more counts, and the bucket is its own.
      have afterMin : min after.now stop = stop := by omega
      simp only [open', and_false, ite_false, afterMin] at account ⊢
      by_cases midOpen : mid.now < stop
      · have midMin : min mid.now stop = mid.now := by omega
        simp only [midOpen, ite_true, midMin] at account
        have more : cfg.errorRate * (mid.now - start) ≤ cfg.errorRate * (stop - start) :=
          Nat.mul_le_mul_left _ (by omega)
        generalize cfg.errorRate * (mid.now - start) = before at account more
        generalize cfg.errorRate * (stop - start) = total at more ⊢
        omega
      · have midMin : min mid.now stop = stop := by omega
        simp only [midOpen, ite_false, midMin] at account
        generalize cfg.errorRate * (stop - start) = total at account ⊢
        omega
  · -- The window has not opened: nothing in the log counts yet.
    have none : window start stop log = 0 :=
      window_early start stop log fun x member => by
        have := b.past x member
        omega
    have outside : ¬ (start ≤ after.now ∧ after.now < stop) := fun h => reached h.1
    rw [none]
    simp only [outside, ite_false]
    generalize cfg.errorRate * (min after.now stop - start) = refill
    split <;> omega

/-! ## Traces -/

/-- A run of the engine with the time, in milliseconds, of every ICMPv6 error
it originated. A step that originates `k` errors logs its time `k` times. -/
inductive Trace (cfg : Config) (s : Machine) : List Nat → Machine → Prop where
  | refl : Trace cfg s [] s
  | step {log : List Nat} {mid after : Machine} (m : Message) (first : Trace cfg s log mid)
      (next : Transition cfg mid m after) :
      Trace cfg s (log ++ List.replicate (originated mid after) after.now) after

theorem trace_bucket {cfg : Config} {s after : Machine} {log : List Nat}
    (trace : Trace cfg s log after) (full : s.errorCredit ≤ cfg.errorBurst * 1000)
    (start stop : Nat) : Bucket cfg start stop log after := by
  induction trace with
  | refl => exact bucket_start cfg start stop s full
  | step m first next ih =>
      exact bucket_step ih (transition_now next) _ (credit_step next ih.capped)

/-- RFC 4443 2.4(f), the protocol spec's statement: from a bucket no fuller
than the burst, in every window of `w` seconds the engine originates at most
`errorBurst + errorRate * w` ICMPv6 errors. Times are whole seconds of the
engine's millisecond clock. -/
theorem trace_limited {cfg : Config} {s after : Machine} {log : List Nat}
    (trace : Trace cfg s log after) (full : s.errorCredit ≤ cfg.errorBurst * 1000) :
    Icmp6RateLimited cfg.errorBurst cfg.errorRate (log.map (· / 1000)) := by
  intro t w
  have account := (trace_bucket trace full (1000 * t) (1000 * (t + w))).spent
  have same : ((log.map (· / 1000)).filter (fun x => decide (t ≤ x ∧ x < t + w))).length =
      window (1000 * t) (1000 * (t + w)) log := by
    unfold window
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp only [Function.comp, decide_eq_decide]
    omega
  rw [same]
  have refill : cfg.errorRate * (min after.now (1000 * (t + w)) - 1000 * t) ≤
      1000 * (cfg.errorRate * w) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  generalize cfg.errorRate * (min after.now (1000 * (t + w)) - 1000 * t) = used at account refill
  generalize cfg.errorRate * w = allowed at refill ⊢
  have : (if after.now < 1000 * (t + w) then after.errorCredit else 0) ≥ 0 := Nat.zero_le _
  omega

namespace Interface

/-- Steps of an implementation with the time of every ICMPv6 error each step
originated, read from its view. -/
inductive Engine.Log {State : Type} (e : Engine State) (s : State) : List Nat → State → Prop where
  | refl : e.Log s [] s
  | step {log : List Nat} {mid after : State} (message : Message) (first : e.Log s log mid)
      (stepped : e.step mid message = some after) :
      e.Log s (log ++ List.replicate (originated (e.view mid) (e.view after)) (e.view after).now)
        after

theorem Engine.Log.reachable {State : Type} {e : Engine State} {cfg : Config} {s after : State}
    {log : List Nat} (steps : e.Log s log after) (reachable : e.Reachable cfg s) :
    e.Reachable cfg after := by
  induction steps with
  | refl => exact reachable
  | step message _ stepped ih => exact .step _ _ message ih stepped

/-- What an implementation does is a trace of the engine: each step is a
transition, or a congestion drop that changes nothing and originates
nothing (RFC 4443 3.1: no ICMPv6 message for a packet dropped for
congestion). -/
theorem Obligations.trace {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s after : State} {log : List Nat} (reachable : e.Reachable cfg s)
    (steps : e.Log s log after) : Trace cfg (e.view s) log (e.view after) := by
  induction steps with
  | refl => exact .refl
  | step message first stepped ih =>
      rename_i log mid after
      have admitted : Admitted cfg (e.view mid) message (e.view after) :=
        o.step_sound cfg mid message after (first.reachable reachable) stepped
      generalize e.view after = target at admitted ⊢
      cases admitted with
      | accept action => exact .step message ih action
      | congested =>
          simpa [originated] using ih

/-- RFC 4443 2.4(f) for every implementation: from its start, whatever it is
given, in every window of `w` seconds it originates at most
`errorBurst + errorRate * w` ICMPv6 errors. This is the protocol spec's
`Icmp6RateLimited` with the configured burst and rate. -/
theorem Obligations.rate_limited {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) (valid : cfg.Valid) (now : Nat) {s after : State} {log : List Nat}
    (created : e.new cfg now = some s) (steps : e.Log s log after) :
    Icmp6RateLimited cfg.errorBurst cfg.errorRate (log.map (· / 1000)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, credit, _⟩ :=
    (o.initial cfg now s valid created).1
  exact trace_limited (o.trace cfg (.initial now s valid created) steps) (Nat.le_of_eq credit)

#print axioms credit_step
#print axioms trace_limited
#print axioms Obligations.trace
#print axioms Obligations.rate_limited

end Interface

end IpSpec

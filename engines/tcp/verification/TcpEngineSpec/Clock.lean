import TcpEngineSpec

/-!
The engine stores whole-millisecond clocks and bounded fixed-precision RTT
endpoints. Rational values below are proof observations of RFC 6298's
exact recurrence; they are not fields in the live TCP state.
-/

namespace TcpSpec

def Rtt.Refines (r : Rtt) (exact : RttSpec.Tcp.State) : Prop :=
  RttSpec.Precision.ContainsEstimate r.estimate exact.estimate ∧ exact.rto ≤ r.rto

theorem sampleRtt_settings (r : Rtt) (sample : Tick) :
    (sampleRtt r sample).settings = r.settings := rfl

/-- Every measured update encloses the exact old-mean recurrence and
chooses a timeout no earlier than the exact, rounded RFC timeout. -/
theorem sampleRtt_refines (r : Rtt) (exact : RttSpec.Tcp.State) (sample : Tick)
    (before : r.Refines exact) :
    (sampleRtt r sample).Refines (RttSpec.Tcp.measure r.settings exact sample) := by
  have contains := RttSpec.Precision.measure_contains r.settings exact r.estimate sample before.1
  refine ⟨contains, ?_⟩
  cases he : exact.estimate with
  | none =>
    have contained : (RttSpec.Precision.update r.estimate sample).Contains
        sample ((sample : Rat) / 2) := by
      simpa [RttSpec.Tcp.measure, he, RttSpec.Precision.ContainsEstimate] using contains
    simpa only [RttSpec.Tcp.measure, sampleRtt, he] using
      RttSpec.Precision.timeout_refines r.settings _ _ _ contained
  | some pair =>
    have contained : (RttSpec.Precision.update r.estimate sample).Contains
        ((7 * pair.1 + sample) / 8)
        ((3 * pair.2 + max (pair.1 - sample) ((sample : Rat) - pair.1)) / 4) := by
      simpa [RttSpec.Tcp.measure, he, RttSpec.Precision.ContainsEstimate] using contains
    simpa only [RttSpec.Tcp.measure, sampleRtt, he] using
      RttSpec.Precision.timeout_refines r.settings _ _ _ contained

theorem boundRto_shared (r : Rtt) (duration : Tick) :
    boundRto r duration = RttSpec.Tcp.timeout r.settings duration := by
  rw [RttSpec.Tcp.timeout_nat]
  cases hc : r.ceiling <;> simp [boundRto, Rtt.settings, hc]

theorem boundRto_monotone (r : Rtt) {a b : Tick} (le : a ≤ b) :
    boundRto r a ≤ boundRto r b := by
  cases hc : r.ceiling with
  | none => simpa only [boundRto, hc] using max_le_max_left 1000 le
  | some cap => simpa only [boundRto, hc] using
      min_le_min_left (max 60000 cap) (max_le_max_left 1000 le)

/-- Doubling the conservative timer does not get ahead of the reference
timer, including the RFC-permitted maximum. -/
theorem backoff_refines (r : Rtt) (exact : RttSpec.Tcp.State) (syn : Bool)
    (before : r.Refines exact) :
    ({ r with rto := boundRto r (2 * r.rto) } : Rtt).Refines
      (RttSpec.Tcp.expire r.settings exact syn) := by
  refine ⟨before.1, ?_⟩
  change RttSpec.Tcp.timeout r.settings (2 * (exact.rto : Rat)) ≤ boundRto r (2 * r.rto)
  have cast : 2 * (exact.rto : Rat) = ((2 * exact.rto : Nat) : Rat) := by
    simp
  rw [cast, ← boundRto_shared]
  exact boundRto_monotone r (Nat.mul_le_mul_left 2 before.2)

theorem sampleRtt_bounded (r : Rtt) (sample : Tick)
    (bounded : ∀ e, r.estimate = some e → e.Bounded)
    (fits : sample < 2 ^ 64) :
    ∀ e, (sampleRtt r sample).estimate = some e → e.Bounded := by
  intro e he
  cases he
  cases old : r.estimate with
  | none => exact RttSpec.Precision.first_bounded sample fits
  | some estimate => exact RttSpec.Precision.next_bounded estimate sample (bounded estimate old) fits

theorem sampleRtt_tight (r : Rtt) (sample : Tick)
    (tight : ∀ e, r.estimate = some e → e.Tight) :
    ∀ e, (sampleRtt r sample).estimate = some e → e.Tight := by
  intro e he
  cases he
  cases old : r.estimate with
  | none => exact RttSpec.Precision.first_tight sample
  | some estimate => exact RttSpec.Precision.next_tight estimate sample (tight estimate old)

/-- The tick transition consumes the supplied milliseconds without a
second conversion or truncation. -/
theorem advance_milliseconds (t : Tcb) (elapsed : Nat) :
    (advance t (t.now + elapsed)).now = t.now + elapsed := by
  simp [advance]

theorem rto_floor (r : Rtt) (sample : Tick) : 1000 ≤ (sampleRtt r sample).rto := by
  simp only [sampleRtt, RttSpec.Precision.timeout, Rtt.settings]
  cases r.ceiling <;> simp

/-- The shared precision regression also passes through the actual TCP
update function, with the same final upward rounding. -/
example : (((List.range 21).map (1000 + ·)).foldl sampleRtt {}).rto = 1049 := by
  decide +kernel

example : (step { state := .established, keepAlive := true, keepAt := some 7200000 }
    {} 7199999 .poll).2 = [] := by decide +kernel

#print axioms sampleRtt_refines
#print axioms backoff_refines
#print axioms sampleRtt_bounded
#print axioms sampleRtt_tight
#print axioms rto_floor

end TcpSpec

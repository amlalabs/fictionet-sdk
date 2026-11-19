import IpLeast

/-! # The result of an IPv6 error (spec side)

An ICMPv6 error (`Machine.report` with an IPv6 report, drained by
`IcmpDrain.error`) leaves the spec one free choice in `ErrorAction.send`:
the source (any `ErrorSource`, sixteen octets). Whether the message goes is
decided by the machine: the enable bit for Destination Unreachable, the
error credit (RFC 4443 2.4(f)) and whether a source exists; the quote is
fixed (RFC 4443 2.4(c)).

* `drain_report6`: from a machine with no ICMP work, every drain of one
  IPv6 report either sends nothing, exactly when the report is disabled,
  the credit is short or no source exists, or queues the one message from a
  valid source and takes 1000 from the credit. -/

namespace IpSpec

open FictionetSpec.Ip

/-- Every drain of one IPv6 report from a machine with no ICMP work. -/
theorem drain_report6 (cfg : Config) (s after : Machine) (r : Report) (v6 : r.ipv6 = true)
    (controls : s.controls = []) (errors : s.errors = [])
    (drain : IcmpDrain cfg { s with errors := [r] } after) :
    (after = s ∧ ((r.kind = 1 ∧ cfg.unreachable6 = false) ∨ s.errorCredit < 1000 ∨
        ∀ a, ¬ ErrorSource cfg r a)) ∨
      ∃ a, ErrorSource cfg r a ∧ (r.kind = 1 → cfg.unreachable6 = true) ∧
        1000 ≤ s.errorCredit ∧
        after = { s with
          icmpTransmitted := s.icmpTransmitted ++
            [⟨a, source6 r.invoking, 0, s.hopLimit, [], errorMessage r (r.invoking.take 1232),
              false⟩]
          errorCredit := s.errorCredit - 1000 } := by
  cases drain with
  | done _ _ bad => simp at bad
  | control _ _ c rest _ head => simp [controls] at head
  | error _ _ r' rest effect head action rest_drain =>
    simp only [List.cons.injEq] at head
    obtain ⟨rfl, rfl⟩ := head
    have tail : ∀ t, IcmpDrain cfg t after → t.controls = [] → t.errors = [] → after = t := by
      intro t d c e
      cases d with
      | done => rfl
      | control _ _ _ _ _ h => simp [c] at h
      | error _ _ _ _ _ h => simp [e] at h
    cases action with
    | send source quote valid enabled credit quoted _ =>
      right
      simp only [v6, ↓reduceIte] at quoted
      subst quoted
      refine ⟨source, valid, fun k => enabled ⟨v6, k⟩, credit v6, ?_⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, v6, ↓reduceIte, Bool.not_true, List.append_nil,
        Option.getD_some]
      cases s
      simp_all
    | limited _ low =>
      left
      refine ⟨?_, .inr (.inl low)⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, List.append_nil, Option.getD_none]
      cases s
      simp_all
    | disabled _ k u =>
      left
      refine ⟨?_, .inl ⟨k, u⟩⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, List.append_nil, Option.getD_none]
      cases s
      simp_all
    | noSource absent =>
      left
      refine ⟨?_, .inr (.inr absent)⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, List.append_nil, Option.getD_none]
      cases s
      simp_all

/-- `Transition.portUnreachable6` through the delivery at position `k`. -/
def PortVia6 (cfg : Config) (s : Machine) (k : Nat) (p : List UInt8) (after : Machine) : Prop :=
  ∃ d, (WellFormed6 p ∧ Addressed6 cfg p) ∧
    (s.delivered[k]? = some d ∧ d.ipv6 = true ∧ d.invoking = p.take (40 + payloadLength6 p)) ∧
    IcmpDrain cfg ((s.forgetDelivery k).report d.reportable ⟨true, 1, 4, 0, d.invoking⟩) after

theorem transition_port6 {cfg : Config} {s after : Machine} {p : List UInt8} {lm : Bool} :
    Transition cfg s (.portUnreachable6 p lm) after ↔ ∃ k, PortVia6 cfg s k p after := by
  constructor
  · intro h
    cases h with
    | portUnreachable6 =>
      rename_i d i valid context handled
      exact ⟨i, d, valid, context, handled⟩
  · rintro ⟨k, d, valid, context, handled⟩
    exact .portUnreachable6 s after p lm d k valid context handled

/-- `portUnreachable6` is an upper message: every admitted step is an
accepted transition, through some position, to a state that fits. -/
theorem admitted_port6 {cfg : Config} {s after : Machine} {p : List UInt8} {lm : Bool}
    (h : Admitted cfg s (.portUnreachable6 p lm) after) :
    ∃ k, PortVia6 cfg s k p after ∧ after.Fits cfg := by
  cases h with
  | accept t room =>
    obtain ⟨k, via⟩ := transition_port6.mp t
    exact ⟨k, via, room⟩
  | congested lower => exact lower.elim

theorem slice_take6 (p : List UInt8) {n i l : Nat} (h : i + l ≤ n) :
    slice (p.take n) i l = slice p i l := by
  simp only [slice, List.drop_take, List.take_take]
  congr 1
  omega

/-- The transition's checks on a held packet `q` that is its whole packet
(`40 + payloadLength6 q = q.length`, which every held IPv6 delivery is):
some well-formed, addressed packet has `q` as its packet exactly when `q`
is itself well formed and addressed. -/
theorem port_valid6 (cfg : Config) (q : List UInt8) (whole : 40 + payloadLength6 q = q.length) :
    (∃ p, (WellFormed6 p ∧ Addressed6 cfg p) ∧ q = p.take (40 + payloadLength6 p)) ↔
      WellFormed6 q ∧ Addressed6 cfg q := by
  constructor
  · rintro ⟨p, ⟨⟨len40, ver, fits⟩, addressed⟩, rfl⟩
    have qlen : (p.take (40 + payloadLength6 p)).length = 40 + payloadLength6 p := by
      simp only [List.length_take]; omega
    have src : source6 (p.take (40 + payloadLength6 p)) = source6 p := slice_take6 p (by omega)
    have dst : destination6 (p.take (40 + payloadLength6 p)) = destination6 p :=
      slice_take6 p (by omega)
    refine ⟨⟨by omega, ?_, by omega⟩, ?_⟩
    · simp only [byteAt, List.getElem?_take]
      simp only [byteAt] at ver
      split <;> first | exact ver | omega
    · simp only [Addressed6, src, dst]; exact addressed
  · rintro ⟨ok, addressed⟩
    refine ⟨q, ⟨ok, addressed⟩, ?_⟩
    rw [whole, List.take_of_length_le (le_refl _)]

end IpSpec

#print axioms IpSpec.drain_report6
#print axioms IpSpec.transition_port6
#print axioms IpSpec.admitted_port6
#print axioms IpSpec.port_valid6

import IpEngineSpec

/-! # The least result of an IPv4 error (spec side)

An ICMP error a received IPv4 datagram raises (`Machine.report`, drained by
`IcmpDrain.error`) leaves the spec two free choices in `ErrorAction.send`:
the source (any `ErrorSource`) and the quote (any prefix of the invoking
datagram holding at least its header and eight data octets, RFC 792,
RFC 1122 3.2.2). The engine sends from one source, with the longest quote it
keeps or else the shortest (`report`, `src/receive.rs`). When the result of
the shortest does not fit, no result fits: that is what the congested side
of every receive step that raises an IPv4 error needs (`Admitted.congested`).

* `drain_report4`: from a machine with no ICMP work, every drain of one
  IPv4 report either sends nothing (no source exists) or queues one message
  from a valid source with a permitted quote.
* `drain_short4`: with a valid source, the drain that queues the shortest
  quote (`shortQuote4`) exists.
* `sent4_fits_mono`: the queued state with a shorter quote, from a source of
  the same length, fits when the longer one does.
* `report4_least`: if any drain of the report fits, the shortest-quote drain
  from any valid source fits. -/

namespace IpSpec

open FictionetSpec.Ip

/-- The message `ErrorAction.send` queues for an IPv4 report `r`, from
`source`, quoting `quote`. -/
def errorOut4 (s : Machine) (r : Report) (source quote : List UInt8) : IcmpOutgoing :=
  ⟨source, source4 r.invoking, 0, s.ttl, [], errorMessage r quote, true⟩

/-- The machine with that message queued. -/
def sent4 (s : Machine) (r : Report) (source quote : List UInt8) : Machine :=
  { s with icmpTransmitted := s.icmpTransmitted ++ [errorOut4 s r source quote] }

/-- The shortest quote the spec permits: the invoking datagram's header and
its first eight data octets (RFC 792; RFC 1122 3.2.2). -/
def shortQuote4 (d : List UInt8) : List UInt8 := d.take (v4Ihl d * 4 + 8)

theorem errorMessage_storage (r : Report) (q : List UInt8) :
    (errorMessage r q).storage = q.length := by
  unfold errorMessage
  split <;> split <;> rfl

theorem sent4_storage (s : Machine) (r : Report) (source quote : List UInt8) :
    (sent4 s r source quote).storage =
      s.storage + (1 + (source.length + (source4 r.invoking).length + quote.length)) := by
  simp only [Machine.storage, sent4, storageList, Admission.charge_append,
    Admission.charge_singleton, IcmpOutgoing.storage, errorOut4, errorMessage_storage,
    List.length_nil]
  omega

/-- A shorter quote, from a source of the same length, fits when the longer
one does: every table but the ICMP queue is the same, and the queue has one
more message either way. -/
theorem sent4_fits_mono (cfg : Config) (s : Machine) (r : Report)
    (source quote source' quote' : List UInt8) (len : source'.length = source.length)
    (shorter : quote'.length ≤ quote.length) (fits : (sent4 s r source quote).Fits cfg) :
    (sent4 s r source' quote').Fits cfg := by
  have h1 := sent4_storage s r source quote
  have h2 := sent4_storage s r source' quote'
  obtain ⟨st, rest⟩ := fits
  refine ⟨by omega, ?_⟩
  simpa [sent4] using rest

theorem with_errors_nil (s : Machine) (errors : s.errors = []) : { s with errors := [] } = s := by
  cases s; simp_all

/-- Every drain of one IPv4 report from a machine with no ICMP work: nothing
is sent and no source exists (`ErrorAction.noSource`), or one message is
queued from a valid source with a permitted quote (`ErrorAction.send`). -/
theorem drain_report4 (cfg : Config) (s after : Machine) (r : Report) (v4 : r.ipv6 = false)
    (controls : s.controls = []) (errors : s.errors = [])
    (drain : IcmpDrain cfg { s with errors := [r] } after) :
    (after = s ∧ ∀ source, ¬ ErrorSource cfg r source) ∨
      ∃ source quote, ErrorSource cfg r source ∧ quote <+: r.invoking ∧
        min r.invoking.length (v4Ihl r.invoking * 4 + 8) ≤ quote.length ∧
        after = sent4 s r source quote := by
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
    | send source quote valid _ _ quoted _ =>
      right
      simp only [v4, Bool.false_eq_true, ↓reduceIte] at quoted
      refine ⟨source, quote, valid, quoted.1, quoted.2, ?_⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, sent4, errorOut4, v4, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, List.append_nil, Option.getD_none]
      cases s
      simp_all
    | limited family => simp [v4] at family
    | disabled family => simp [v4] at family
    | noSource absent =>
      left
      refine ⟨?_, absent⟩
      rw [tail _ rest_drain (by simp [IcmpEffect.apply, controls])
        (by simp [IcmpEffect.apply])]
      simp only [IcmpEffect.apply, List.append_nil, Option.getD_none]
      cases s
      simp_all

/-- With a valid source, the drain that queues the shortest quote exists. -/
theorem drain_short4 (cfg : Config) (s : Machine) (r : Report) (v4 : r.ipv6 = false)
    (controls : s.controls = []) (errors : s.errors = []) (source : List UInt8)
    (valid : ErrorSource cfg r source) :
    IcmpDrain cfg { s with errors := [r] } (sent4 s r source (shortQuote4 r.invoking)) := by
  have small : v4Ihl r.invoking < 16 := by unfold v4Ihl; omega
  have action : ErrorAction cfg { s with errors := [r] } r
      { outgoing := [⟨source, source4 r.invoking, 0, s.ttl, [],
          errorMessage r (shortQuote4 r.invoking), true⟩] } := by
    have e := ErrorAction.send (cfg := cfg) (s := { s with errors := [r] }) (r := r) source
      (shortQuote4 r.invoking) valid (by simp [v4]) (by simp [v4])
      (by
        simp only [v4, Bool.false_eq_true, ↓reduceIte, shortQuote4]
        exact ⟨List.take_prefix _ _, by simp⟩)
      (by
        simp only [v4, Bool.false_eq_true, ↓reduceIte, shortQuote4, List.length_take]
        omega)
    simpa [v4] using e
  refine .error _ _ r [] _ rfl action ?_
  have e : IcmpEffect.apply { outgoing := [⟨source, source4 r.invoking, 0, s.ttl, [],
      errorMessage r (shortQuote4 r.invoking), true⟩] }
      { { s with errors := [r] } with errors := [] } =
      sent4 s r source (shortQuote4 r.invoking) := by
    simp only [IcmpEffect.apply, sent4, errorOut4, List.append_nil, Option.getD_none]
    cases s
    simp_all
  rw [e]
  exact .done _ (by simp [sent4, controls]) (by simp [sent4, errors])

/-- If any drain of an IPv4 report fits, the drain with the shortest quote
from any valid IPv4 source fits. With no valid source the only drain leaves
the machine as it was. -/
theorem report4_least (cfg : Config) (s : Machine) (r : Report) (v4 : r.ipv6 = false)
    (controls : s.controls = []) (errors : s.errors = []) (source : List UInt8)
    (valid : ErrorSource cfg r source)
    (some_fits : ∃ after, IcmpDrain cfg { s with errors := [r] } after ∧ after.Fits cfg) :
    (sent4 s r source (shortQuote4 r.invoking)).Fits cfg := by
  obtain ⟨after, drain, fits⟩ := some_fits
  rcases drain_report4 cfg s after r v4 controls errors drain with
    ⟨_, none⟩ | ⟨source', quote, valid', _, least, rfl⟩
  · exact absurd valid (none source)
  · have l1 : source.length = 4 := by unfold ErrorSource at valid; simp [v4] at valid; exact valid.1
    have l2 : source'.length = 4 := by
      unfold ErrorSource at valid'; simp [v4] at valid'; exact valid'.1
    refine sent4_fits_mono cfg s r source' quote source _ (by omega) ?_ fits
    simp only [shortQuote4, List.length_take]
    omega

end IpSpec

#print axioms IpSpec.drain_report4
#print axioms IpSpec.drain_short4
#print axioms IpSpec.sent4_fits_mono
#print axioms IpSpec.report4_least

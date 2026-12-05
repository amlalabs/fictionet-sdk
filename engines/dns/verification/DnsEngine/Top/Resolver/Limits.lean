import DnsEngine.Top.Resolver.Replies

/-! # Every lookup stays within its work and retry limits

RFC 1035 7.1: "local limits on the number of times a resolver will
retransmit a particular query to a particular name server address are
essential, the resolver should have a global per-request counter to limit
work on a single request". RFC 1123 6.1.3.3 (1): the resolver "MUST impose
finite bounds on the resources consumed to respond to a single request".

The engine keeps, for each lookup, its own record of the transmissions it
made since the lookup began (`Pending.sent`, read by `recordOf`):
`lookup::record` appends the server index and the transport of every query
`tick::send` queues for the lookup, and nothing else writes it.
`lookups_within_limits`: in every run from `Dns::new`, at every state, the
record of every lookup row keeps `RecordOk` for the configuration's limits:
at most `work_limit` transmissions, and at most `retry_limit` of them to any
one server over one transport (`lookup::valid` admits only lookups whose
servers are distinct endpoints, so one server index is one server address).
In `Dns.Run.LookupOk` terms these are `l.transmissions ≤ p.limits.work` and
`l.sendsTo on dst qn ≤ 1 + p.limits.retries` with `work = work_limit` and
`1 + retries = retry_limit`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

variable {B : Type} {L S A C Q P X R : Usize}

/-- A lookup's record of transmissions within `work` in all and `retry` per
server and transport (RFC 1035 7.1, RFC 1123 6.1.3.3 (1)). -/
def RecordOk (work retry : Nat) (es : List Sent) : Prop :=
  es.length ≤ work ∧ ∀ j tcp, sendsIn es j tcp ≤ retry

theorem recordOk_of_rowOk {cfg : Config P X} {p : Pending S A}
    (h : RowOk cfg p) : RecordOk cfg.work_limit.val cfg.retry_limit.val (recordOf p) := by
  have _hs1 := h; obtain ⟨hw, hj⟩ := _hs1.count_ok
  refine ⟨?_, fun j tcp => ?_⟩
  · unfold recordOf
    rw [List.length_take]
    omega
  · cases tcp
    · exact (hj j).1.1
    · exact (hj j).1.2

/-- RFC 1035 7.1 and RFC 1123 6.1.3.3 (1) over every run: see the module
comment. -/
theorem lookups_within_limits (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (i : Nat) (hi : i ≤ n) (slot : Nat) (hslot : slot < L.val) :
    RecordOk cfg.work_limit.val cfg.retry_limit.val
      (recordOf ((st i).lookups.rows.val[slot]'(by
        rw [(st i).lookups.rows.property]; exact hslot))) :=
  recordOk_of_rowOk ((run_inv inst cfg s0 hnew st call ans hst i
    (fun j hj => hcalls j (by omega))).rows slot hslot)

/-! ## Witnesses -/

/-- One send to server 0 and one to server 1, both over UDP, within a work
limit of 2 and one send per server. -/
theorem recordOk_witness :
    RecordOk 2 1 [{ Sent.ZERO with server := 0#u8, tcp := false }, { Sent.ZERO with server := 1#u8, tcp := false }] := by
  refine ⟨by decide, fun j tcp => ?_⟩
  unfold sendsIn
  cases tcp <;> by_cases h0 : j = 0 <;> by_cases h1 : j = 1 <;> simp_all

/-- Two sends to server 0 over UDP break a limit of one send per server. -/
theorem recordOk_retry_neg : ¬ RecordOk 2 1 [{ Sent.ZERO with server := 0#u8, tcp := false }, { Sent.ZERO with server := 0#u8, tcp := false }] := by
  rintro ⟨-, h⟩
  have := h 0 false
  simp [sendsIn] at this

/-- Two sends break a work limit of one. -/
theorem recordOk_work_neg : ¬ RecordOk 1 1 [{ Sent.ZERO with server := 0#u8, tcp := false }, { Sent.ZERO with server := 1#u8, tcp := false }] := by
  rintro ⟨h, -⟩
  simp at h

#print axioms lookups_within_limits

end DnsResolverInv

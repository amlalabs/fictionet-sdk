import DnsTrace.Traces.Bind

/-!
# The AD rule for a name server that validates nothing

RFC 4035 3.1.6 and 3.2.3: "A security-aware name server MUST NOT set the AD
bit in a response unless the name server considers all RRsets in the Answer
and Authority sections of the response to be authentic." A server that runs
no validation (RFC 4035 5) and has no explicitly configured local policy for
its zone data considers nothing authentic (`Dns.authentic_none_of_policy`).
Such a server is checked with `Dns.ServerResponseRules (fun _ => False)`.

The BIND captures are from `named` with `dnssec-validation no` and no such
policy (`protocols/dns/verification/spec/OBSERVED.md`), so this relation
applies to them. The public resolvers in the other captures validate, and
what they consider authentic depends on signature validation, which the spec
does not model; they are not checked here.
-/

namespace DnsTrace
open Dns

/-- `UdpAnswerConforms`, with the reply also meeting the AD rule of a server
that considers nothing authentic. -/
def UdpAnswerConformsNonValidating (qb rb : Bytes) : Prop :=
  ∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ServerResponseRules (fun _ => False) q r ∧
      UdpResponseFits q rb

instance (qb rb : Bytes) : Decidable (UdpAnswerConformsNonValidating qb rb) :=
  have : ∀ q, Decidable (∃ r, decode rb = .ok r ∧ Encodes r rb ∧
      ServerResponseRules (fun _ => False) q r ∧ UdpResponseFits q rb) := fun q =>
    have : Decidable (UdpResponseFits q rb) :=
      inferInstanceAs (Decidable (rb.length ≤ udpResponseLimit q))
    have : ∀ r, Decidable (ServerResponseRules (fun _ => False) q r) := fun r =>
      inferInstanceAs (Decidable (ResponseTo q r ∧ AdResponseRule (fun _ => False) r))
    inferInstance
  inferInstanceAs (Decidable (∃ q, decode qb = .ok q ∧
    ∃ r, decode rb = .ok r ∧ Encodes r rb ∧ ServerResponseRules (fun _ => False) q r ∧
      UdpResponseFits q rb))

/-- The relation is `UdpAnswerConforms` plus the AD rule. -/
theorem UdpAnswerConformsNonValidating.conforms {qb rb : Bytes}
    (h : UdpAnswerConformsNonValidating qb rb) : UdpAnswerConforms qb rb := by
  obtain ⟨q, hq, r, hr, he, ⟨hto, _⟩, hf⟩ := h
  exact ⟨q, hq, r, hr, he, hto, hf⟩

/-- The failing clause of the AD rule, for reports: the decoded reply sets AD
on a response with a non-empty Answer or Authority section. -/
def adRuleFailures (rb : Bytes) : List String :=
  match decode rb with
  | .ok r => if decide (AdResponseRule (fun _ => False) r) then [] else ["adUnauthenticated"]
  | .error _ => []

namespace Traces.Bind

/-- A BIND reply with AD clear meets the rule. -/
theorem bind01_reply_nonValidating :
    UdpAnswerConformsNonValidating bind01Query bind01Reply := by decide +kernel

/-- `OBSERVED.md`: BIND 9.20.29, primary for an unsigned zone loaded from a
file with `dnssec-validation no`, answers a query without OPT that carries
AD with a reply that has AA, TC and AD set and a TXT RR in the Answer
section. It meets `UdpAnswerConforms` (`bind16_reply`) and breaks RFC 4035
3.1.6. -/
theorem bind16_reply_breaks_ad_rule :
    ¬ UdpAnswerConformsNonValidating bind16Query bind16Reply := by decide +kernel

/-- The report names the AD rule as the failing clause. -/
theorem bind16_adRuleFailures : adRuleFailures bind16Reply = ["adUnauthenticated"] := by
  decide +kernel

end Traces.Bind

end DnsTrace

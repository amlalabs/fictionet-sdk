import Dns.Spec.LastName
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Effect.Responder.Write.Rcodes

/-! # The RCODE of a completed lookup

A lookup ends at one name, `m`. `LastRc` lists the RCODEs it can end with and what each says of `m`. `LastRc.fits` gives the rules on the RCODE
from it (`RcodeFits`): a loop is not NOERROR (RFC 1034 3.6.2), and NXDOMAIN and YXDOMAIN speak of the last name (RFC 6604 3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderLookupChain

theorem noerror_val : responder.write.NOERROR.val = 0 := DnsEffect.Responder.Write.NOERROR_val
theorem servfail_val : responder.write.SERVFAIL.val = 2 := DnsEffect.Responder.Write.SERVFAIL_val
theorem nxdomain_val : responder.write.NXDOMAIN.val = 3 := DnsEffect.Responder.Write.NXDOMAIN_val
theorem yxdomain_val : responder.write.YXDOMAIN.val = 6 := DnsEffect.Responder.Write.YXDOMAIN_val

/-- No CNAME of the answer is owned by `m`. -/
def NoAlias (answer : List Dns.RR) (m : Dns.Name) : Prop :=
  ∀ x ∈ answer, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m

/-- The RCODE that the last name `m` leaves. -/
inductive LastRc (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (blocked : List Dns.Name) (qn : Dns.Question) (m : Dns.Name)
    (answer : List Dns.RR) (first : Bool)
    (rcode : U16) : Prop
  | noError (is : rcode = responder.write.NOERROR)
      (ends : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → ¬ Dns.CnameLoopIn qn answer)
  | refused (is : rcode = responder.write.REFUSED) (isFirst : first = true)
  | missing (is : rcode = responder.write.NXDOMAIN) (last : NoAlias answer m) (gone : Dns.Run.NameMissing Zs blocked qn.qclass m)
  | tooLong (is : rcode = responder.write.YXDOMAIN) (last : NoAlias answer m) (long : Dns.Run.NameTooLong Zs qn.qclass m)
      (told : ∃ d ∈ answer, d.type.val = 39 ∧ d.rclass = qn.qclass ∧ Dns.Name.AtOrBelow m d.name ∧ ¬ Dns.Name.Equiv m d.name ∧
        ∃ t, d.rdata = .fields [] [t] [] ∧ m.dnameSubstitute d.name t = .yxdomain)
  | loop (is : rcode = responder.write.SERVFAIL) (cycle : Dns.CnameLoopIn qn answer)

/-- What the rules ask of the RCODE of the reply `full` to the question `qn`. -/
structure RcodeFits (Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) (blocked : List Dns.Name) (qn : Dns.Question)
    (full : Dns.Message) : Prop where
  loop : qn.qtype.val ≠ Dns.RRType.cname → qn.qtype.val ≠ Dns.RRType.any → Dns.CnameLoopIn qn full.answer → full.rcode ≠ Dns.Rcode.noError
  missing : full.rcode = Dns.Rcode.nxDomain → ∃ n, Dns.Run.LastName qn full.answer n ∧ Dns.Run.NameMissing Zs blocked qn.qclass n
  tooLong : full.rcode = Dns.Rcode.yxDomain → ∃ n, Dns.Run.LastName qn full.answer n ∧ Dns.Run.NameTooLong Zs qn.qclass n

variable {Zs : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)} {blocked : List Dns.Name} {qn : Dns.Question} {m : Dns.Name}
  {first : Bool} {rcode : U16} {full : Dns.Message}

theorem LastRc.fits (h : LastRc Zs blocked qn m full.answer first rcode) (led : Dns.AnswerName qn full.answer qn.qclass m)
    (sent : full.rcode = rcode.val) : RcodeFits Zs blocked qn full := by
  have isLast (last : NoAlias full.answer m) : Dns.Run.LastName qn full.answer m :=
    ⟨led, fun ⟨c, mem, type, _, owner⟩ => last c mem type owner⟩
  cases h with
  | noError is ends =>
    rw [is, noerror_val] at sent
    exact ⟨fun h5 h255 cycle => absurd cycle (ends h5 h255), by simp [sent, Dns.Rcode.nxDomain], by simp [sent, Dns.Rcode.yxDomain]⟩
  | refused is =>
    rw [is, DnsEffect.Responder.Write.REFUSED_val] at sent
    exact ⟨by simp [sent, Dns.Rcode.noError], by simp [sent, Dns.Rcode.nxDomain], by simp [sent, Dns.Rcode.yxDomain]⟩
  | missing is last gone =>
    rw [is, nxdomain_val] at sent
    exact ⟨by simp [sent, Dns.Rcode.noError], fun _ => ⟨m, isLast last, gone⟩, by simp [sent, Dns.Rcode.yxDomain]⟩
  | tooLong is last long =>
    rw [is, yxdomain_val] at sent
    exact ⟨by simp [sent, Dns.Rcode.noError], by simp [sent, Dns.Rcode.nxDomain], fun _ => ⟨m, isLast last, long⟩⟩
  | loop is =>
    rw [is, servfail_val] at sent
    exact ⟨by simp [sent, Dns.Rcode.noError], by simp [sent, Dns.Rcode.nxDomain], by simp [sent, Dns.Rcode.yxDomain]⟩

/-- The names redirected before the last one are content with its RCODE. -/
theorem LastRc.ok (h : LastRc Zs blocked qn m full.answer first rcode) (led : Dns.AnswerName qn full.answer qn.qclass m)
    (sent : full.rcode = rcode.val) (later : first = false) : RCok qn full := by
  cases h with
  | noError is => exact .inl (by rw [sent, is, noerror_val]; rfl)
  | refused _ isFirst => rw [later] at isFirst; cases isFirst
  | missing is => exact .inr (.inl (by rw [sent, is, nxdomain_val]; rfl))
  | tooLong is _ _ told =>
    obtain ⟨d, mem, type, rclass, below⟩ := told
    exact .inr (.inr (.inl ⟨by rw [sent, is, yxdomain_val]; rfl, d, mem, type, rclass, m, led, below⟩))
  | loop is cycle => exact .inr (.inr (.inr ⟨by rw [sent, is, servfail_val]; rfl, cycle⟩))

end DnsResponderLookupChain

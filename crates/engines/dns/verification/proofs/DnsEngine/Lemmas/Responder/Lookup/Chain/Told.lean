import DnsEngine.Inv.Responder.Allowed
import DnsEngine.Lemmas.Responder.Lookup.Chain.Store
import DnsEngine.Lemmas.Responder.MessageFields

/-! # Where the RRs of an answer come from

The lookup walks from the name asked for to the names that the CNAMEs of the answer lead to. `Told` is what holds of each RR that it puts in
the answer. `Told.of_contains` gives it for a name that a zone has in it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

namespace DnsResponderLookupChain
variable {M Z R B O S X : Type}

/-- A zone has RRs of its class only, and what it answers is of that class too. -/
theorem inAnswer_rclass {qn : Dns.Question} {z : HeldZone} {n : Dns.Name} {x : Dns.RR} (ofZone : ∀ y ∈ z.2.2, y.rclass = z.2.1)
    (h : InAnswer qn z n x) : x.rclass = z.2.1 := by
  cases h with
  | own mem | dname mem => exact ofZone x mem
  | wildcard mem _ _ _ copy => exact (congrArg Dns.RR.rclass copy).trans (ofZone _ mem :)
  | synthesized mem made => exact (DnsResponderSpec.cnameSynthesizable_iff.mp made).rclass.trans (ofZone _ mem)

/-- An RR of the authority section is of the class that the query asks for. -/
theorem inAuthority_rclass {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {n : Dns.Name} {x : Dns.RR}
    (ofZone : ∀ z ∈ zones, ∀ y ∈ z.2.2, y.rclass = z.2.1) (h : InAuthority zones q qn n x) : x.rclass = qn.qclass := by
  cases h with
  | negative speaks mem _ _ _ copy =>
    exact (congrArg Dns.RR.rclass copy).trans ((ofZone _ speaks.isZone _ mem :).trans speaks.rclass)
  | referral isZone rclass mem => exact (ofZone _ isZone _ mem).trans rclass

/-- The RR `x` answers for a name that the answer `A` leads to, from the zone that speaks for that name. -/
structure Told (Zs : List HeldZone) (q : Dns.Message) (qn : Dns.Question) (A : List Dns.RR) (x : Dns.RR) : Prop where
  prov : ProvE Zs q x
  tells : ∃ n, Dns.AnswerName qn A qn.qclass n ∧ ∃ z, SpeaksFor Zs q qn z n ∧ InAnswer qn z n x

theorem Told.mono {Zs : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {A A' : List Dns.RR} {x : Dns.RR} (h : Told Zs q qn A x)
    (kept : ∀ y ∈ A, y ∈ A') : Told Zs q qn A' x :=
  let ⟨n, led, zone⟩ := h.tells
  ⟨h.prov, n, answerName_mono led kept, zone⟩

/-- Two zones of one class that have the same name in them are one zone, so an RR for a name in the zone `p` is one of that zone. -/
theorem Told.of_contains (MI : responder.Memory M Z R B O S X) {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) {Zs : List HeldZone} (zones : (dataOf MI s).zones = Zs) {q : Dns.Message} {qn : Dns.Question}
    {A : List Dns.RR} {n : Dns.Name} {x : Dns.RR} {p : Nat} (hp : p < (zoneRows MI s).length)
    (speaks : SpeaksFor Zs q qn (zoneOf MI s p ((zoneRows MI s)[p]'hp)) n) (here : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains n)
    (led : Dns.AnswerName qn A qn.qclass n) (answers : InAnswer qn (zoneOf MI s p ((zoneRows MI s)[p]'hp)) n x) : Told Zs q qn A x := by
  refine ⟨fun zd held rclass inZd _ hex => ?_, n, led, _, speaks, answers⟩
  have facts := DnsResponderLookupNegative.zone_rr_facts MI hg p hp
  have one {y : Dns.RR} (mem : y ∈ (zoneOf MI s p ((zoneRows MI s)[p]'hp)).2.2) (same : x.rclass = y.rclass)
      (inP : (zoneOf MI s p ((zoneRows MI s)[p]'hp)).1.Contains x.name) : zd = zoneOf MI s p ((zoneRows MI s)[p]'hp) :=
    zone_unique MI hg (by rw [zones]; exact held) p hp (rclass.trans (same.trans (facts y mem).1)) inZd inP
  cases answers with
  | own mem owner _ =>
    obtain rfl := one mem rfl (DnsResponderLookupNegative.contains_congr (eqv_symm owner) here)
    exact Or.inl ⟨x, mem, sameRR_refl x⟩
  | wildcard mem covers _ owner copy _ =>
    obtain rfl := one mem (by rw [copy]) (DnsResponderLookupNegative.contains_congr (eqv_symm owner) here)
    exact absurd (DnsResponderLookupNegative.nameExists_congr owner hex) (DnsResponderSpec.wildcardSource_iff.mp covers).absent
  | dname mem _ below _ =>
    obtain rfl := one mem rfl (contains_up here below (facts x mem).2)
    exact Or.inl ⟨x, mem, sameRR_refl x⟩
  | synthesized mem made owner _ =>
    obtain rfl := one mem (DnsResponderSpec.cnameSynthesizable_iff.mp made).rclass
      (DnsResponderLookupNegative.contains_congr (eqv_symm owner) here)
    exact Or.inr ⟨_, mem, made⟩

end DnsResponderLookupChain

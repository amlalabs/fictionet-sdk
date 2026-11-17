import DnsSatisfiable
import DnsSemantics
import DnsState

namespace DnsEngine.Satisfiable

open DnsEngine.Interface

/-- Contracts proved for the actual authoritative zone operations. This
includes every loaded zone and every question and work budget, rather
than only the fixed positive-answer run. -/
def ZoneOperations (zs : List Zone) : Prop :=
  (∀ z ∈ zs, Dns.ZoneStructure (Semantics.protocolZone z) z.rclass z.records ∧
    Dns.ZoneCutDataIgnored (Semantics.protocolZone z) z.records z.eligible) ∧
  (∀ cfg q qn, Semantics.AnswerTtls zs
    (responseMessage cfg q (authorityPlan zs cfg.workLimit qn)).answer) ∧
  (∀ fuel qn, Semantics.AuthorityOrigin zs (authorityPlan zs fuel qn)) ∧
  (∀ cfg q qn, q.question = [qn] →
    Dns.AaOnlyForServedZones (zs.map fun z => (Semantics.protocolZone z, z.rclass))
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn))) ∧
  (∀ cfg q p, Dns.RecursionResponseRules false false q (responseMessage cfg q p))

theorem response_recursion (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    Dns.RecursionResponseRules false false q (responseMessage cfg q p) := by
  simp [Dns.RecursionResponseRules, responseMessage]

theorem zoneOperations_of_valid {zs : List Zone} (hz : ZonesValid zs) : ZoneOperations zs := by
  have h := Semantics.protocol_authority_operations hz
  exact ⟨h.1, h.2.1, h.2.2, Semantics.response_authority_aa zs, response_recursion⟩

/-- All engine fields and concrete non-vacuity runs coexist with universal
zone operation contracts on every reachable configuration and held query
snapshot. Mandatory wire encoding existence is a separate unclosed duty. -/
theorem model_joint_witness : ModelExample ∧
    ∀ cfg, Admitted cfg → ∀ st, modelEngine.Reachable cfg st →
      ZoneOperations (modelEngine.view st).zones ∧
      ∀ a ∈ (modelEngine.view st).asked, ZoneOperations a.zones := by
  refine ⟨model_witness, ?_⟩
  intro cfg hc st hr
  have hz := model_obligations.zoneSnapshotsValid hc hr
  exact ⟨zoneOperations_of_valid hz.1, fun a ha => zoneOperations_of_valid (hz.2 a ha)⟩

#print axioms response_recursion
#print axioms zoneOperations_of_valid
#print axioms model_joint_witness

end DnsEngine.Satisfiable

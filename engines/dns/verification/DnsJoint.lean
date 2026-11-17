import DnsSatisfiable
import DnsSemantics
import DnsState
import DnsDelivery
import DnsAuthority
import DnsRetainedServers
import DnsClientCapacity
import DnsAliasCapacity
import DnsConnectionCapacity
import DnsWorld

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
  (∀ cfg q qn, q.question = [qn] → ∀ z, bestZone zs qn.qname z.rclass = some z →
    Dns.ZoneAnswerComplete (Semantics.protocolZone z) z.rclass z.records q
      (responseMessage cfg q (authorityPlan zs cfg.workLimit qn))) ∧
  (∀ cfg q p, Dns.RecursionResponseRules false false q (responseMessage cfg q p)) ∧
  (∀ z ∈ zs, Dns.CnameExclusive z.records ∧
    Dns.SoaMnameRule (Semantics.protocolZone z) z.primary z.records) ∧
  (Dns.TargetsNotAliases (World.worldData zs) ∧
    Dns.NsMxTargetsHaveAddresses (World.worldData zs) ∧
    Dns.SrvTargetsValid (World.worldData zs)) ∧
  (∀ r ∈ World.worldData zs, r.name.Valid ∧ RDataOnLoad r)

theorem response_recursion (cfg : Config) (q : Dns.Message) (p : AnswerPlan) :
    Dns.RecursionResponseRules false false q (responseMessage cfg q p) := by
  simp [Dns.RecursionResponseRules, responseMessage]

theorem zoneOperations_of_valid {zs : List Zone} (hz : ZonesValid zs) : ZoneOperations zs := by
  have h := Semantics.protocol_authority_operations hz
  exact ⟨h.1, h.2.1, h.2.2, Semantics.response_authority_aa zs,
    fun cfg q qn hq _ hb => Authority.response_complete_selected hz cfg q qn hq hb,
    response_recursion, Provisioning.provisioning_rules hz,
    World.admitted_world_provisioning hz, World.world_records_wellformed hz⟩

/-- All engine fields and concrete non-vacuity runs coexist with universal
zone operation contracts on every reachable configuration and held query
snapshot. Mandatory wire encoding existence is a separate unclosed duty. -/
theorem model_joint_witness : ModelExample ∧
    (modelEngine.run (modelEngine.start modelConfig)
      [modelHost.deliver serverRoute unsupportedOversizedBytes, .drain]).1 =
        [none, some unsupportedOut] ∧
    (modelHost.write unsupportedOut).isSome ∧
    (modelEngine.run (modelEngine.start creditConfig) creditInputs).1 =
      [none, some apiBusy, none, none, some queryOut] ∧
    ((modelEngine.run (modelEngine.start creditConfig) cachedReuseInputs).1 =
      [none, some apiBusy, none, none, some queryOut, none, some lookupResult, none, none] ∧
      modelEngine.view (modelEngine.run (modelEngine.start creditConfig) cachedReuseInputs).2 =
        { cachedReady with lookups := [pending0], draws := [(drawId, drawPort)] }) ∧
    ∀ cfg, Admitted cfg → ∀ st, modelEngine.Reachable cfg st →
      retainedCredits (modelEngine.view st) ≤ cfg.maxRetained ∧
      runtimeSlots (modelEngine.view st) ≤ cfg.maxRetained + 1025 ∧
      HistoriesBounded (modelEngine.view st) ∧
      ConnectionsValid (modelEngine.view st) ∧
      UniqueHandles (modelEngine.view st).lookups ∧
      TracesBounded cfg (modelEngine.view st) ∧
      RemovedBound (modelEngine.view st) ∧
      AliasesBounded cfg (modelEngine.view st) ∧ ResultsBounded cfg (modelEngine.view st) ∧
      ZoneOperations (modelEngine.view st).zones ∧
      ∀ a ∈ (modelEngine.view st).asked, ZoneOperations a.zones ∧
        ∃ qn, a.query.question = [qn] ∧
          Dns.AaOnlyForServedZones (a.zones.map fun z => (Semantics.protocolZone z, z.rclass))
            (responseMessage cfg a.query (authorityPlan a.zones cfg.workLimit qn)) := by
  refine ⟨model_witness, (unsupported_oversized_run model_obligations).1,
    (unsupported_oversized_run model_obligations).2, apiBusyRun model_obligations,
    cachedReuseRun model_obligations, ?_⟩
  intro cfg hc st hr
  have hz := model_obligations.zoneSnapshotsValid hc hr
  refine ⟨model_obligations.retained_bound hc hr, model_obligations.runtime_slots_bound hc hr,
    model_obligations.histories_bound hc hr, model_obligations.connections_valid hc hr,
    model_obligations.uniqueHandles hc hr, model_obligations.traces_bound hc hr,
    model_obligations.removed_bound hc hr, model_obligations.aliases_bound hc hr,
    model_obligations.results_bound hc hr, zoneOperations_of_valid hz.1, ?_⟩
  intro a ha
  obtain ⟨qn, hqn⟩ := immediateError_none_singleton ((model_obligations.askedStandard hc hr a ha).2)
  exact ⟨zoneOperations_of_valid (hz.2 a ha), qn, hqn,
    Semantics.response_authority_aa a.zones cfg a.query qn hqn⟩

#print axioms response_recursion
#print axioms zoneOperations_of_valid
#print axioms model_joint_witness

end DnsEngine.Satisfiable

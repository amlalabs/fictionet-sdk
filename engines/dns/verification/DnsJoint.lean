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
import DnsPlatform
import DnsQuestions
import DnsNegative
import DnsNegativeSelection
import DnsMandatoryDelivery
import DnsExhaustion
import DnsReaderAdmission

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
  (∀ qt cls fuel n seen first,
    Semantics.FixedAuthorityOrigin zs (answerIn zs qt cls fuel n seen first)) ∧
  (∀ fuel qn, NegativeSelection.Resolution zs fuel qn (authorityPlan zs fuel qn)) ∧
  (∀ fuel qn, qn.qclass.val = 255 →
    (∃ cls ∈ (zs.map (·.rclass)).eraseDups,
      (answerIn zs qn.qtype.val cls fuel qn.qname [] none).rcode = 2) →
    (authorityPlan zs fuel qn).rcode = 2) ∧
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
  exact ⟨h.1, h.2.1, h.2.2, Semantics.answerIn_authority_shape hz,
    NegativeSelection.authorityPlan_resolution hz, Exhaustion.any_failure_propagates zs,
    Semantics.response_authority_aa zs,
    fun cfg q qn hq _ hb => Authority.response_complete_selected hz cfg q qn hq hb,
    response_recursion, Provisioning.provisioning_rules hz,
    World.admitted_world_provisioning hz, World.world_records_wellformed hz⟩

def EnvironmentExample : Prop :=
  IdealEntropy modelConfig Platform.weight ∧
  (∀ history id port, 0 < Platform.weight history id port ↔ UsablePort modelConfig port) ∧
  EntropyFrom Platform.weight clientInputs ∧ EntropyFrom Platform.weight retryInputs ∧
  EntropyFrom Platform.weight tcInputs ∧
  PortExclusionsUnavailable modelConfig Platform.unavailable ∧
  (∀ port, ¬ Platform.unavailable port) ∧
  ZoneAvailableOnTwoServers Platform.available zone ∧
  ((∀ a b, Platform.draw a = Platform.draw b → a = b) ∧
    (∀ id port, UsablePort modelConfig port → ∃ seed, Platform.draw seed = (id, port)) ∧
    (∀ seed, UsablePort modelConfig (Platform.draw seed).2)) ∧
  (Platform.Server.primary ≠ Platform.Server.backup ∧
    (Platform.binding .primary).addr ≠ (Platform.binding .backup).addr ∧
    (Platform.sourceBinding .primary).addr ≠ (Platform.sourceBinding .backup).addr)

theorem environment_example : EnvironmentExample :=
  ⟨Platform.ideal, Platform.full_support, Platform.runs_from.1, Platform.runs_from.2.1,
    Platform.runs_from.2.2, Platform.exclusions_unavailable, Platform.source_ports_available,
    Platform.two_authoritative_servers, Platform.draw_bijection, Platform.independent_hosts⟩

theorem exhaustion_written : (modelHost.write Exhaustion.output).isSome = true := by
  apply model_obligations.writeComplete
  exact authoritative_serverOutput_writes Exhaustion.zones_valid Exhaustion.config serverRoute
    Exhaustion.query Exhaustion.question rfl (by
      exact (AnswerWellformed.source_ready Semantics.Examples.cname_zone_valid
        (r := Semantics.Examples.cname) (by simp [Semantics.Examples.cnameZone])).1)
    (by decide +kernel)

/-- Every obligated engine rejects the old mandatory response at every
admitted reachable step: soundness and actual required delivery cannot
both hold for its copied invalid question section. -/
theorem copied_response_rejected {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    (origin : Origin) :
    (impl.step st i).1 ≠ some (.respond serverRoute origin
      { oversizedMessage with question := oversizedQuestions }
      (responseBudget modelConfig serverRoute oversizedQuery) []) := by
  intro ho
  apply copied_questions_engine_conflict impl host st i origin h.writeSound
  exact ⟨ho, fun o he hw => by
    obtain ⟨wire, written, _⟩ := h.write_required hc hr hi he hw
    exact ⟨wire, written⟩⟩

/-- The original malformed oversized request: three questions and two OPT
records, each advertising 512 octets. RFC 6891 section 6.1.1 requires FORMERR. -/
def duplicateOptBytes : Dns.Bytes :=
  [0, 42, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2] ++ oversizedBytes.drop 12 ++
    [0, 0, 41, 2, 0, 0, 0, 0, 0, 0, 0]

def duplicateOptFailure : DecodeFailure :=
  ⟨some (Dns.decodeHeader duplicateOptBytes), oversizedQuestions, true, none⟩

def duplicateOptOut : Output :=
  malformedOutput modelConfig serverRoute duplicateOptFailure (Dns.decodeHeader duplicateOptBytes)

theorem duplicate_opt_delivered :
    modelHost.deliver serverRoute duplicateOptBytes =
      .malformed serverRoute duplicateOptFailure := by decide +kernel

set_option maxRecDepth 4096 in
theorem duplicate_opt_below : MalformedBelow duplicateOptFailure := by
  have hd := model_obligations.deliver serverRoute duplicateOptBytes
  rw [duplicate_opt_delivered] at hd
  exact ⟨duplicateOptBytes, by decide +kernel, hd.2.1, hd.2.2⟩

theorem duplicate_opt_mustReply : Dns.MustReplyFormErr receiverProfile duplicateOptBytes := by
  unfold Dns.MustReplyFormErr
  decide +kernel

/-- The exact malformed oversized request now runs through delivery,
mandatory FORMERR and drain, and returns real permitted wire bytes. -/
theorem duplicate_opt_run :
    (modelEngine.run (modelEngine.start modelConfig)
      [modelHost.deliver serverRoute duplicateOptBytes, .drain]).1 =
        [none, some duplicateOptOut] ∧
    ∃ wire, modelHost.write duplicateOptOut = some wire ∧ Sends duplicateOptOut wire := by
  have h := model_obligations
  have hc := modelConfig_admitted
  have hl : listener.addr ∈ modelConfig.unicastAddresses := by decide
  have hi : InputBelow modelConfig {} (.malformed serverRoute duplicateOptFailure) :=
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      duplicate_opt_below⟩
  obtain ⟨o1, T1, hT1, a1⟩ := (At.start h hc).next h hc hi
    (fun _ _ ht => malformed_inv (by decide) rfl rfl (by decide +kernel) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  subst hT1
  obtain ⟨o2, _, _, _⟩ := a1.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  refine ⟨?_, h.write_required hc a1.1 (i := .drain) trivial o2 rfl⟩
  rw [duplicate_opt_delivered]
  simp only [run_cons, run_nil, o1, o2]
  rfl

/-- Changing only the exhibited IPv4 record's TYPE to AAAA cannot provision
any admitted zone, by RFC 1035 section 4.1.3 and RFC 3596 sections 2.1-2.2. -/
theorem ipv4_as_aaaa_rejected {z : Zone}
    (hr : { wwwAddress with type := 28 } ∈ z.records) : ¬ z.Valid := by
  intro hz
  have hw := (hz.2.2.2.2.2.1 _ hr).2.2.2.2.2.2.2
  exact (by decide +kernel : ¬ RDataOnLoad { wwwAddress with type := 28 }) hw

/-- All engine fields, actual non-vacuity runs, universal wire delivery,
capacity and authoritative semantics hold together on every admitted
reachable configuration and held query snapshot. -/
theorem model_joint_witness : ModelExample ∧
    Dns.MustReplyFormErr receiverProfile duplicateOptBytes ∧
    ((modelEngine.run (modelEngine.start modelConfig)
      [modelHost.deliver serverRoute duplicateOptBytes, .drain]).1 =
        [none, some duplicateOptOut] ∧
      ∃ wire, modelHost.write duplicateOptOut = some wire ∧ Sends duplicateOptOut wire) ∧
    ((modelEngine.run (modelEngine.start Exhaustion.config) Exhaustion.inputs).1 =
      [none, none, none, some Exhaustion.output] ∧ (modelHost.write Exhaustion.output).isSome = true) ∧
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
    EnvironmentExample ∧
    Dns.NegativeSoaTtl (Semantics.protocolZone zone) zone.records anyNoDataQuery
      (responseMessage modelConfig anyNoDataQuery
        (authorityPlan [zone] modelConfig.workLimit anyNoDataQuestion)) ∧
    ∀ cfg, Admitted cfg → ∀ st, modelEngine.Reachable cfg st →
      retainedCredits (modelEngine.view st) ≤ cfg.maxRetained ∧
      runtimeSlots (modelEngine.view st) ≤ cfg.maxRetained + 1025 ∧
      HistoriesBounded (modelEngine.view st) ∧
      ConnectionsValid (modelEngine.view st) ∧
      AskedQuestionsValid (modelEngine.view st) ∧
      UniqueHandles (modelEngine.view st).lookups ∧
      TracesBounded cfg (modelEngine.view st) ∧
      RemovedBound (modelEngine.view st) ∧
      AliasesBounded cfg (modelEngine.view st) ∧ ResultsBounded cfg (modelEngine.view st) ∧
      (∀ key bytes i, i ∈ (modelHost.readAvailable cfg (modelEngine.view st) key bytes).1 →
        InputBelow cfg (modelEngine.view st) i) ∧
      (¬ ServerRoom cfg (modelEngine.view st) → ∀ key bytes,
        modelHost.readAvailable cfg (modelEngine.view st) key bytes = ([], bytes)) ∧
      (∀ o ∈ (modelEngine.view st).output, o.wire?.isSome = true →
        ∃ wire, modelHost.write o = some wire ∧ Sends o wire) ∧
      (∀ i, InputBelow cfg (modelEngine.view st) i → ∀ o,
        (modelEngine.step st i).1 = some o → o.wire?.isSome = true →
        ∃ wire, modelHost.write o = some wire ∧ Sends o wire) ∧
      ZoneOperations (modelEngine.view st).zones ∧
      ∀ a ∈ (modelEngine.view st).asked, ZoneOperations a.zones ∧
        ∃ qn, a.query.question = [qn] ∧
          Dns.AaOnlyForServedZones (a.zones.map fun z => (Semantics.protocolZone z, z.rclass))
            (responseMessage cfg a.query (authorityPlan a.zones cfg.workLimit qn)) := by
  refine ⟨model_witness, duplicate_opt_mustReply, duplicate_opt_run,
    ⟨Exhaustion.exhaustion_model_run, exhaustion_written⟩,
    (unsupported_oversized_run model_obligations).1,
    (unsupported_oversized_run model_obligations).2, apiBusyRun model_obligations,
    cachedReuseRun model_obligations, environment_example, anyNoData_negative_contract, ?_⟩
  intro cfg hc st hr
  have hz := model_obligations.zoneSnapshotsValid hc hr
  refine ⟨model_obligations.retained_bound hc hr, model_obligations.runtime_slots_bound hc hr,
    model_obligations.histories_bound hc hr, model_obligations.connections_valid hc hr,
    model_obligations.asked_questions_valid hc hr,
    model_obligations.uniqueHandles hc hr, model_obligations.traces_bound hc hr,
    model_obligations.removed_bound hc hr, model_obligations.aliases_bound hc hr,
    model_obligations.results_bound hc hr,
    fun key bytes _ hi => model_obligations.read_available_admitted cfg _ key bytes hi,
    fun hfull key bytes => model_obligations.read_full hfull key bytes,
    fun _ hm hw => model_obligations.queued_wire_written hc hr hm hw,
    fun _ hi _ ho hw => model_obligations.write_required hc hr hi ho hw,
    zoneOperations_of_valid hz.1, ?_⟩
  intro a ha
  obtain ⟨qn, hqn⟩ := immediateError_none_singleton ((model_obligations.askedStandard hc hr a ha).2)
  exact ⟨zoneOperations_of_valid (hz.2 a ha), qn, hqn,
    Semantics.response_authority_aa a.zones cfg a.query qn hqn⟩

#print axioms response_recursion
#print axioms zoneOperations_of_valid
#print axioms environment_example
#print axioms exhaustion_written
#print axioms copied_response_rejected
#print axioms duplicate_opt_delivered
#print axioms duplicate_opt_below
#print axioms duplicate_opt_mustReply
#print axioms duplicate_opt_run
#print axioms ipv4_as_aaaa_rejected
#print axioms model_joint_witness

end DnsEngine.Satisfiable

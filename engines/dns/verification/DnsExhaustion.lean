import DnsSemantics
import DnsSatisfiable
import DnsZoneProvisioned

/-!
RFC 1035 section 7.1 terminates exhausted work with a temporary error.
Combining QCLASS ANY results must preserve that error. Otherwise a single
CNAME can turn an exhausted continuation into NOERROR without a terminal
answer or the SOA required by RFC 2308 sections 2.2 and 3.
-/

namespace DnsEngine.Exhaustion

open Dns (Bytes Message Question)
open DnsEngine.Interface DnsEngine.Satisfiable DnsEngine.Semantics
open DnsEngine.Semantics.Examples

def config : Config := { modelConfig with workLimit := 1, workPositive := by decide }

theorem config_admitted : Admitted config := modelConfig_admitted

theorem zones_valid : ZonesValid [cnameZone] := by
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · intro z hz
    cases List.mem_singleton.mp hz
    exact cname_zone_valid
  · decide +kernel

def question : Question := ⟨aliasName, 28, 255⟩
def query : Message := { wwwQuery with question := [question] }

def oldPlan : AnswerPlan := ⟨false, 0, [cname], []⟩

/-- The former aggregation retained class answers but discarded the error
from the exhausted class-specific continuation. -/
def oldAggregation (zs : List Zone) (fuel : Nat) (q : Question) : AnswerPlan :=
  let classes := (zs.map (·.rclass)).eraseDups
  let plans := classes.map fun cls => answerIn zs q.qtype.val cls fuel q.qname [] none
  ⟨false, if classes.isEmpty then 5 else 0,
    distinct (plans.flatMap (·.answer)), distinct (plans.flatMap (·.authority))⟩

def oldResponse : Message := responseMessage config query oldPlan

theorem old_aggregation_selection :
    oldAggregation [cnameZone] config.workLimit question = oldPlan ∧
    answerIn [cnameZone] 28 1 config.workLimit aliasName [] none = ⟨false, 2, [cname], []⟩ := by
  decide +kernel

theorem old_response_violates_negative_contract :
    ¬ Dns.NegativeSoaTtl (protocolZone cnameZone) cnameZone.records query oldResponse := by
  intro h
  have hanswer : oldResponse.answer = [cname] := by decide +kernel
  have hterminal : ¬ Dns.TerminalAnswer query oldResponse soa.rclass := by
    intro ht
    obtain ⟨r, hr, _, _, htype⟩ := ht question List.mem_cons_self (Or.inr rfl)
    rw [hanswer, List.mem_singleton] at hr
    subst hr
    exact absurd htype (by decide)
  have hpath : Dns.AnswerName question oldResponse.answer soa.rclass primary :=
    Dns.AnswerName.cname cname primary (by rw [hanswer]; exact List.mem_cons_self)
      rfl rfl rfl (Dns.AnswerName.question _ rfl)
  have hcontains : (protocolZone cnameZone).Contains primary := old_any_authority_conflict.1
  have hlast : ¬ ∃ c ∈ oldResponse.answer, c.type.val = Dns.RRType.cname ∧
      c.rclass = soa.rclass ∧ Dns.Name.Equiv c.name primary := by
    intro ⟨c, hc, _, _, hn⟩
    rw [hanswer, List.mem_singleton] at hc
    subst hc
    exact absurd hn (by change ¬ (Dns.Name.canon cname.name = Dns.Name.canon primary); decide)
  obtain ⟨_, _, _, _, _, _, _, _, sent, hs, _⟩ := h soa
    (by decide) rfl rfl (Or.inr ⟨by decide, hterminal⟩)
    ⟨question, List.mem_cons_self, Or.inr rfl, primary, hpath, hcontains, hlast⟩
  cases hs

theorem corrected_selection :
    authorityPlan [cnameZone] config.workLimit question = ⟨false, 2, [cname], []⟩ := by
  decide +kernel

def output : Output := serverOutput config serverRoute query
  (authorityPlan [cnameZone] config.workLimit question) [cnameZone]

def oldOutput : Output := serverOutput config serverRoute query oldPlan [cnameZone]

theorem old_output_rejected : output ≠ oldOutput := by decide +kernel

def asked : Asked := ⟨0, serverRoute, query, [cnameZone], 5000⟩
def held : State := { zones := [cnameZone], asked := [asked], nextHandle := 1 }

theorem corrected_answer_step :
    Transition config held (.answer 0) none (touch (answerQuestion config held asked) serverRoute) :=
  .answer held asked List.mem_cons_self (by decide) (by decide)

theorem answer_step_only {handle : Nat} {o : Option Output} {t : State}
    (h : Transition config held (.answer handle) o t) (hh : handle = 0) :
    o = none ∧ t = touch (answerQuestion config held asked) serverRoute := by
  cases h with
  | answer a ha =>
    have he : a = asked := List.mem_singleton.mp ha
    subst he
    exact ⟨rfl, rfl⟩
  | staleAnswer _ hn =>
    exact False.elim (hn ⟨asked, List.mem_cons_self, hh.symm, by decide, by decide⟩)

theorem old_answer_step_rejected :
    ¬ Transition config held (.answer 0) none { held with asked := [], output := [oldOutput] } := by
  intro h
  have he := congrArg State.output (answer_step_only h rfl).2
  have hn : ([oldOutput] : List Output) ≠
      (touch (answerQuestion config held asked) serverRoute).output := by decide +kernel
  exact hn he

def queryBytes : Bytes := [4, 210, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 97, 1, 101, 0, 0, 28, 0, 255]

theorem query_decodes : Dns.decodeWith receiverProfile queryBytes = .ok query :=
  decodes_to (by decide +kernel)

def inputs : List Input :=
  [.replaceZones [cnameZone], .message serverRoute query queryBytes.length, .tick 0, .drain]

/-- The actual witness is forced to use its positive one-unit budget, follow
the CNAME, exhaust the continuation, and deliver SERVFAIL rather than NODATA. -/
theorem exhaustion_run {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) :
    (impl.run (impl.start config) inputs).1 = [none, none, none, some output] := by
  have hc := config_admitted
  have a0 := At.start h hc
  obtain ⟨o1, T1, hT1, a1⟩ := a0.next h hc (i := .replaceZones [cnameZone])
    (DnsEngine.Interface.zonesValid_provisioned zones_valid)
    (fun _ _ ht => replaceZones_inv zones_valid ht)
  subst hT1
  have hl : listener.addr ∈ config.unicastAddresses := by decide
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc (i := .message serverRoute query queryBytes.length)
    ⟨⟨by decide, by decide, Or.inl (List.mem_singleton.mpr rfl)⟩, by decide,
      ⟨queryBytes, rfl, by decide, query_decodes⟩⟩
    (fun _ _ ht => question_inv rfl (by decide) (by decide) (by decide) (by decide) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  have hT2' : T2 = held := by rw [hT2]; decide +kernel
  subst hT2'
  have hadv : advance config held 0 = held := by decide +kernel
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .tick 0) trivial
    (P := fun t => t = { held with asked := [], output := [output] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hmid := service_nil_inv hs
    subst hmid
    have hfinal := answerAll_one_inv rfl ha
    subst hfinal
    exact ⟨ho, by decide +kernel⟩)
  subst hT3
  obtain ⟨o4, T4, _, _⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  simp only [inputs, run_cons, run_nil, o1, o2, o3, o4]

theorem exhaustion_model_run :
    (modelEngine.run (modelEngine.start config) inputs).1 = [none, none, none, some output] :=
  exhaustion_run model_obligations

/-- Every failing class preserves the temporary error in the aggregate. -/
theorem any_failure_propagates (zs : List Zone) (fuel : Nat) (q : Question)
    (hq : q.qclass.val = 255)
    (hf : ∃ cls ∈ (zs.map (·.rclass)).eraseDups,
      (answerIn zs q.qtype.val cls fuel q.qname [] none).rcode = 2) :
    (authorityPlan zs fuel q).rcode = 2 := by
  obtain ⟨cls, hm, hcode⟩ := hf
  have hp : ((zs.map (·.rclass)).eraseDups.map fun cls =>
      answerIn zs q.qtype.val cls fuel q.qname [] none).any (fun p => p.rcode == 2) = true := by
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_map.mpr ⟨cls, hm, rfl⟩, by simp [hcode]⟩
  simp only [authorityPlan, hq, ↓reduceIte, hp]

#print axioms config_admitted
#print axioms zones_valid
#print axioms old_aggregation_selection
#print axioms old_response_violates_negative_contract
#print axioms corrected_selection
#print axioms old_output_rejected
#print axioms corrected_answer_step
#print axioms answer_step_only
#print axioms old_answer_step_rejected
#print axioms query_decodes
#print axioms exhaustion_run
#print axioms exhaustion_model_run
#print axioms any_failure_propagates

end DnsEngine.Exhaustion

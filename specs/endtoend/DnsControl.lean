import Ingress

namespace EndToEnd.DnsControl

open DnsEngine DnsEngine.Interface DnsEngine.Satisfiable

/-- The same zone remains installed while each admitted query takes a fresh handle. -/
def idle (nextHandle : Nat) : State := { zones := [zone], nextHandle }

private def held (n : Nat) : State :=
  { idle (n + 1) with asked := [{ heldQuestion with handle := n }] }

private def pending (n : Nat) (o : Output) : State := { idle n with output := [o] }

def inputs : List Input :=
  [.replaceZones [zone], Ingress.input .query, .tick 0, .drain,
   Ingress.input .malformed, .drain, Ingress.input .query, .tick 0, .drain]

def outputs : List (Option Output) :=
  [none, none, none, some serverResponse, none, some formErrOut, none, none, some serverResponse]

private def Step (s : State) (i : Input) (o : Option Output) (t : State) : Prop :=
  Transition modelConfig s i o t ∧ modelStep modelConfig s i = (o, t)

private theorem checked {s t : State} {i : Input} {o : Option Output}
    (connected : AskedConnected s) (admitted : InputBelow modelConfig s i)
    (forced : ∀ x u, Transition modelConfig s i x u → x = o ∧ u = t) : Step s i o t := by
  have step := modelStep_transition modelConfig_admitted connected admitted
  obtain ⟨out, state⟩ := forced _ _ step
  exact ⟨out ▸ state ▸ step, Prod.ext out state⟩

private theorem install : Step {} (.replaceZones [zone]) none (idle 0) :=
  checked (fun _ h => by cases h) zone_provisioned
    (fun _ _ t => replaceZones_inv zones_valid t)

private theorem query (n : Nat) : Step (idle n) (Ingress.input .query) none (held n) := by
  refine checked (s := idle n) (fun _ h => by cases h) (i := Ingress.input .query)
    (Ingress.dns_admits .query) ?_
  intro o t transition
  exact question_inv (cfg := modelConfig) (s := idle n) rfl rfl (by decide) (by decide)
    (Nat.zero_lt_succ 0) rfl
    (fun x hx => serverRoute_udp (by decide : listener.addr ∈ modelConfig.unicastAddresses) hx)
    transition

private theorem answer (n : Nat) : Step (held n) (.tick 0) none (pending (n + 1) serverResponse) := by
  refine checked (s := held n) (i := .tick 0) ?_ trivial ?_
  · intro a h
    have eq : a = { heldQuestion with handle := n } := List.mem_singleton.mp h
    subst a
    rfl
  · intro o t transition
    obtain ⟨ho, mid, final, scheduled, answered, rfl⟩ := tick_inv transition
    have advanced : advance modelConfig (held n) 0 = held n := rfl
    rw [advanced] at scheduled
    obtain rfl := service_nil_inv scheduled
    obtain rfl := answerAll_one_inv rfl answered
    refine ⟨ho, ?_⟩
    simp only [answerQuestion, held, idle, heldQuestion, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ite_false, List.filter_nil]
    rfl

private theorem malformed (n : Nat) :
    Step (idle n) (Ingress.input .malformed) none (pending n formErrOut) := by
  refine checked (s := idle n) (i := Ingress.input .malformed) (fun _ h => by cases h)
    (Ingress.dns_admits .malformed) ?_
  intro o t transition
  exact malformed_inv rfl rfl rfl rfl rfl
    (fun x hx => serverRoute_udp (by decide : listener.addr ∈ modelConfig.unicastAddresses) hx)
    transition

private theorem drain (n : Nat) (o : Output) : Step (pending n o) .drain (some o) (idle n) :=
  checked (fun _ h => by cases h) trivial (fun _ _ t => drain_inv rfl t)

private def Trace (s : State) (ins : List Input) (obs : List (Option Output)) (t : State) : Prop :=
  Run modelConfig s ins obs t ∧ modelEngine.run (modelConfig, s) ins = (obs, (modelConfig, t))

private theorem cons {s m t i o ins obs} (one : Step s i o m) (rest : Trace m ins obs t) :
    Trace s (i :: ins) (o :: obs) t := by
  refine ⟨.cons _ _ _ _ _ _ _ one.1 rest.1, ?_⟩
  have execution := rest.2
  change (modelEngine.run (modelConfig, m) ins) = _ at execution
  have chosen : modelEngine.step (modelConfig, s) i = (o, (modelConfig, m)) := by
    simp only [modelEngine, one.2]
  simp only [Engine.run, chosen, execution]

/-- One model run and its RFC transitions install the zone once, answer the
first query, emit FORMERR, and answer the repeated query with a fresh handle. -/
theorem persistent :
    Run modelConfig {} inputs outputs (idle 2) ∧
      modelEngine.run (modelEngine.start modelConfig) inputs = (outputs, (modelConfig, idle 2)) := by
  exact cons install (cons (query 0) (cons (answer 0) (cons (drain 1 serverResponse)
    (cons (malformed 1) (cons (drain 1 formErrOut) (cons (query 1) (cons (answer 1)
    (cons (drain 2 serverResponse) ⟨.nil _, rfl⟩))))))))

#print axioms persistent

end EndToEnd.DnsControl

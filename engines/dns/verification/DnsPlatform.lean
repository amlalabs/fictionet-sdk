import DnsSatisfiable
import DnsZoneProvisioned

/-!
An explicit platform for the model: independent uniform draws over every
query ID and every usable source port, and two separately provisioned hosts
that actually answer an authoritative query. These are platform and deployment
facts, rather than extra hypotheses on the DNS transition relation.
-/

namespace DnsEngine.Platform

open Dns (Bytes Name Endpoint)
open DnsEngine.Interface DnsEngine.Satisfiable

/-- The source-port range has one low port and 64512 high ports. -/
def portAt (index : Fin 64513) : Fin (2^16) :=
  if index.val = 0 then 53 else ⟨index.val + 1023, by have := index.isLt; omega⟩

/-- A finite seed has an independent coordinate for every ID and port. -/
abbrev Seed := Fin (2^16) × Fin 64513

def draw (seed : Seed) : Fin (2^16) × Fin (2^16) := (seed.1, portAt seed.2)

theorem portAt_usable (index : Fin 64513) : UsablePort modelConfig (portAt index) := by
  unfold portAt
  split
  · decide
  · rename_i hn
    exact ⟨Or.inr (by change 1024 ≤ index.val + 1023; omega), by simp [modelConfig]⟩

theorem portAt_injective {a b : Fin 64513} (h : portAt a = portAt b) : a = b := by
  apply Fin.ext
  have hv := congrArg Fin.val h
  have value : ∀ index : Fin 64513,
      (portAt index).val = if index.val = 0 then 53 else index.val + 1023 := by
    intro index
    unfold portAt
    split <;> rfl
  rw [value, value] at hv
  split at hv <;> split at hv <;> omega

theorem portAt_complete (port : Fin (2^16)) (hp : UsablePort modelConfig port) :
    ∃ index, portAt index = port := by
  rcases hp.1 with low | high
  · refine ⟨0, ?_⟩
    apply Fin.ext
    change 53 = port.val
    exact low.symm
  · let index : Fin 64513 := ⟨port.val - 1023, by have := port.isLt; omega⟩
    refine ⟨index, ?_⟩
    have hn : index.val ≠ 0 := by dsimp [index]; omega
    apply Fin.ext
    simp only [portAt, hn, ↓reduceIte]
    dsimp [index]
    omega

theorem draw_bijection :
    (∀ a b, draw a = draw b → a = b) ∧
    (∀ id port, UsablePort modelConfig port → ∃ seed, draw seed = (id, port)) ∧
    (∀ seed, UsablePort modelConfig (draw seed).2) := by
  refine ⟨?_, ?_, fun seed => portAt_usable seed.2⟩
  · intro a b h
    apply Prod.ext
    · have hi := congrArg (fun x : Fin (2^16) × Fin (2^16) => x.1) h
      exact hi
    · exact portAt_injective (congrArg Prod.snd h)
  · intro id port hp
    obtain ⟨index, hi⟩ := portAt_complete port hp
    exact ⟨(id, index), Prod.ext rfl hi⟩

/-- Every finite seed has equal unit weight after every input history.
The bijection above gives exactly one seed to every admitted pair. -/
def weight (_history : List Input) (_id port : Fin (2^16)) : Nat :=
  if UsablePort modelConfig port then 1 else 0

theorem ideal : IdealEntropy modelConfig weight :=
  fun _ => ⟨1, by decide, fun _ _ => rfl⟩

theorem full_support (history : List Input) (id port : Fin (2^16)) :
    0 < weight history id port ↔ UsablePort modelConfig port := by
  simp only [weight]
  split <;> simp_all

theorem history_independent (before after : List Input) (id port : Fin (2^16)) :
    weight before id port = weight after id port := rfl

theorem from_iff (inputs : List Input) :
    EntropyFrom weight inputs ↔
      ∀ id port, Input.entropy id port ∈ inputs → UsablePort modelConfig port := by
  constructor
  · intro h id port hm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    exact (full_support _ _ _).mp (h i id port hi)
  · intro h i id port hi
    exact (full_support _ _ _).mpr (h id port (List.mem_of_getElem? hi))

/-- The resolver, retry and TCP fallback runs use supported provider draws.
This connects the entropy model to real runs, rather than only its measure. -/
theorem runs_from :
    EntropyFrom weight clientInputs ∧ EntropyFrom weight retryInputs ∧
      EntropyFrom weight tcInputs := by
  simp only [from_iff]
  constructor
  · intro id port hm
    simp only [clientInputs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h <;> cases h
    decide
  constructor
  · intro id port hm
    simp only [retryInputs, clientPrefixInputs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (h | h | h | h) | (h | h | h) <;> cases h <;> decide
  · intro id port hm
    simp only [tcInputs, clientPrefixInputs, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (h | h | h | h) | (h | h | h | h | h | h | h | h | h) <;>
      cases h <;> decide

/-- The two values identify independently stored host instances, rather than
two names or addresses of one host. -/
inductive Server where
  | primary | backup
  deriving DecidableEq

def binding : Server → Endpoint
  | .primary => listener
  | .backup => ⟨[192, 0, 2, 54], 53⟩

def sourceBinding : Server → Endpoint
  | .primary => source
  | .backup => ⟨[192, 0, 2, 55], 40000⟩

def config (server : Server) : Config :=
  { modelConfig with
    listeners := [binding server], sources := [sourceBinding server],
    unicastAddresses := [(binding server).addr, (sourceBinding server).addr] }

theorem config_admitted (server : Server) : Admitted (config server) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro _
    exact ⟨binding server, List.mem_singleton.mpr rfl, by cases server <;> rfl⟩
  · intro e he
    simp only [config, List.mem_singleton] at he
    subst he
    cases server <;> decide
  · intro e he
    simp only [config, List.mem_singleton] at he
    subst he
    cases server <;> decide
  · intro l hl
    simp only [config, List.mem_singleton] at hl
    subst hl
    exact Or.inl (by cases server <;> decide)

theorem independent_hosts :
    Server.primary ≠ Server.backup ∧
    (binding .primary).addr ≠ (binding .backup).addr ∧
    (sourceBinding .primary).addr ≠ (sourceBinding .backup).addr := by decide

/-- Other service bindings live on the authoritative hosts' addresses, not
the resolver's source address. The resolver's own source binding is not an
unavailable competing service. No administrator reserves another port. -/
def unavailable (port : Fin (2^16)) : Prop :=
  ∃ other ∈ [binding .primary, binding .backup],
    other.addr = clientAddr ∧ other.port = port

theorem source_ports_available : ∀ port, ¬ unavailable port := by
  intro port ⟨other, hm, ha, _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> cases ha

theorem exclusions_unavailable : PortExclusionsUnavailable modelConfig unavailable := by
  intro port hm
  cases hm

def route (server : Server) : Route := .udp (binding server) peer

def held (server : Server) : State :=
  { zones := [zone], asked := [⟨0, route server, wwwQuery, [zone], 5000⟩], nextHandle := 1 }

def response (server : Server) : Output :=
  .respond (route server) (.query wwwQuery) wwwAnswer 512 (availableAddresses [zone])

def inputs (server : Server) : List Input :=
  [.replaceZones [zone], .message (route server) wwwQuery wwwQueryBytes.length, .tick 0, .drain]

/-- Every obligated engine on either independently configured host serves the
zone, receives a query, and returns its actual authoritative address answer. -/
theorem replica_run {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) (server : Server) :
    (impl.run (impl.start (config server)) (inputs server)).1 =
      [none, none, none, some (response server)] := by
  have hc := config_admitted server
  have a0 := At.start h hc
  obtain ⟨o1, T1, hT1, a1⟩ := a0.next h hc (i := .replaceZones [zone])
    (DnsEngine.Interface.zonesValid_provisioned zones_valid)
    (fun _ _ ht => replaceZones_inv zones_valid ht)
  subst hT1
  have hl : (binding server).addr ∈ (config server).unicastAddresses := by
    exact List.mem_cons_self
  obtain ⟨o2, T2, hT2, a2⟩ := a1.next h hc
    (i := .message (route server) wwwQuery wwwQueryBytes.length)
    ⟨⟨by cases server <;> decide, by cases server <;> decide,
       Or.inl (List.mem_singleton.mpr rfl)⟩,
      by cases server <;> decide,
      ⟨wwwQueryBytes, rfl, by decide, wwwQueryBytes_decode⟩⟩
    (fun _ _ ht => question_inv rfl (by cases server <;> decide) (by decide)
      (by cases server <;> decide) (by cases server <;> decide) rfl
      (fun x hx => serverRoute_udp hl hx) ht)
  have hT2' : T2 = held server := by rw [hT2]; cases server <;> decide
  subst hT2'
  have hadv : advance (config server) (held server) 0 = held server := by
    cases server <;> decide
  obtain ⟨o3, T3, hT3, a3⟩ := a2.next h hc (i := .tick 0) trivial
    (P := fun t => t = { held server with asked := [], output := [response server] }) (by
    intro o t ht
    obtain ⟨ho, mid, final, hs, ha, rfl⟩ := tick_inv ht
    rw [hadv] at hs
    have hmid := service_nil_inv hs
    subst hmid
    have hfinal := answerAll_one_inv rfl ha
    subst hfinal
    exact ⟨ho, by cases server <;> decide⟩)
  subst hT3
  obtain ⟨o4, T4, _, _⟩ := a3.next h hc (i := .drain) trivial
    (fun _ _ ht => drain_inv rfl ht)
  simp only [inputs, run_cons, run_nil, o1, o2, o3, o4]

theorem response_writes (server : Server) : Writes (response server) wwwAnswerBytes :=
  responseWire_whole wwwAnswer_packetized wwwAnswer_responseTo (by rw [wwwAnswer_eq])
    wwwAnswer_encodes (by decide)

/-- Availability is actual service by the model on this host: valid admitted
configuration, a forced load/query/reply run, a nonempty authoritative answer,
and an actual host write. Both hosts retain their own engine state. -/
def available (server : Server) (origin : Name) (cls : Fin (2^16)) : Prop :=
  origin = zone.origin ∧ cls = zone.rclass ∧ Admitted (config server) ∧
  (modelEngine.run (modelEngine.start (config server)) (inputs server)).1 =
    [none, none, none, some (response server)] ∧
  wwwAnswer.header.aa = true ∧ wwwAddress ∈ wwwAnswer.answer ∧
  (modelHost.write (response server)).isSome

theorem actually_available (server : Server) : available server zone.origin zone.rclass := by
  exact ⟨rfl, rfl, config_admitted server, replica_run model_obligations server,
    by rw [wwwAnswer_eq], by rw [wwwAnswer_eq]; exact List.mem_singleton.mpr rfl,
    model_obligations.writeComplete _ ⟨_, response_writes server⟩⟩

theorem two_authoritative_servers : ZoneAvailableOnTwoServers available zone :=
  ⟨.primary, .backup, by decide, actually_available .primary, actually_available .backup⟩

theorem platform_witness :
    IdealEntropy modelConfig weight ∧
    (∀ history id port, 0 < weight history id port ↔ UsablePort modelConfig port) ∧
    EntropyFrom weight clientInputs ∧ EntropyFrom weight retryInputs ∧
    EntropyFrom weight tcInputs ∧
    PortExclusionsUnavailable modelConfig unavailable ∧
    (∀ port, ¬ unavailable port) ∧ ZoneAvailableOnTwoServers available zone :=
  ⟨ideal, full_support, runs_from.1, runs_from.2.1, runs_from.2.2,
    exclusions_unavailable, source_ports_available, two_authoritative_servers⟩

#print axioms portAt_usable
#print axioms portAt_injective
#print axioms portAt_complete
#print axioms draw_bijection
#print axioms ideal
#print axioms full_support
#print axioms history_independent
#print axioms from_iff
#print axioms runs_from
#print axioms config_admitted
#print axioms independent_hosts
#print axioms source_ports_available
#print axioms exclusions_unavailable
#print axioms replica_run
#print axioms response_writes
#print axioms actually_available
#print axioms two_authoritative_servers
#print axioms platform_witness

end DnsEngine.Platform

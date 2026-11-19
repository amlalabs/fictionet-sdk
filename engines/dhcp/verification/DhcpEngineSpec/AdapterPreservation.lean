import DhcpEngineSpec.TranslatedCodec
import DhcpEngineSpec.ClientProgress
import DhcpEngineSpec.ServerProgress

/-! Composition of the existing adapters with the engine API. An accepted
wire message is passed unchanged to the engine step. A wire send must come
from the step's actual drained output. The supported configuration, the
restart (server) and the action domain of decision 1 are premises. A
client receive and a drain on either side are enabled at every reachable
state (`ClientProgress.receive_enabled`, `ClientProgress.drain_enabled_run`,
`ServerProgress.drain_enabled_run`), so those theorems have no enabled
premise; the server receive keeps it. -/

namespace DhcpEngineSpec.AdapterPreservation

def clientReceive {σ : Type} (impl : Interface.Client σ) (r : Entropy)
    (st : σ) (payload : Dhcp.Bytes) : Option (Option ClientObservation × σ) :=
  (impl.receive payload).map (fun m => impl.step r st (.receive m))

def serverReceive {σ : Type} (impl : Interface.Server σ) (r : Entropy)
    (st : σ) (input : Interface.Inbound) : Option (Option ServerObservation × σ) :=
  (impl.receive input).map (fun m => impl.step r st (.receive m))

/-- A payload the adapter accepts is taken by the engine: its message has
an allowed transition at every reachable state (`receive_enabled`), so the
step reports an observation and makes that transition. -/
theorem client_receive_preserves {σ : Type} {impl : Interface.Client σ}
    {c : ClientConfig} (laws : Interface.ClientObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r st payload observation after}
    (reachable : impl.Reachable c r st)
    (admitted : ∀ m, impl.receive payload = some m → impl.admits (impl.view st) (.receive m))
    (result : clientReceive impl r st payload = some (observation, after)) :
    ∃ m w o, Interface.Deliverable payload w ∧ Interface.ofWire w = some m ∧
      observation = some o ∧
      ClientTransition c r (impl.view st) (.receive m) o (impl.view after) := by
  obtain ⟨m, accepted, actual⟩ := Option.map_eq_some_iff.1 result
  obtain ⟨w, wire, projection⟩ := laws.receiveSound _ _ accepted
  obtain ⟨acts, os, run⟩ := laws.toClientLaws.reachable_run sound supported reachable
  obtain ⟨o, reported, step⟩ := laws.step sound supported r st (.receive m) reachable
    (admitted m accepted) (ClientProgress.receive_enabled run m)
  rw [actual] at reported step
  exact ⟨m, w, o, wire, projection, reported, step⟩

/-- The refusal side, for the actions the spec can refuse: a command in
the domain with no allowed transition (`boot` or `inform` when not
STOPPED, `inform 0`, `renewEarly` when not BOUND with a lease, `release`
with no lease) is refused (no observation), the state it stands for is
unchanged, and the state after it is reachable, so the run goes on. -/
theorem client_command_refused {σ : Type} {impl : Interface.Client σ}
    {c : ClientConfig} (laws : Interface.ClientObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r st} {k : ClientCommand}
    (reachable : impl.Reachable c r st)
    (admitted : impl.admits (impl.view st) (.command k))
    (disabled : ¬ ∃ o t, ClientTransition c r (impl.view st) (.command k) o t) :
    (impl.step r st (.command k)).1 = none ∧
      impl.view (impl.step r st (.command k)).2 = impl.view st ∧
      impl.Reachable c r (impl.step r st (.command k)).2 :=
  ⟨(laws.refuse sound supported r st _ reachable admitted disabled).1,
    (laws.refuse sound supported r st _ reachable admitted disabled).2,
    .refused reachable admitted disabled⟩

/-- A payload the adapter accepts, whose message the engine can take, is
taken: the step reports an observation and makes an allowed transition.
The server keeps the enabled premise: no theorem shows a server receive
enabled at every reachable state (an offer needs a packing that fits,
`LeaseReply`, and only INFORM has an unrepresentable-reply rule). -/
theorem server_receive_preserves {σ : Type} {impl : Interface.Server σ}
    {c : ServerConfig} (laws : Interface.ServerObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r now committed unavailable st input observation after}
    (database : DatabaseSound now committed unavailable)
    (restored : impl.restores now committed unavailable)
    (reachable : impl.Reachable c r now committed unavailable st)
    (admitted : ∀ m, impl.receive input = some m → impl.admits (impl.view st) (.receive m))
    (enabled : ∀ m, impl.receive input = some m →
      ∃ o t, ServerTransition c r (impl.view st) (.receive m) o t)
    (result : serverReceive impl r st input = some (observation, after)) :
    ∃ m w o, Interface.Deliverable input.payload w ∧ Interface.ofWire w = some m.message ∧
      m.interfaceAddress = input.interfaceAddress ∧
      m.directUnicastPossible = input.directUnicastPossible ∧ observation = some o ∧
      ServerTransition c r (impl.view st) (.receive m) o (impl.view after) := by
  obtain ⟨m, accepted, actual⟩ := Option.map_eq_some_iff.1 result
  obtain ⟨⟨w, wire, projection⟩, address, unicast⟩ := laws.receiveSound _ _ accepted
  obtain ⟨o, reported, step⟩ := laws.step sound supported r now committed unavailable st
    (.receive m) database restored reachable (admitted m accepted) (enabled m accepted)
  rw [actual] at reported step
  exact ⟨m, w, o, wire, projection, address, unicast, reported, step⟩

/-- The refusal side for the server: an action in the domain with no
allowed transition (a storage completion with no write outstanding, or a
receive or probe no rule takes) is refused (no observation), the state it
stands for is unchanged, and the run goes on. A blocked receive or probe
is not a refusal: it is the transition `.blocked`, which the `step`
obligation reports as `some .blocked`. -/
theorem server_refused {σ : Type} {impl : Interface.Server σ}
    {c : ServerConfig} (laws : Interface.ServerObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r now committed unavailable st} {a : ServerAction}
    (database : DatabaseSound now committed unavailable)
    (restored : impl.restores now committed unavailable)
    (reachable : impl.Reachable c r now committed unavailable st)
    (admitted : impl.admits (impl.view st) a)
    (disabled : ¬ ∃ o t, ServerTransition c r (impl.view st) a o t) :
    (impl.step r st a).1 = none ∧ impl.view (impl.step r st a).2 = impl.view st ∧
      impl.Reachable c r now committed unavailable (impl.step r st a).2 :=
  ⟨(laws.refuse sound supported r now committed unavailable st a database restored reachable
      admitted disabled).1,
    (laws.refuse sound supported r now committed unavailable st a database restored reachable
      admitted disabled).2,
    .refused reachable admitted disabled⟩

/-- Rejection returns before the engine is invoked; it is not represented
as an invented engine transition that could skip an outstanding timer. -/
theorem client_rejected {σ : Type} (impl : Interface.Client σ) (r st payload)
    (rejected : impl.receive payload = none) : clientReceive impl r st payload = none := by
  simp [clientReceive, rejected]

theorem server_rejected {σ : Type} (impl : Interface.Server σ) (r st input)
    (rejected : impl.receive input = none) : serverReceive impl r st input = none := by
  simp [serverReceive, rejected]

def clientEncode {σ : Type} (impl : Interface.Client σ) :
    Option ClientObservation → Option Dhcp.Interface.Outgoing
  | some (.output (some (.send x))) => impl.send x
  | _ => none

def serverEncode {σ : Type} (impl : Interface.Server σ) (request : Dhcp.Message) :
    Option ServerObservation → Option Dhcp.Interface.Outgoing
  | some (.output (some (.send x))) => impl.send request x
  | _ => none

/-- Encoding the result of a drain neither manufactures a send nor changes
the engine state or its notices. Every emitted datagram witnesses the
original drain transition and the message/destination it emitted. A
drain is enabled at every reachable state (`drain_enabled_run`). -/
theorem client_send_preserves {σ : Type} {impl : Interface.Client σ}
    {c : ClientConfig} (laws : Interface.ClientObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r st datagram} (reachable : impl.Reachable c r st)
    (admitted : impl.admits (impl.view st) .drain)
    (emitted : clientEncode impl (impl.step r st .drain).1 = some datagram) :
    ∃ x, ClientTransition c r (impl.view st) .drain (.output (some (.send x)))
      (impl.view (impl.step r st .drain).2) ∧ Interface.ClientDatagram x.message x.dest datagram := by
  obtain ⟨acts, os, run⟩ := laws.toClientLaws.reachable_run sound supported reachable
  obtain ⟨o, observation, step⟩ := laws.step sound supported r st .drain reachable admitted
    (ClientProgress.drain_enabled_run run)
  rw [observation] at emitted
  cases o <;> simp only [clientEncode] at emitted
  all_goals try contradiction
  rename_i output
  cases output
  all_goals try contradiction
  rename_i output
  cases output
  all_goals try contradiction
  exact ⟨_, step, laws.sendSound _ _ emitted⟩

/-- The server's send: a drain is enabled at every reachable state
(`ServerProgress.drain_enabled_run`), so it has no enabled premise. -/
theorem server_send_preserves {σ : Type} {impl : Interface.Server σ}
    {c : ServerConfig} (laws : Interface.ServerObligations c impl) (sound : c.Sound)
    (supported : impl.supports c) {r now committed unavailable st request datagram}
    (database : DatabaseSound now committed unavailable)
    (restored : impl.restores now committed unavailable)
    (reachable : impl.Reachable c r now committed unavailable st)
    (admitted : impl.admits (impl.view st) .drain)
    (emitted : serverEncode impl request (impl.step r st .drain).1 = some datagram) :
    ∃ x, ServerTransition c r (impl.view st) .drain (.output (some (.send x)))
      (impl.view (impl.step r st .drain).2) ∧
      Interface.ServerDatagram request x.message x.dest datagram := by
  obtain ⟨acts, os, run⟩ :=
    laws.toServerLaws.reachable_run sound supported database restored reachable
  obtain ⟨o, observation, step⟩ := laws.step sound supported r now committed unavailable st
    .drain database restored reachable admitted (ServerProgress.drain_enabled_run run)
  rw [observation] at emitted
  cases o <;> simp only [serverEncode] at emitted
  all_goals try contradiction
  rename_i output
  cases output
  all_goals try contradiction
  rename_i output
  cases output
  all_goals try contradiction
  exact ⟨_, step, laws.sendSound _ _ _ emitted⟩

/-- The obligations used above are supplied, for every configuration,
by the actual translated receive adapter and the existing spec encoder.
The engine step remains the noncomputable specification model. -/
theorem translated_instances (cc : ClientConfig) (sc : ServerConfig) :
    Interface.ClientObligations cc (TranslatedCodec.client cc) ∧
    Interface.ServerObligations sc (TranslatedCodec.server sc) :=
  ⟨TranslatedCodec.client_obligations cc, TranslatedCodec.server_obligations sc⟩

theorem translated_client_receive (c : ClientConfig) (sound : c.Sound)
    {r st payload observation after}
    (reachable : (TranslatedCodec.client c).Reachable c r st)
    (result : clientReceive (TranslatedCodec.client c) r st payload = some (observation, after)) :
    ∃ m w o, Interface.Deliverable payload w ∧ Interface.ofWire w = some m ∧
      observation = some o ∧ ClientTransition c r st (.receive m) o after :=
  client_receive_preserves (TranslatedCodec.client_obligations c) sound trivial reachable
    (fun _ _ => trivial) result

theorem translated_server_receive (c : ServerConfig) (sound : c.Sound)
    {r now committed unavailable st input observation after}
    (database : DatabaseSound now committed unavailable)
    (reachable : (TranslatedCodec.server c).Reachable c r now committed unavailable st)
    (enabled : ∀ m, (TranslatedCodec.server c).receive input = some m →
      ∃ o t, ServerTransition c r st (.receive m) o t)
    (result : serverReceive (TranslatedCodec.server c) r st input = some (observation, after)) :
    ∃ m w o, Interface.Deliverable input.payload w ∧ Interface.ofWire w = some m.message ∧
      m.interfaceAddress = input.interfaceAddress ∧
      m.directUnicastPossible = input.directUnicastPossible ∧ observation = some o ∧
      ServerTransition c r st (.receive m) o after :=
  server_receive_preserves (TranslatedCodec.server_obligations c) sound trivial database trivial
    reachable (fun _ _ => trivial) enabled result

theorem translated_client_send (c : ClientConfig) (sound : c.Sound)
    {r st datagram} (reachable : (TranslatedCodec.client c).Reachable c r st)
    (emitted : clientEncode (TranslatedCodec.client c)
      ((TranslatedCodec.client c).step r st .drain).1 = some datagram) :
    ∃ x, ClientTransition c r st .drain (.output (some (.send x)))
      ((TranslatedCodec.client c).step r st .drain).2 ∧
      Interface.ClientDatagram x.message x.dest datagram :=
  client_send_preserves (TranslatedCodec.client_obligations c) sound trivial reachable trivial
    emitted

theorem translated_server_send (c : ServerConfig) (sound : c.Sound)
    {r now committed unavailable st request datagram}
    (database : DatabaseSound now committed unavailable)
    (reachable : (TranslatedCodec.server c).Reachable c r now committed unavailable st)
    (emitted : serverEncode (TranslatedCodec.server c) request
      ((TranslatedCodec.server c).step r st .drain).1 = some datagram) :
    ∃ x, ServerTransition c r st .drain (.output (some (.send x)))
      ((TranslatedCodec.server c).step r st .drain).2 ∧
      Interface.ServerDatagram request x.message x.dest datagram :=
  server_send_preserves (TranslatedCodec.server_obligations c) sound trivial database trivial
    reachable trivial emitted

#print axioms client_receive_preserves
#print axioms client_command_refused
#print axioms server_receive_preserves
#print axioms server_refused
#print axioms client_send_preserves
#print axioms server_send_preserves
#print axioms translated_instances
#print axioms translated_client_receive
#print axioms translated_server_receive
#print axioms translated_client_send
#print axioms translated_server_send


/-! A sent datagram from the translated codec must come from the FIFO item
actually drained by the engine, with its real successor state. These need no
reachability or enabled-action premise. The model uses the translated receive
decoder and the specification encoder; these are not Rust engine proofs. -/

theorem translated_client_drain_preserves (c : ClientConfig) (r : Entropy) (s : ClientState)
    (x : Send) (datagram : Dhcp.Interface.Outgoing)
    (drained : ((TranslatedCodec.client c).step r s .drain).1 = some (.output (some (.send x))))
    (encoded : (TranslatedCodec.client c).send x = some datagram) :
    ClientTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.client c).step r s .drain).2 ∧
    (∃ rest, s.outputs = .send x :: rest ∧
      ClientPump c r { s with outputs := rest } ((TranslatedCodec.client c).step r s .drain).2) ∧
    Interface.ClientDatagram x.message x.dest datagram := by
  have transition : ClientTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.client c).step r s .drain).2 := by
    change (Satisfiable.clientReport c r s .drain).1 = _ at drained
    change ClientTransition c r s .drain _ (Satisfiable.clientReport c r s .drain).2
    by_cases enabled : ∃ o t, ClientTransition c r s .drain o t
    · obtain ⟨o, reported, chosen⟩ := Satisfiable.clientReport_spec enabled
      rw [drained, Option.some.injEq] at reported
      rw [reported]
      exact chosen
    · rw [Satisfiable.clientReport_refused enabled] at drained
      cases drained
  refine ⟨transition, ?_, (TranslatedCodec.client_obligations c).sendSound x datagram encoded⟩
  generalize ((TranslatedCodec.client c).step r s .drain).2 = after at transition ⊢
  cases transition with
  | step operation pump =>
    cases operation with
    | drain _ rest head => exact ⟨rest, head, pump⟩

theorem translated_server_drain_preserves (c : ServerConfig) (r : Entropy) (s : ServerState)
    (request : Dhcp.Message) (x : Send) (datagram : Dhcp.Interface.Outgoing)
    (drained : ((TranslatedCodec.server c).step r s .drain).1 = some (.output (some (.send x))))
    (encoded : (TranslatedCodec.server c).send request x = some datagram) :
    ServerTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.server c).step r s .drain).2 ∧
    (∃ rest, s.outputs = .send x :: rest ∧
      ((TranslatedCodec.server c).step r s .drain).2 = { s with outputs := rest }) ∧
    Interface.ServerDatagram request x.message x.dest datagram := by
  have transition : ServerTransition c r s .drain (.output (some (.send x)))
      ((TranslatedCodec.server c).step r s .drain).2 := by
    change (Satisfiable.serverReport c r s .drain).1 = _ at drained
    change ServerTransition c r s .drain _ (Satisfiable.serverReport c r s .drain).2
    by_cases enabled : ∃ o t, ServerTransition c r s .drain o t
    · obtain ⟨o, reported, chosen⟩ := Satisfiable.serverReport_spec enabled
      rw [drained, Option.some.injEq] at reported
      rw [reported]
      exact chosen
    · rw [Satisfiable.serverReport_refused enabled] at drained
      cases drained
  refine ⟨transition, ?_, (TranslatedCodec.server_obligations c).sendSound request x datagram encoded⟩
  generalize ((TranslatedCodec.server c).step r s .drain).2 = after at transition ⊢
  cases transition with
  | drain _ rest head _ => exact ⟨rest, head, rfl⟩

#print axioms translated_client_drain_preserves
#print axioms translated_server_drain_preserves

end DhcpEngineSpec.AdapterPreservation

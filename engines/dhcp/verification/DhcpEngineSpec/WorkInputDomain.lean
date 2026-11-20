import DhcpEngineSpec.Satisfiable

/-! The raw engine action domain still accepts arbitrarily large retained
messages. This is the outstanding input-domain obligation of the DHCP
refinement lane. A cardinality bound on offers cannot bound later scans
of their parameter lists. No new refusal or wire-size cap is added here. -/

namespace DhcpEngineSpec.WorkInputDomain

def config : ClientConfig :=
  { Satisfiable.exampleClient with
    collectMilliseconds := 10000
    requiredOfferParameters := [1] }

theorem config_sound : config.Sound := Satisfiable.exampleClient_sound

abbrev entropy := Satisfiable.exampleEntropy

def boot : ClientState := bootClient entropy {} none

def selecting : ClientState := startClient config entropy { boot with now := 1000 }

def offer (n : Nat) : Message := {
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := 0xc000020a
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600)
  parameters := List.replicate n ⟨19, .flag false⟩ }

def retained (n : Nat) : ClientState := collectOffer config selecting (offer n)

/-- The offer is one SELECTING takes, whatever its parameter count: its
'yiaddr' 192.0.2.10 is a host address (RFC 1122 section 3.2.1.3). -/
theorem offer_actionable (n : Nat) : actionable config selecting (offer n) = true := by
  have hh : Dhcp.hostAddress 0xc000020a = true := by decide +kernel
  have hr : replyMatches config selecting (offer n) = true := rfl
  have hp : (selecting.phase == .selecting) = true := rfl
  unfold actionable
  rw [hr, hp, ite_eq_left rfl]
  show (true && ((offer n).msgType == .offer && (offer n).serverId.isSome &&
    Dhcp.hostAddress 0xc000020a)) = true
  rw [hh]
  rfl

/-- A fixed sound configuration and three legal raw operations retain an
arbitrarily long parameter list inside a single offer slot. These runs do
not assert that such a message passed the translated wire adapter. -/
theorem raw_retained_parameters (n : Nat) :
    ClientRun config entropy
      [.command (.boot none), .tick 1000, .receive (offer n)]
      [.consumed, .consumed, .consumed] (retained n) ∧
    (offer n) ∈ (retained n).offers ∧ (offer n).parameters.length = n := by
  have booted : ClientTransition config entropy {} (.command (.boot none)) .consumed boot :=
    .step (.boot (.done _ rfl) rfl (by decide)) (.done _ rfl)
  have started : ClientPump config entropy { boot with now := 1000 } selecting :=
    .step (.start _ rfl (by decide)) (.done _ rfl)
  have ticked : ClientTransition config entropy boot (.tick 1000) .consumed selecting :=
    .step (.tick (.current started)) (.done _ rfl)
  have received : ClientTransition config entropy selecting (.receive (offer n))
      .consumed (retained n) :=
    .step (.receive (.done _ rfl) (by decide) (.offer _ _ (offer_actionable n) rfl)) (.done _ rfl)
  refine ⟨?_, ?_, ?_⟩
  · exact .append (.append (.append (.nil config_sound) booted) ticked) received
  · simp [retained, collectOffer, selecting, startClient, emitClient, scheduleRetry,
      newTransaction]
  · simp [offer]

/-- Each comparison made by the required-parameter `any` scan. -/
def parameterVisits (code : UInt8) : List Parameter → Nat
  | [] => 0
  | p :: ps => 1 + if p.code == code then 0 else parameterVisits code ps

/-- At offer selection the required parameter is absent, so the actual
`acceptableOffer` query walks every one of those retained parameters. -/
theorem retained_query_work (n : Nat) :
    acceptableOffer config (offer n) = false ∧
      parameterVisits 1 (offer n).parameters = n := by
  constructor
  · simp [acceptableOffer, config, offer]
  · change parameterVisits 1 (List.replicate n ⟨19, .flag false⟩) = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, parameterVisits, ih, Nat.add_comm]

/-- No configuration-only constant bounds this later query over all raw
reachable states. The bound must instead use a proved wire-derived input
invariant, not merely the configured number of retained offers. -/
theorem no_raw_query_bound (bound : Nat) :
    ∃ actions observations s m, ClientRun config entropy actions observations s ∧
      m ∈ s.offers ∧ bound < parameterVisits 1 m.parameters := by
  obtain ⟨run, member, _⟩ := raw_retained_parameters (bound + 1)
  have work := (retained_query_work (bound + 1)).2
  exact ⟨_, _, retained (bound + 1), offer (bound + 1), run, member, by omega⟩

#print axioms raw_retained_parameters
#print axioms retained_query_work
#print axioms no_raw_query_bound

end DhcpEngineSpec.WorkInputDomain

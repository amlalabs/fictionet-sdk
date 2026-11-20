module
public import DhcpEngineSpec.OfferCapacity
public import DhcpEngineSpec.BindingCapacity
import all Batteries.Data.Except
@[expose] public section

/-! RFC 2131 sections 3.3, 4.3.1 and 4.3.4: an expired allocation can
be reused, while remembered client parameters remain separate bookkeeping.
This is a concrete specification audit, not an implementation proof. -/

namespace DhcpEngineSpec.BindingHistory

def config : ServerConfig := {
  OfferCapacity.config with
    pools := [{
      network := 0xc0000200
      mask := 0xffffff00
      addresses := [0xc000020a]
      defaultLease := .seconds 3
      maximumLease := .seconds 3 }] }

def request (id : UInt8) : Received := {
  OfferCapacity.packet id with
    message := { (OfferCapacity.packet id).message with
      msgType := .request, serverId := some 0xc0000201,
      requestedIp := some 0xc000020a } }

def reply (id : UInt8) : Message := {
  replyBase config (request id).message .ack 0xc0000201 with
    yiaddr := 0xc000020a, leaseTime := some (.seconds 3),
    renewalTime := some (.seconds 1), rebindingTime := some (.seconds 2),
    diagnostic := none }

def destination (id : UInt8) : Dest := serverDestination (request id).message (reply id)

theorem config_sound : config.Sound := by
  simp [ServerConfig.Sound, config, OfferCapacity.config, Dhcp.durLe, onSubnet]

theorem reply_fits (id : UInt8) : Fits (reply id) 576 := by
  refine ⟨⟨[(53, 1), (54, 4), (51, 4), (58, 4), (59, 4)], [], []⟩, ?_⟩
  dsimp only [reply, replyBase, request, OfferCapacity.packet, config,
    OfferCapacity.config, optionLengths]
  decide

theorem reply_allowed (s : ServerState) (id : UInt8) (word : UInt32)
    (empty : ((bindingFor s (clientKey (request id).message)).map (·.parameters)).getD [] = []) :
    LeaseReply config s (request id) 0 0xc000020a .ack (.seconds 3) word (reply id) := by
  refine ⟨0xc0000201, by simp [serverIdentifiers, config, OfferCapacity.config,
    request, OfferCapacity.packet], ?_, ?_⟩
  · rw [empty]
    change Packed [] (request id).message
      { replyBase config (request id).message .ack 0xc0000201 with
        yiaddr := 0xc000020a, leaseTime := some (.seconds 3),
        renewalTime := some (.seconds 1), rebindingTime := some (.seconds 2) } (reply id)
    refine ⟨rfl, Or.inl rfl, Or.inl rfl, Subselection.nil _, Or.inr rfl, reply_fits id, ?_⟩
    intro other _ _ _ sub _ _
    have empty : other.parameters = [] := sub.of_nil
    simp [empty]
  · simp [leaseFrom, reply, replyBase, config, OfferCapacity.config,
      request, OfferCapacity.packet, relativeTimer, deadline, Dhcp.ltT]
    decide

theorem duration_allowed (s : ServerState) (id : UInt8) :
    AckDuration config s (request id).message 0 (.seconds 3) (.seconds 3) := by
  refine ⟨by decide, ?_, Or.inl rfl⟩
  intro a kind
  have selecting : requestKind (request id).message =
      some (.selecting 0xc0000201 0xc000020a) := rfl
  rw [selecting] at kind
  cases kind

def committed : ServerState := commitBinding {} (request 1).message (reply 1) 0
  (deadline 0 (.seconds 3)) (destination 1)
def waiting : ServerState := { committed with outputs := [], storage := .waiting }
def completed : ServerState := {
  waiting with storage := .ready, outputs := waiting.afterStored, afterStored := [] }
def idle : ServerState := { completed with outputs := [] }
def expired : ServerState := serverTick idle 3000
def reassigned : ServerState := commitBinding (serverTick expired 0)
  (request 2).message (reply 2) 0 (deadline (serverTick expired 0).now (.seconds 3)) (destination 2)

/-- The former key-only replacement, including the original durable
write and deferred ACK. It is retained for the old counterexample. -/
def formerCommit (s : ServerState) (request reply : Message) (pool : Nat)
    (duration : Dhcp.Duration) (dest : Dest) : ServerState :=
  let b : Binding := {
    key := clientKey request, address := reply.yiaddr, pool,
    committedAt := s.now, expires := deadline s.now duration,
    renewalTime := reply.renewalTime, rebindingTime := reply.rebindingTime,
    active := true, parameters := reply.parameters }
  let bindings := b :: s.bindings.filter (fun old => old.key != b.key)
  { s with
    bindings, entropyIndex := s.entropyIndex + 1,
    offers := s.offers.filter (fun o => o.key != b.key),
    checks := s.checks.filter (fun o => clientKey o.request != b.key),
    storage := .queued, afterStored := [.send ⟨reply, dest⟩],
    outputs := s.outputs ++ [.persist bindings s.unavailable] }

def formerReassigned : ServerState := formerCommit (serverTick expired 0)
  (request 2).message (reply 2) 0 (.seconds 3) (destination 2)

/-- The last old ACK transition, with every original eligibility,
duration, configuration consistency, routing and admission premise. -/
inductive FormerLast (entropy : Entropy) : ServerState → Received → ServerState → Prop where
  | acknowledge (s : ServerState) (r : Received) (pool : Nat)
      (advertised duration : Dhcp.Duration) (word : UInt32) (reply : Message) (dest : Dest) :
      s.storage = .ready → ServerRoom config s → word = entropy s.entropyIndex →
      r.message.msgType = .request → registered config r.message = true →
      receivePool config r = some pool →
      mayAcknowledge config (serverTick s 0) r.message pool = true →
      AckDuration config (serverTick s 0) r.message pool advertised duration →
      LeaseReply config (serverTick s 0) r pool (requestAddress r.message) .ack advertised word reply →
      ConsistentOffer (serverTick s 0) r.message reply →
      ReplyRoute r.message reply r.directUnicastPossible dest →
      FormerLast entropy s r (formerCommit (serverTick s 0) r.message reply pool duration dest)

def actions : List ServerAction := [
  .receive (request 1), .drain, .stored, .drain, .tick 3000, .receive (request 2)]

def observations : List ServerObservation := [
  .consumed, .output (some (.persist committed.bindings [])), .consumed,
  .output (some (.send ⟨reply 1, destination 1⟩)), .consumed, .consumed]

/-- The common prefix is a real run from the empty database. The first
commit agrees with the former operation; no record is retired yet. -/
theorem prefix_run (entropy : Entropy) :
    ServerRun config entropy 0 [] [] (actions.take 5) (observations.take 5) expired := by
  have initial : ServerRun config entropy 0 [] [] [] [] {} :=
    .nil config_sound (by simp [DatabaseSound])
  have first : ServerTransition config entropy {} (.receive (request 1)) .consumed committed :=
    .receive (.acknowledge _ _ 0 (.seconds 3) (.seconds 3) _ _ _ rfl rfl rfl rfl
      (by decide) (duration_allowed _ _) (reply_allowed _ _ _ rfl)
      (by simp [ConsistentOffer, serverTick])
      (Or.inl ⟨rfl, by simp [request, OfferCapacity.packet]⟩)) rfl (by decide)
  have persist : ServerTransition config entropy committed .drain
      (.output (some (.persist committed.bindings []))) waiting :=
    .drainStore _ _ _ [] rfl rfl
  have stored : ServerTransition config entropy waiting .stored .consumed completed :=
    .stored _ rfl
  have sent : ServerTransition config entropy completed .drain
      (.output (some (.send ⟨reply 1, destination 1⟩))) idle :=
    .drain _ _ [] rfl (by intro bs unavailable h; cases h)
  have tick : ServerTransition config entropy idle (.tick 3000) .consumed expired := .tick _ _
  exact .append (.append (.append (.append (.append initial first) persist) stored) sent) tick

theorem first_commit_unchanged :
    formerCommit {} (request 1).message (reply 1) 0 (.seconds 3) (destination 1) = committed := rfl

/-- The old finite schedule ends by retaining an expired record of the
first key alongside a new allocation of the same address to another key. -/
theorem former_reassign_run (entropy : Entropy) :
    ServerRun config entropy 0 [] [] (actions.take 5) (observations.take 5) expired ∧
      FormerLast entropy expired (request 2) formerReassigned := by
  refine ⟨prefix_run entropy, ?_⟩
  exact .acknowledge _ _ 0 (.seconds 3) (.seconds 3) _ _ _ rfl (by decide)
    rfl rfl rfl rfl (by decide) (duration_allowed _ _) (reply_allowed _ _ _ rfl)
    (by simp [ConsistentOffer, expired, idle, completed, waiting, committed,
      commitBinding, serverTick])
    (Or.inl ⟨rfl, by simp [request, OfferCapacity.packet]⟩)

/-- The same complete schedule still allocates and persists the second
lease. Only the retired cache record disappears at reassignment. -/
theorem reassign_run (entropy : Entropy) :
    ServerRun config entropy 0 [] [] actions observations reassigned := by
  have second : ServerTransition config entropy expired (.receive (request 2)) .consumed reassigned :=
    .receive (.acknowledge _ _ 0 (.seconds 3) (.seconds 3) _ _ _ rfl rfl rfl rfl
      (by decide) (duration_allowed _ _) (reply_allowed _ _ _ rfl)
      (by simp [ConsistentOffer, expired, idle, completed, waiting, committed,
        commitBinding, serverTick])
      (Or.inl ⟨rfl, by simp [request, OfferCapacity.packet]⟩)) rfl (by decide)
  exact .append (prefix_run entropy) second

theorem retained_after_reassignment :
    formerReassigned.bindings.length = 2 ∧ config.pools.length = 1 ∧
    (config.pools.flatMap (·.addresses)).length = 1 ∧
    (formerReassigned.bindings.filter (·.active)).length = 1 ∧
    (formerReassigned.bindings.filter (fun b => !b.active)).length = 1 := by
  decide +kernel

theorem reassignment_retires :
    reassigned.bindings.length = 1 ∧
      (reassigned.bindings.filter (·.active)).length = 1 ∧
      clientKey (request 1).message ∉ reassigned.bindings.map (·.key) := by
  decide +kernel

theorem old_outcome_rejected (entropy : Entropy) (calls : List ServerAction)
    (observed : List ServerObservation) :
    ¬ ServerRun config entropy 0 [] [] calls observed formerReassigned := by
  intro run
  have bound := BindingCapacity.bindings_bounded run
  change 2 ≤ 1 at bound
  omega

def payload (id : UInt8) : Dhcp.Bytes :=
  (OfferCapacity.payload id).take 240 ++
    [53, 1, 3, 54, 4, 192, 0, 2, 1, 50, 4, 192, 0, 2, 10, 255]

/-- Both requests decode without any deviation and project exactly to
the inputs used above, including their distinct Ethernet identifiers. -/
theorem requests_conform : ∀ id ∈ ([1, 2] : List UInt8),
    (Dhcp.decode (payload id)).map (fun rd => (rd.deviations, Interface.ofWire rd.msg)) =
      .ok ([], some (request id).message) := by
  intro id member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

#print axioms reassign_run
#print axioms first_commit_unchanged
#print axioms former_reassign_run
#print axioms retained_after_reassignment
#print axioms reassignment_retires
#print axioms old_outcome_rejected
#print axioms requests_conform

end DhcpEngineSpec.BindingHistory

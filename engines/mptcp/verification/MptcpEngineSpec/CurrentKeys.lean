import MptcpEngineSpec.Satisfiable

/-!
Current keys are trusted host context at every possible key draw. Updating
that context is an admitted engine step, preserving incarnation reachability.
The concrete run starts two listeners before either draws, delivers valid
TCP SYNs, defers the collision, and retries with distinct keys and tokens.
-/

namespace MptcpEngine.Interface.CurrentKeys

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open MptcpSpec MptcpEngine MptcpEngine.Interface

theorem finish_context (s : State) (keys : List UInt64) :
    finish { s with liveKeys := keys, liveTokens := keys.map token } =
      { finish s with liveKeys := keys, liveTokens := keys.map token } := by
  unfold finish retire closeConnection
  dsimp only
  split <;> split <;> rfl

theorem refreshed_state {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (contract : Obligations c draws impl)
    (valid : ValidConfig c) {keys : List UInt64} {random : RandomSource} {st : σ}
    (reachable : impl.Reachable c keys random st) (current : List UInt64) :
    impl.view (impl.step random st (impl.view st).now (.liveKeys current)) =
      { impl.view st with liveKeys := current, liveTokens := current.map token } := by
  rw [contract.step valid keys random st (impl.view st).now (.liveKeys current)
    reachable (Nat.le_refl _) (fun _ => rfl) True.intro]
  have same : { impl.view st with now := (impl.view st).now } = impl.view st := rfl
  rw [same]
  dsimp only [act]
  rw [finish_context, contract.reachable_finished valid reachable]

theorem refresh_current {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (contract : Obligations c draws impl)
    (valid : ValidConfig c) (h : Host σ τ Seed) (time i : Nat) (input : Input)
    (invariant : impl.HostInv c h) (entry : Seed × σ)
    (present : h.conns[i]? = some entry)
    (needed : needsKeys (impl.view entry.2) time input = true) :
    let next := impl.step (impl.entropy entry.1) entry.2 (impl.view entry.2).now
      (.liveKeys (impl.liveKeys ((h.conns.eraseIdx i).map (·.2))))
    impl.refreshKeys h time i input = { h with conns := h.conns.set i (entry.1, next) } ∧
    (impl.view next).liveKeys = liveKeysOf (((h.conns.eraseIdx i).map (·.2)).map impl.view) ∧
    (impl.view next).liveTokens =
      (liveKeysOf (((h.conns.eraseIdx i).map (·.2)).map impl.view)).map token := by
  obtain ⟨_, previous, reached⟩ := invariant entry (List.mem_of_getElem? present)
  have view := refreshed_state contract valid reached
    (impl.liveKeys ((h.conns.eraseIdx i).map (·.2)))
  refine ⟨?_, ?_, ?_⟩
  · have admitted : Admitted (impl.entropy entry.1) (impl.view entry.2)
        (impl.view entry.2).now (.liveKeys (impl.liveKeys ((h.conns.eraseIdx i).map (·.2)))) :=
      ⟨Nat.le_refl _, fun _ => rfl, True.intro⟩
    simp only [Parts.refreshKeys, present, needed, ↓reduceIte, Parts.feed, admitted,
      newOutputs, view, List.drop_length, Parts.deliver]
  · simpa only [view] using contract.liveKeys ((h.conns.eraseIdx i).map (·.2))
  · rw [view]
    exact congrArg (List.map token) (contract.liveKeys ((h.conns.eraseIdx i).map (·.2)))

#print axioms finish_context
#print axioms refreshed_state
#print axioms refresh_current

theorem reachable_refresh_current {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (contract : Obligations c draws impl)
    (valid : ValidConfig c) (h : η) (reachable : impl.HostReachable c h)
    (time i : Nat) (input : Input) (entry : Seed × σ)
    (present : (impl.hostView h).conns[i]? = some entry)
    (needed : needsKeys (impl.view entry.2) time input = true) :
    ∃ next, (impl.refreshKeys (impl.hostView h) time i input).conns[i]? = some (entry.1, next) ∧
      (impl.view next).liveKeys =
        liveKeysOf ((((impl.hostView h).conns.eraseIdx i).map (·.2)).map impl.view) ∧
      (impl.view next).liveTokens =
        (liveKeysOf ((((impl.hostView h).conns.eraseIdx i).map (·.2)).map impl.view)).map token := by
  have refreshed := refresh_current contract valid (impl.hostView h) time i input
    (contract.hostReachable reachable) entry present needed
  dsimp only at refreshed
  refine ⟨_, ?_, refreshed.2⟩
  rw [refreshed.1]
  have bound := (List.getElem?_eq_some_iff.mp present).1
  simp [bound]

#print axioms reachable_refresh_current

theorem application_cannot_supply_context {σ τ ε η Seed : Type} {c : Config} {draws : Nat}
    {impl : Impl σ τ ε η Seed} (contract : Obligations c draws impl)
    (h : η) (time i : Nat) (keys : List UInt64) :
    impl.hostView (impl.host h time (.input i (.liveKeys keys))) = impl.hostView h := by
  rw [contract.host]
  rfl

theorem backward_time_preserves_context {σ τ ε Seed : Type} (impl : Parts σ τ ε Seed)
    (h : Host σ τ Seed) (time i : Nat) (input : Input) (entry : Seed × σ)
    (present : h.conns[i]? = some entry) (earlier : time < (impl.view entry.2).now) :
    impl.refreshKeys h time i input = h := by
  have unneeded : needsKeys (impl.view entry.2) time input = false := by
    simp [needsKeys, Nat.not_le_of_lt earlier]
  simp [Parts.refreshKeys, present, unneeded]

#print axioms application_cannot_supply_context
#print axioms backward_time_preserves_context
#print axioms Impl.refreshKeys_inv
#print axioms Impl.refreshKeys_sockets

namespace Example

open Satisfiable

def config : Config := { administratorNoChecksum := true }
def seed : Seed 2 := fun i => (if i.val = 0 then 7 else 19, 13)

def tuple (port : UInt16) : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], port⟩, ⟨.v4 [192, 0, 2, 2], 1234⟩⟩

def syn : TcpSpec.Segment :=
  { header := { seq := 1000, window := 100, flags := { syn := true } },
    options := [.unknown 30 [1, 1]] }

theorem syn_not_ignored (iss : Int) : ¬ EventIgnored (.segment { segment := syn } iss) := by
  rintro ⟨p, hp, ignored⟩
  have same : p = syn := by simpa only [arrivalOf, Option.some.injEq] using hp.symm
  subst p
  rcases ignored with ⟨b, hb, e, he, _⟩
  have bytes : b = [30, 4, 1, 1] := by
    simpa [rawOptions, optionBytes, syn, mptcpKind] using hb
  subst b
  change (Except.ok (.capable (.synV1 1 ⟨false, false, 1⟩)) :
    Except DecodeError MptcpSpec.MptcpOption) = .error e at he
  cases he

theorem syn_ordinary (t : TcpSpec.Tcb) (iss : Int) :
    signalingStep? t {} 0 (.segment { segment := syn } iss) = none := by
  simp [signalingStep?, syn, TcpSpec.Segment.ack]

theorem tcp_syn (t : TcpSpec.Tcb) (iss : Int) :
    tcpStepWith t {} 0 (.segment { segment := syn } iss) =
      TcpSpec.step t {} 0 (.segment { segment := syn } iss) :=
  tcpStepWith_ordinary t {} 0 _ (syn_not_ignored iss) (syn_ordinary t iss)

def listenerTcp : TcpSpec.Tcb := socketTcb {} true 0

theorem accepts_syn (iss : Int) :
    TcpAccepts listenerTcp {} 0 (.segment { segment := syn } iss) := by
  refine ⟨by rfl, by decide +kernel, ?_⟩
  unfold SegmentAccepts
  rw [ite_eq_right (by rintro ⟨_, _, reopen⟩; cases reopen)]
  change syn.rst = false ∧ syn.ack = none ∧ syn.syn = true
  exact ⟨rfl, rfl, rfl⟩

theorem accepted_syn (iss : Int) :
    acceptedArrival listenerTcp {} 0 (.segment { segment := syn } iss) = some syn := by
  unfold acceptedArrival
  rw [ite_eq_left (accepts_syn iss)]
  rfl

noncomputable def started : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host ((impl 2).host (impl 2).empty 0 (.start config seed))
    0 (.start config seed)

noncomputable def listeners : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host ((impl 2).host started 0 (.input 0 .listen)) 0 (.input 1 .listen)

noncomputable def sockets : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host ((impl 2).host listeners 0 (.socket (tuple 443) {} true))
    0 (.socket (tuple 8443) {} true)

noncomputable def first : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host sockets 0 (.tcp 0 {} (.segment { segment := syn } 100) true)

noncomputable def collided : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host first 0 (.tcp 1 {} (.segment { segment := syn } 200) true)

noncomputable def retried : Host State TcpSpec.Tcb (Seed 2) :=
  (impl 2).host collided 0 (.input 1 .tick)

theorem seed_valid : seed ∈ (impl 2).seeds := by
  simp [impl, specImpl, specParts, seeds]

theorem listeners_reached : (impl 2).HostReachable config listeners := by
  apply Impl.HostReachable.step
  · apply Impl.HostReachable.step
    · exact .start (.start .empty seed_valid) seed_valid
    · intro c s impossible
      cases impossible
  · intro c s impossible
    cases impossible

theorem sockets_reached : (impl 2).HostReachable config sockets := by
  apply Impl.HostReachable.step
  · apply Impl.HostReachable.step
    · exact listeners_reached
    · intro c s impossible
      cases impossible
  · intro c s impossible
    cases impossible

theorem first_reached : (impl 2).HostReachable config first :=
  .step sockets_reached (by intro c s impossible; cases impossible)

theorem collided_reached : (impl 2).HostReachable config collided :=
  .step first_reached (by intro c s impossible; cases impossible)

theorem retried_reached : (impl 2).HostReachable config retried :=
  .step collided_reached (by intro c s impossible; cases impossible)

theorem listeners_exact : listeners =
    { conns := [(seed, { Initial config [] with phase := .listen }),
     (seed, { Initial config [] with phase := .listen })] } := by
  simp [listeners, started, impl, specImpl, specParts, Parts.hostOf, Parts.give, Parts.giveOne,
    Parts.refreshKeys, needsKeys, drawsKey, Parts.feed, Admitted, Allowed, act, Initial,
    finish, closeConnection, retire, Parts.deliver, newOutputs,
    fromApplication, Parts.tupleInUse, openingTuple, liveKeysOf, keyed, isKeyed]

theorem listeners_conns : listeners.conns =
    [(seed, { Initial config [] with phase := .listen }),
     (seed, { Initial config [] with phase := .listen })] := by
  rw [listeners_exact]

theorem sockets_exact : sockets =
    { conns := listeners.conns, sockets :=
      [⟨tuple 443, listenerTcp, none⟩, ⟨tuple 8443, listenerTcp, none⟩] } := by
  unfold sockets
  rw [listeners_exact]
  rfl

def readPacket (port : UInt16) : Segment :=
  { path := 0, tuple := tuple port, syn := true, ack := false, seq := 0,
    subAck := 0, window := 100, options := [.capable (.synV1 1 ⟨false, false, 1⟩)] }

def packet (port : UInt16) : Segment := { readPacket port with path := 1 }

def listening : State := { Initial config [] with phase := .listen }

noncomputable def acceptedState : State :=
  finish (receiveSyn (source 2 seed) listening (packet 443))

theorem opening_route (port : UInt16) :
    routeBy id [listening, listening] (readPacket port) = some 0 := rfl

theorem opening_path (port : UInt16) : pathFor listening (tuple port) = 1 := rfl

theorem empty_context_feed (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, listening), (seed, listening)]) :
    (impl 2).feed h 0 0 (.liveKeys []) = h := by
  have admitted : Admitted (source 2 seed) listening 0 (.liveKeys []) :=
    ⟨Nat.le_refl 0, fun _ => rfl, True.intro⟩
  unfold Parts.feed
  rw [stored]
  simp only [List.getElem?_cons_zero]
  simp only [show (impl 2).entropy = source 2 from rfl,
    show (impl 2).view = id from rfl, id_eq, admitted, ↓reduceIte]
  change { h with conns := [(seed, listening), (seed, listening)] } = h
  rw [← stored]

theorem first_give (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, listening), (seed, listening)]) :
    (impl 2).give h 0 0 (.packet (packet 443) true) =
      (impl 2).feed h 0 0 (.packet (packet 443) true) := by
  have refreshed : (impl 2).refreshKeys h 0 0 (.packet (packet 443) true) = h := by
    unfold Parts.refreshKeys
    rw [stored]
    simp only [List.getElem?_cons_zero]
    change (impl 2).feed h 0 0 (.liveKeys []) = h
    exact empty_context_feed h stored
  unfold Parts.give
  simp only [stored, List.getElem?_cons_zero]
  rw [ite_eq_right (by intro later; have impossible : (0 : Nat) < 0 := later.1; omega)]
  rw [Parts.giveOne, refreshed]

theorem first_feed_conns (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, listening), (seed, listening)]) :
    ((impl 2).feed h 0 0 (.packet (packet 443) true)).conns =
      [(seed, acceptedState), (seed, listening)] := by
  have admitted : Admitted (source 2 seed) listening 0 (.packet (packet 443) true) :=
    ⟨Nat.le_refl 0, fun _ => rfl, by change Phase.listen ≠ .closed; decide +kernel⟩
  unfold Parts.feed
  rw [stored]
  simp only [List.getElem?_cons_zero]
  simp only [show (impl 2).entropy = source 2 from rfl,
    show (impl 2).view = id from rfl, id_eq, admitted, ↓reduceIte]
  rw [((impl 2).deliver_conns 0 _ _).1]
  change ([(seed, listening), (seed, listening)] : List (Seed 2 × State)).set 0
    (seed, acceptedState) = _
  rfl

theorem syn_read (port : UInt16) :
    receiveWith decode ⟨0, tuple port, listenerTcp, 1000⟩ syn = some (readPacket port) := by
  have keep : ¬ SegmentIgnored (tcpFlags syn) (rawOptions syn) := by
    intro ignored
    exact syn_not_ignored 100 ⟨syn, rfl, ignored⟩
  unfold receiveWith
  unfold SegmentIgnored at keep
  rw [ite_eq_right_of_eq_false _ _ (eq_false keep)]
  rfl

theorem syn_joinRefused (h : Host State TcpSpec.Tcb (Seed 2)) (port : UInt16) :
    (impl 2).joinRefused h
      (Socket.subflow id ⟨tuple port, listenerTcp, none⟩ (some 1000)) (some syn) = none := by
  simp only [Parts.joinRefused, Parts.unknownJoin,
    show (impl 2).receive = receiveWith decode from rfl,
    Socket.subflow, frameBase, Option.getD_some]
  rw [syn_read]
  rfl

theorem tcpResult_syn (iss : Int) :
    (impl 2).tcpResult listenerTcp {} 0 (.segment { segment := syn } iss) =
      TcpSpec.step listenerTcp {} 0 (.segment { segment := syn } iss) := by
  change (let r := tcpStepWith listenerTcp {} 0 (.segment { segment := syn } iss)
    (r.1, r.2.map id)) = _
  rw [tcp_syn]
  simp only [List.map_id]

theorem first_tcp_fields :
    let result := TcpSpec.step listenerTcp {} 0 (.segment { segment := syn } 100)
    result.1.state = .synReceived ∧ rtoMs result.1 = 1000 ∧
    progressOf ⟨1, tuple 443, result.1, 1000⟩ result.1 =
      ⟨0, 1, 100⟩ := by
  decide +kernel

def initialPath : Path := { id := 1, tuple := tuple 443, window := 100 }

theorem accepted_path : getPath acceptedState 1 = some initialPath := rfl

theorem accepted_now : acceptedState.now = 0 := rfl

theorem accepted_owner : ownerOf [acceptedState, listening] (tuple 443) = some (0, 1) := by
  decide +kernel

theorem progress_not_admitted :
    ¬ Admitted (source 2 seed) acceptedState 0 (.tcpProgress 1 ⟨0, 1, 100⟩) := by
  rintro ⟨_, _, p, hp, acknowledged, _⟩
  rw [accepted_path] at hp
  cases hp
  change (1 : Nat) ≤ 0 at acknowledged
  omega

theorem progress_ignored (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, listening)]) :
    (impl 2).give h 0 0 (.tcpProgress 1 ⟨0, 1, 100⟩) = h := by
  simp [Parts.give, Parts.giveOne, Parts.refreshKeys, needsKeys, drawsKey, Parts.feed, stored,
    show (impl 2).view = id from rfl, show (impl 2).entropy = source 2 from rfl,
    accepted_now, progress_not_admitted, fromApplication]

theorem after_first_conns (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, listening)]) :
    ((impl 2).afterArrival h 0 ⟨tuple 443, listenerTcp, none⟩
      (TcpSpec.step listenerTcp {} 0 (.segment { segment := syn } 100))
      (some 1000) true).conns = h.conns := by
  unfold Parts.afterArrival
  simp only [Parts.report, stored, List.map_cons, List.map_nil,
    show (impl 2).view = id from rfl, id_eq, accepted_owner]
  simp only [show (impl 2).progress = progressOf from rfl, first_tcp_fields.2.2]
  rw [progress_ignored h stored]
  simp only [Parts.tell, stored, List.map_cons, List.map_nil,
    show (impl 2).view = id from rfl, show (impl 2).tcpView = id from rfl,
    id_eq, accepted_owner,
    List.getElem?_cons_zero, Option.bind_some, accepted_path, rtoInput,
    first_tcp_fields.2.1, show initialPath.rto = 1000 from rfl, ↓reduceIte]

theorem syn_handshake (t : TcpSpec.Tcb) (iss : Int) :
    handshakeAckOf t 0 (.segment { segment := syn } iss) = none := by
  unfold handshakeAckOf
  dsimp only
  split <;> rfl

theorem first_conns : first.conns = [(seed, acceptedState), (seed, listening)] := by
  unfold first
  rw [sockets_exact]
  change ((impl 2).tcpEvent
    { conns := listeners.conns, sockets :=
      [⟨tuple 443, listenerTcp, none⟩, ⟨tuple 8443, listenerTcp, none⟩] }
    0 0 {} (.segment { segment := syn } 100) true).conns = _
  unfold Parts.tcpEvent
  rw [ite_eq_right (syn_not_ignored 100)]
  simp only [List.getElem?_cons_zero]
  simp only [Nat.cast_zero, zero_div]
  simp only [show (impl 2).tcpView = id from rfl, id_eq, accepted_syn,
    show irsAfter listenerTcp none (some syn) = some 1000 from rfl,
    Option.any_some, show opensReceive listenerTcp syn = true from rfl, syn_handshake]
  simp only [syn_joinRefused, tcpResult_syn]
  simp only [Parts.beforeArrival, show (impl 2).tcpView = id from rfl, id_eq,
    pathEndOf_notConnected listenerTcp _ _ (by rfl), Parts.endPath, ↓reduceIte]
  simp only [Parts.arrive, Parts.dispatch,
    show (impl 2).receive = receiveWith decode from rfl,
    Socket.subflow, frameBase, Option.getD_some, syn_read,
    Option.bind_some, Host.afterTcp]
  rw [listeners_conns]
  simp only [List.map_cons, List.map_nil, show (impl 2).route = routeBy id from rfl,
    show { Initial config [] with phase := Phase.listen } = listening from rfl,
    show (impl 2).view = id from rfl, id_eq,
    opening_route, Option.bind_some, List.getElem?_cons_zero,
    Option.map_some, opening_path]
  have packetEq : { readPacket 443 with path := 1 } = packet 443 := rfl
  rw [packetEq]
  rw [first_give _ rfl]
  rw [after_first_conns _ (first_feed_conns _ rfl)]
  exact first_feed_conns _ rfl

theorem first_other_socket : first.sockets[1]? = some ⟨tuple 8443, listenerTcp, none⟩ := by
  unfold first
  rw [sockets_exact]
  change (((impl 2).tcpEvent
    { conns := listeners.conns, sockets :=
      [⟨tuple 443, listenerTcp, none⟩, ⟨tuple 8443, listenerTcp, none⟩] }
    0 0 {} (.segment { segment := syn } 100) true).sockets)[1]? = _
  unfold Parts.tcpEvent
  rw [ite_eq_right (syn_not_ignored 100)]
  simp only [List.getElem?_cons_zero, Nat.cast_zero, zero_div,
    show (impl 2).tcpView = id from rfl, id_eq, accepted_syn,
    show irsAfter listenerTcp none (some syn) = some 1000 from rfl,
    Option.any_some, show opensReceive listenerTcp syn = true from rfl,
    syn_handshake, syn_joinRefused]
  rw [Impl.afterArrival_sockets, Impl.arrive_sockets, Impl.beforeArrival_sockets]
  rfl

theorem valid_config : ValidConfig config := by unfold ValidConfig; decide +kernel

def refreshedListener : State := { listening with liveKeys := [7], liveTokens := [token 7] }

noncomputable def collisionState : State :=
  finish (receiveSyn (source 2 seed) refreshedListener (packet 8443))

theorem first_invariant (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, listening)]) :
    (impl 2).HostInv config h := by
  have invariant := (satisfiable config 2).hostReachable first_reached
  intro entry member
  apply invariant entry
  change entry ∈ first.conns
  rw [first_conns, ← stored]
  exact member

theorem refresh_second (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, listening)]) :
    (impl 2).refreshKeys h 0 1 (.packet (packet 8443) true) =
      { h with conns := [(seed, acceptedState), (seed, refreshedListener)] } := by
  have present : h.conns[1]? = some (seed, listening) := by rw [stored]; rfl
  have current : (impl 2).liveKeys ((h.conns.eraseIdx 1).map (·.2)) = [7] := by
    rw [stored]
    rfl
  have next : (impl 2).step ((impl 2).entropy seed) listening 0 (.liveKeys [7]) =
      refreshedListener := rfl
  have refreshed := refresh_current (satisfiable config 2) valid_config h 0 1
    (.packet (packet 8443) true) (first_invariant h stored) (seed, listening) present (by rfl)
  dsimp only at refreshed
  simp only [show (impl 2).view = id from rfl, id_eq,
    show listening.now = 0 from rfl, current, next] at refreshed
  rw [refreshed.1, stored]
  rfl

theorem second_give (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, listening)]) :
    (impl 2).give h 0 1 (.packet (packet 8443) true) =
      (impl 2).feed { h with conns := [(seed, acceptedState), (seed, refreshedListener)] }
        0 1 (.packet (packet 8443) true) := by
  unfold Parts.give
  simp only [stored, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [ite_eq_right (by intro later; have impossible : (0 : Nat) < 0 := later.1; omega)]
  rw [Parts.giveOne, refresh_second h stored]

theorem second_feed_conns (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, refreshedListener)]) :
    ((impl 2).feed h 0 1 (.packet (packet 8443) true)).conns =
      [(seed, acceptedState), (seed, collisionState)] := by
  have admitted : Admitted (source 2 seed) refreshedListener 0 (.packet (packet 8443) true) :=
    ⟨Nat.le_refl 0, fun _ => rfl, by change Phase.listen ≠ .closed; decide +kernel⟩
  unfold Parts.feed
  rw [stored]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
    show (impl 2).entropy = source 2 from rfl,
    show (impl 2).view = id from rfl, id_eq, admitted, ↓reduceIte]
  rw [((impl 2).deliver_conns 1 _ _).1]
  change ([(seed, acceptedState), (seed, refreshedListener)] : List (Seed 2 × State)).set 1
    (seed, collisionState) = _
  rfl

theorem second_tcp_fields :
    let result := TcpSpec.step listenerTcp {} 0 (.segment { segment := syn } 200)
    result.1.state = .synReceived ∧ rtoMs result.1 = 1000 ∧
    progressOf ⟨1, tuple 8443, result.1, 1000⟩ result.1 = ⟨0, 1, 100⟩ := by
  decide +kernel

def secondPath : Path := { id := 1, tuple := tuple 8443, window := 100 }

theorem collision_path : getPath collisionState 1 = some secondPath := rfl
theorem collision_now : collisionState.now = 0 := rfl

theorem collision_owner : ownerOf [acceptedState, collisionState] (tuple 8443) = some (1, 1) := by
  decide +kernel

theorem second_progress_not_admitted :
    ¬ Admitted (source 2 seed) collisionState 0 (.tcpProgress 1 ⟨0, 1, 100⟩) := by
  rintro ⟨_, _, p, hp, acknowledged, _⟩
  rw [collision_path] at hp
  cases hp
  change (1 : Nat) ≤ 0 at acknowledged
  omega

theorem second_progress_ignored (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, collisionState)]) :
    (impl 2).give h 0 1 (.tcpProgress 1 ⟨0, 1, 100⟩) = h := by
  simp [Parts.give, Parts.giveOne, Parts.refreshKeys, needsKeys, drawsKey, Parts.feed, stored,
    show (impl 2).view = id from rfl, show (impl 2).entropy = source 2 from rfl,
    collision_now, second_progress_not_admitted, fromApplication]

theorem after_second_conns (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, collisionState)]) :
    ((impl 2).afterArrival h 0 ⟨tuple 8443, listenerTcp, none⟩
      (TcpSpec.step listenerTcp {} 0 (.segment { segment := syn } 200))
      (some 1000) true).conns = h.conns := by
  unfold Parts.afterArrival
  simp only [Parts.report, stored, List.map_cons, List.map_nil,
    show (impl 2).view = id from rfl, id_eq, collision_owner]
  simp only [show (impl 2).progress = progressOf from rfl, second_tcp_fields.2.2]
  rw [second_progress_ignored h stored]
  simp only [Parts.tell, stored, List.map_cons, List.map_nil,
    show (impl 2).view = id from rfl, show (impl 2).tcpView = id from rfl,
    id_eq, collision_owner, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.bind_some, collision_path, rtoInput,
    second_tcp_fields.2.1, show secondPath.rto = 1000 from rfl, ↓reduceIte]

theorem second_route : routeBy id [acceptedState, listening] (readPacket 8443) = some 1 := by
  decide +kernel

theorem collided_conns : collided.conns = [(seed, acceptedState), (seed, collisionState)] := by
  unfold collided
  change ((impl 2).tcpEvent first 0 1 {} (.segment { segment := syn } 200) true).conns = _
  unfold Parts.tcpEvent
  rw [ite_eq_right (syn_not_ignored 200), first_other_socket]
  simp only [Nat.cast_zero, zero_div, show (impl 2).tcpView = id from rfl,
    id_eq, accepted_syn, show irsAfter listenerTcp none (some syn) = some 1000 from rfl,
    Option.any_some, show opensReceive listenerTcp syn = true from rfl,
    syn_handshake, syn_joinRefused, tcpResult_syn]
  simp only [Parts.beforeArrival, show (impl 2).tcpView = id from rfl, id_eq,
    pathEndOf_notConnected listenerTcp _ _ (by rfl), Parts.endPath, ↓reduceIte]
  simp only [Parts.arrive, Parts.dispatch, show (impl 2).receive = receiveWith decode from rfl,
    Socket.subflow, frameBase, Option.getD_some, syn_read, Option.bind_some, Host.afterTcp]
  rw [first_conns]
  simp only [List.map_cons, List.map_nil, show (impl 2).route = routeBy id from rfl,
    show (impl 2).view = id from rfl, id_eq, second_route,
    Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, opening_path]
  have packetEq : { readPacket 8443 with path := 1 } = packet 8443 := rfl
  rw [packetEq, second_give _ rfl]
  rw [after_second_conns _ (second_feed_conns _ rfl)]
  exact second_feed_conns _ rfl

noncomputable def retryState : State := finish (tick (source 2 seed) collisionState)

theorem refresh_retry (h : Host State TcpSpec.Tcb (Seed 2))
    (stored : h.conns = [(seed, acceptedState), (seed, collisionState)]) :
    (impl 2).refreshKeys h 0 1 .tick = h := by
  have invariant := (satisfiable config 2).hostReachable collided_reached
  have localInvariant : (impl 2).HostInv config h := by
    intro entry member
    apply invariant entry
    change entry ∈ collided.conns
    rw [collided_conns, ← stored]
    exact member
  have present : h.conns[1]? = some (seed, collisionState) := by rw [stored]; rfl
  have current : (impl 2).liveKeys ((h.conns.eraseIdx 1).map (·.2)) = [7] := by
    rw [stored]
    rfl
  have next : (impl 2).step ((impl 2).entropy seed) collisionState 0 (.liveKeys [7]) =
      collisionState := rfl
  have refreshed := refresh_current (satisfiable config 2) valid_config h 0 1 .tick
    localInvariant (seed, collisionState) present (by rfl)
  dsimp only at refreshed
  simp only [show (impl 2).view = id from rfl, id_eq, collision_now, current, next] at refreshed
  rw [refreshed.1, stored]
  change { h with conns := [(seed, acceptedState), (seed, collisionState)] } = h
  rw [← stored]

theorem retried_conns : retried.conns = [(seed, acceptedState), (seed, retryState)] := by
  unfold retried
  change ((impl 2).hostOf collided 0 (.input 1 .tick)).conns = _
  simp only [Parts.hostOf, fromApplication, Parts.tupleInUse, openingTuple,
    Option.any_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold Parts.give
  simp only [collided_conns, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [ite_eq_right (by rintro ⟨_, impossible⟩; exact impossible rfl)]
  rw [Parts.giveOne, refresh_retry collided collided_conns]
  have admitted : Admitted (source 2 seed) collisionState 0 .tick :=
    ⟨Nat.le_refl 0, fun impossible => False.elim (impossible rfl), True.intro⟩
  simp only [Parts.feed, collided_conns, List.getElem?_cons_succ, List.getElem?_cons_zero,
    show (impl 2).entropy = source 2 from rfl,
    show (impl 2).view = id from rfl, id_eq, admitted, ↓reduceIte]
  rw [((impl 2).deliver_conns 1 _ _).1]
  change ([(seed, acceptedState), (seed, collisionState)] : List (Seed 2 × State)).set 1
    (seed, retryState) = _
  rfl

theorem listeners_stale :
    (listeners.conns.map (fun e => e.2.liveKeys)) = [[], []] := by
  rw [listeners_conns]
  rfl

theorem collision_waits :
    (first.conns.map (fun e => e.2.localKey)) = [7, 0] ∧
    (collided.conns.map (fun e => e.2.phase)) = [.synReceived, .listen] ∧
    (collided.conns.map (fun e => e.2.keyDraw)) = [1, 1] ∧
    (collided.conns.map (fun e => e.2.liveKeys)) = [[], [7]] ∧
    (collided.conns[1]?.map (fun e => e.2.pendingSyn.isSome)) = some true := by
  rw [first_conns, collided_conns]
  decide +kernel

theorem retry_uses_current_keys :
    (retried.conns.map (fun e => e.2.phase)) = [.synReceived, .synReceived] ∧
    liveKeysOf (retried.conns.map (·.2)) = [7, 19] ∧
    (liveKeysOf (retried.conns.map (·.2))).Nodup ∧
    ((liveKeysOf (retried.conns.map (·.2))).map token).Nodup := by
  rw [retried_conns]
  decide +kernel

theorem stale_acceptance_rejected :
    ¬ (collided.conns[1]?.map (fun e => e.2.localKey)) = some 7 := by
  rw [collided_conns]
  decide +kernel

theorem local_interfaces_and_host_run :
    MptcpSpec.Interface.Obligations decode encChoice crypto ∧
    Obligations config 2 (impl 2) ∧ ValidConfig config ∧
    (impl 2).HostReachable config retried :=
  ⟨protocol_satisfiable, satisfiable config 2,
    by unfold ValidConfig; decide +kernel, retried_reached⟩

#print axioms seed_valid
#print axioms listeners_reached
#print axioms sockets_reached
#print axioms first_reached
#print axioms collided_reached
#print axioms retried_reached
#print axioms listeners_stale
#print axioms listeners_conns
#print axioms collision_waits
#print axioms retry_uses_current_keys
#print axioms refresh_retry
#print axioms retried_conns
#print axioms stale_acceptance_rejected
#print axioms local_interfaces_and_host_run
#print axioms first_conns
#print axioms collided_conns
#print axioms syn_read
#print axioms tcp_syn
#print axioms accepted_syn
#print axioms first_other_socket
#print axioms refresh_second

end Example

end MptcpEngine.Interface.CurrentKeys

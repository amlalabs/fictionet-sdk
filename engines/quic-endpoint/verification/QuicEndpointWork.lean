import QuicEndpointMemory

/-!
# QUIC endpoint: work bound (spec done check 5)

The endpoint's outputs to its neighbors wait in queues: notices for the
application and the connections, `network` and `resetOutput` for UDP. Each
step hands back one `Output`. What a step can add is therefore the measure of
its work: `network` and `resetOutput` hold at most one entry
(`StateBounded`), and a step adds at most `capacity + 3` notices
(`step_notices`): one per connection for a datagram that is a stateless reset
for several of them (RFC 9000 10.3.1, `resetAll`), at most three
RETIRE_CONNECTION_ID notices for one NEW_CONNECTION_ID or retirement (RFC 9000
5.1.2: the endpoint keeps two peer IDs), and one notice otherwise. A datagram
is credited to at most one connection (`account`, `matched`), and every
per-datagram walk is over the connection table, at most `capacity` entries.
-/

open Classical

namespace QuicEndpointSpec

theorem resetAll_notices (crypto : Crypto) (port : ConnectionPort) (s : State) (d : Datagram) :
    (resetAll crypto port s d).notices.length ≤ s.notices.length + s.connections.length := by
  simp only [resetAll, List.length_append]
  have := List.length_filterMap_le (fun b => if resetHit crypto b d then
    some (Notice.peerReset b.conn) else none) s.connections
  omega

theorem PeerUpdate_length (b : Binding) (seq rpt : Nat) (id token : Bytes) :
    (PeerUpdate b seq rpt id token).length ≤ b.peerIds.length + 1 := by
  simp only [PeerUpdate, List.length_append, List.length_map, List.length_cons, List.length_nil]
  have := List.length_filter_le (fun i : PeerId => i.sequence != seq) b.peerIds
  omega

theorem Retirements_length (b : Binding) (ids : List PeerId) :
    (Retirements b ids).length ≤ ids.length := by
  simp only [Retirements, List.length_map]
  exact List.length_filter_le _ _

theorem PeerRetired_length (b : Binding) (seq : Nat) :
    (PeerRetired b seq).length ≤ b.peerIds.length := by
  simp only [PeerRetired, List.length_map]
  exact List.length_filter_le _ _

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- Spec done check 5 for one transition: at most one notice per connection
plus three. -/
theorem operation_notices {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (op : Operation crypto port s action output after)
    (h : StateBounded s) :
    after.notices.length ≤ s.notices.length + s.connections.length + 3 := by
  cases op with
  | reset d hit =>
    have := resetAll_notices crypto port s d
    omega
  | failedReset b receipt present outstanding hit =>
    have := resetAll_notices crypto port s receipt.datagram
    omega
  | peerId b seq rpt id token =>
    have bound := (h.bindings b ‹b ∈ s.connections›).peerIds
    have := Retirements_length b (PeerUpdate b seq rpt id token)
    have := PeerUpdate_length b seq rpt id token
    simp only [replace, List.length_append, List.length_map]
    omega
  | retirePeerId b seq =>
    have bound := (h.bindings b ‹b ∈ s.connections›).peerIds
    have := PeerRetired_length b seq
    simp only [replace, List.length_append, List.length_map]
    omega
  | retainInconsistentPeerId b seq rpt id token old present =>
    have bound := (h.bindings b present).peerIds
    have := Retirements_length b (PeerUpdate b seq rpt old.id (old.token.getD token))
    have := PeerUpdate_length b seq rpt old.id (old.token.getD token)
    simp only [replace, List.length_append, List.length_map]
    omega
  | notice notice rest held =>
    simp only [held, List.length_cons]
    omega
  | cancelNotice notice rest held =>
    simp only [held, List.length_cons]
    omega
  | accept b present pending =>
    simp only [replace, List.length_append, List.length_map]
    cases b.inflight <;> simp <;> omega
  | _ =>
    (try subst_vars)
    (try simp only [closing, closingWith, replace, queue, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_singleton])
    (try split) <;> (try simp) <;> omega

/-- Spec done check 5 for every step from every reachable state: at most
`capacity + 3` new notices, whatever the input. -/
theorem step_notices {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (reachable : Reachable crypto port s)
    (step : Step crypto port s action output after) :
    after.notices.length ≤ s.notices.length + s.config.capacity + 3 := by
  have h := reachable_bounded reachable
  have before := beforeInput_bounded (port := port) (action := action) h
  have same : (beforeInput port s action).notices = s.notices ∧
      (beforeInput port s action).config = s.config := by
    cases action with
    | datagram d => simp only [beforeInput]; split <;> simp [account]
    | _ => simp [beforeInput]
  have rooms := before.admission
  rw [same.2] at rooms
  cases step with
  | perform _ _ op =>
    have := operation_notices op before
    rw [same.1] at this
    omega
  | ignore _ => rw [same.1]; omega

/-! ## The hypotheses are met -/

/-- RFC 9368 2.1: keep the original version when offered, else the first
supported one. -/
def exampleSelection : Selection where
  select original versions :=
    if original.wire ∈ versions then some original
    else if Version.v1.wire ∈ versions then some .v1
    else if Version.v2.wire ∈ versions then some .v2 else none
  listed := by
    intro original versions v h
    split at h
    · cases h; assumption
    · split at h
      · cases h; assumption
      · split at h
        · cases h; assumption
        · cases h
  complete := by
    intro original versions h v
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases v <;> assumption
  originalPreferred := by
    intro original versions h
    simp [h]
  sameSupported := by
    intro original left right same
    simp only [same]

/-- A valid configuration. -/
def exampleConfig : Config :=
  { capacity := 1, listening := true, localIdLength := 8, zeroIds := false, multiplexed := false,
    admissionLifetime := 1, retryLifetime := 1, tokenLifetime := 1, resetBudget := 0,
    canSetFlowLabel := false, tokenCapacity := 0, replayCapacity := 0, localIdLimit := 2,
    pathMemory := 2 }

theorem exampleConfig_valid : ConfigValid exampleConfig := by
  simp [ConfigValid, exampleConfig]

/-- `step_notices` applies to an actual reachable state. -/
theorem example_reachable :
    Reachable (port := port) crypto
      (initialState 0 exampleConfig exampleSelection [] [] [] false 0 0 0) :=
  .start 0 exampleConfig exampleSelection [] [] [] false 0 0 0 exampleConfig_valid (by simp)

#print axioms operation_notices
#print axioms step_notices

end QuicEndpointSpec

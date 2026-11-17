import Http3EngineSpec.BoundaryInvariant

/-!
Published receive credit is backed by the actual retained stream and
connection accounts. RFC 9000 sections 4.1 and 4.6 permit increasing credit,
never withdrawing a previously advertised allowance.
-/

namespace Http3Stream.Boundary

theorem receiving_close_limit (s : Receiving) : s.close.credit.limit = s.credit.limit := by
  simp only [Receiving.close, Receiving.cancelRead]
  split <;> rfl

theorem receiveOperation_limit (s : Receiving) (operation : Row.ReceiveOperation) :
    s.credit.limit ≤ (Receiving.call s operation.action).2.credit.limit := by
  cases operation <;>
    simp only [Row.ReceiveOperation.action, Receiving.call, Receiving.read, Receiving.deliver,
      Receiving.pull, Receiving.release, Receiving.cancelRead]
  all_goals repeat first
    | split
    | exact Int.le_refl _
    | exact ByteStream.Credit.le_raise _ _

theorem chargeFinal_limit {s next : Receiving} {finalSize : Nat}
    (charged : chargeFinal s finalSize = some next) : next.credit.limit = s.credit.limit := by
  unfold chargeFinal at charged
  split at charged
  · cases charged
  cases charged
  rfl

def Row.Published (s : Row) : Prop := s.publishedReceive ≤ s.receive.credit.limit.toNat

namespace Row

theorem initial_published (key : Key) (receiveWindow sendWindow sendLimit : Nat) :
    (initial key receiveWindow sendWindow sendLimit).Published := by
  simp [Published, initial, Receiving.initial]

theorem receiveCall_published {s : Row} (h : s.Published) (operation : ReceiveOperation) :
    (s.receiveCall operation).2.Published := by
  exact Nat.le_trans h (Int.toNat_le_toNat (receiveOperation_limit s.receive operation))

theorem pullEnd_published {s : Row} (h : s.Published) : s.pullEnd.2.Published := by
  unfold pullEnd Receiving.cancelRead
  repeat first | split | exact h

theorem store_published {s next : Row} (h : s.Published) {segment : ByteStream.OffsetData UInt8}
    (stored : s.store segment = some next) : next.Published := by
  unfold store Receiving.receive at stored
  repeat first | split at stored | cases stored | exact h

theorem endReceive_published {s next : Row} (h : s.Published) {ending : StreamEnd}
    (ended : s.endReceive ending = some next) : next.Published := by
  cases charged : chargeFinal s.receive ending.finalSize with
  | none =>
    cases cause : ending.cause <;> cases old : s.receiveEnd <;>
      simp only [endReceive, cause, old, charged] at ended
    all_goals repeat first | split at ended | cases ended
  | some received =>
    have limit := chargeFinal_limit charged
    cases cause : ending.cause <;> cases old : s.receiveEnd <;>
      simp only [endReceive, cause, old, charged] at ended
    all_goals repeat first
      | split at ended
      | cases ended
      | (change s.publishedReceive ≤ _; rw [limit]; exact h)
      | (change s.publishedReceive ≤ _; rw [receiving_close_limit, limit]; exact h)

end Row

theorem ReceiveAccount.charge_limit {s next : ReceiveAccount} {old stop : Nat}
    (charged : s.charge old stop = some next) : next.credit.limit = s.credit.limit := by
  unfold charge at charged
  dsimp only at charged
  split at charged
  · cases charged
  cases charged
  rfl

theorem ReceiveAccount.consume_limit {s next : ReceiveAccount} {amount : Nat}
    (consumed : s.consume amount = some next) : s.credit.limit ≤ next.credit.limit := by
  unfold consume at consumed
  split at consumed
  · cases consumed
  cases consumed
  exact ByteStream.Credit.le_raise _ _

theorem ReceiveAccount.charge_limit_mono {s next : ReceiveAccount} {old stop : Nat}
    (charged : s.charge old stop = some next) : s.credit.limit ≤ next.credit.limit := by
  rw [charge_limit charged]
  exact Int.le_refl _

def State.RowsPublished (s : State) : Prop :=
  ∀ kind row, row ∈ (s.tables.get kind).rows → row.2.Published

namespace State

theorem initial_rowsPublished (config : Configuration) : (initial config).RowsPublished := by
  intro kind row member
  cases kind <;> cases member

theorem freshRow_published (s : State) (kind : Kind) (ordinal : Nat) :
    (s.freshRow kind ordinal).Published := by
  have base := Row.initial_published
    (⟨s.epoch, 4 * ordinal + kind.tag s.config.server⟩ : Key)
    s.config.receiveWindow s.config.sendWindow (s.config.sendLimit kind)
  cases kind <;> exact base

theorem putRow_published {s : State} (h : s.RowsPublished) (kind : Kind) (index : Nat) (row : Row)
    (bounded : row.Published) : (s.putRow kind index row).RowsPublished := by
  apply Tables.put_each s.tables kind _ (fun _ table => ∀ row ∈ table.rows, row.2.Published) h
  exact Space.update_rows index row (fun _ row => row.Published) (h kind) (fun _ _ => bounded)

theorem grow_published {s : State} (h : s.RowsPublished) (kind : Kind) (ordinal : Nat)
    {table : Space Row} (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    ({ s with tables := s.tables.put kind table } : State).RowsPublished := by
  apply Tables.put_each s.tables kind _ (fun _ table => ∀ row ∈ table.rows, row.2.Published) h
  exact Space.grow_rows grown (fun _ row => row.Published) (h kind)
    (fun n _ => freshRow_published s kind n)

theorem located_published {s : State} (h : s.RowsPublished)
    {key : Key} {kind : Kind} {index : Nat} {row : Row}
    (located : s.locate key = some (kind, index, row)) : row.Published := by
  obtain ⟨ordinal, found⟩ := locate_found located
  exact h kind (ordinal, row) (List.mem_of_getElem? found)

theorem putRow_same_published {s : State} (h : s.RowsPublished)
    {key : Key} {kind : Kind} {index : Nat} {old : Row}
    (located : s.locate key = some (kind, index, old)) (row : Row)
    (same : row.publishedReceive = old.publishedReceive)
    (limit : row.receive.credit.limit = old.receive.credit.limit) :
    (s.putRow kind index row).RowsPublished := by
  apply putRow_published h
  unfold Row.Published
  rw [same, limit]
  exact located_published h located

theorem fail_published {s : State} (h : s.RowsPublished) (cause : CloseCause) :
    (s.fail cause).2.RowsPublished := by
  unfold fail
  split <;> exact h

theorem receiveCall_published {s : State} (h : s.RowsPublished) (key : Key)
    (operation : Row.ReceiveOperation) : (s.receiveCall key operation).2.RowsPublished := by
  unfold receiveCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    cases consumed : s.receiving.consume ((row.receiveCall operation).2.receive.released - row.receive.released) with
    | none => exact h
    | some receiving =>
      exact putRow_published h kind index _
        (Row.receiveCall_published (located_published h located) operation)

theorem receiveData_published {s : State} (h : s.RowsPublished) (key : Key)
    (segment : ByteStream.OffsetData UInt8) : (s.receiveData key segment).2.RowsPublished := by
  unfold receiveData
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_published h _
    split
    · exact fail_published h _
    split
    · exact fail_published h _
    cases stored : row.store segment with
    | none => exact fail_published h _
    | some next =>
      simp only
      cases charged : s.receiving.charge row.receive.credit.used segment.stop with
      | none => exact fail_published h _
      | some receiving =>
        exact putRow_published h kind index next (Row.store_published (located_published h located) stored)

theorem receiveEnd_published {s : State} (h : s.RowsPublished) (key : Key)
    (ending : StreamEnd) : (s.receiveEnd key ending).2.RowsPublished := by
  unfold receiveEnd
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_published h _
    split
    · exact fail_published h _
    split
    · exact fail_published h _
    cases ended : row.endReceive ending with
    | none => exact fail_published h _
    | some next =>
      simp only
      cases charged : s.receiving.charge row.receive.credit.used ending.finalSize with
      | none => exact fail_published h _
      | some receiving =>
        exact putRow_published h kind index next (Row.endReceive_published (located_published h located) ended)

theorem pullEnd_published {s : State} (h : s.RowsPublished) (key : Key) :
    (s.pullEnd key).2.RowsPublished := by
  unfold pullEnd
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact h
    · exact putRow_published h kind index _ (Row.pullEnd_published (located_published h located))

end State

theorem call_rowsPublished {s : State} (h : s.RowsPublished) (action : Action) :
    (call s action).2.RowsPublished := by
  cases action with
  | receiveCall key operation => exact State.receiveCall_published h key operation
  | receiveData key segment => exact State.receiveData_published h key segment
  | receiveEnd key ending => exact State.receiveEnd_published h key ending
  | pullEnd key => exact State.pullEnd_published h key
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact h
    split
    · split <;> try exact h
      split <;> try exact h
      rename_i table grown
      exact State.grow_published h _ _ grown
    · exact h
  | discover key =>
    simp only [call, State.discover]
    split <;> try exact h
    split <;> try exact h
    split
    · exact State.fail_published h _
    cases direction : (Kind.ofStream s.config.server key.stream).direction <;> simp only
    all_goals
      split
      · exact State.fail_published h _
      · cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
          (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
        | none => exact State.fail_published h _
        | some table =>
          simp only
          have next := State.grow_published h _ _ grown
          split
          · exact next
          · apply State.putRow_same_published next <;> first | assumption | rfl
  | retire key =>
    simp only [call, State.retire]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    rename_i receiving table consumed retired
    apply Tables.put_each s.tables _ _ (fun _ table => ∀ row ∈ table.rows, row.2.Published) h
    exact Space.retire_rows retired (fun _ row => row.Published) (h _)
  | publishStreamCredit key =>
    simp only [call, State.publishStreamCredit]
    repeat first | split | exact h | (apply State.putRow_published h; exact Nat.le_refl _)
  | _ =>
    simp only [call, State.requestOpen, State.openCredit, State.pullOpen, State.pullPeerOpen,
      State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.publishConnectionCredit, State.publishPeerCredit]
    all_goals repeat first
      | split
      | exact h
      | exact State.fail_published h _
      | (apply State.putRow_same_published h <;> first
          | assumption
          | rfl
          | exact receiving_close_limit _)

theorem execute_rowsPublished {s : State} (h : s.RowsPublished) (actions : List Action) :
    (execute s actions).RowsPublished := by
  induction actions generalizing s with
  | nil => exact h
  | cons action rest ih => exact ih (call_rowsPublished h action)

theorem every_schedule_rowsPublished (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).RowsPublished :=
  execute_rowsPublished (State.initial_rowsPublished config) actions

theorem call_receiving_limit (s : State) (action : Action) :
    s.receiving.credit.limit ≤ (call s action).2.receiving.credit.limit := by
  cases action <;>
    simp only [call, State.requestOpen, State.openCredit, State.completeOpen, State.pullOpen,
      State.discover, State.pullPeerOpen, State.receiveCall, State.receiveData, State.receiveEnd,
      State.pullEnd, State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend,
      State.pullSendEnd, State.stopReceive, State.pullStop, State.peerStop, State.pullStopped,
      State.close, State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail]
  all_goals repeat first
    | split
    | exact Int.le_refl _
    | (apply ReceiveAccount.consume_limit; assumption)
    | (apply ReceiveAccount.charge_limit_mono; assumption)

theorem call_publishedConnection (s : State) (action : Action) :
    (call s action).2.publishedConnection = s.publishedConnection ∨
    (call s action).2.publishedConnection = (call s action).2.receiving.credit.limit.toNat := by
  cases action <;>
    simp only [call, State.requestOpen, State.openCredit, State.completeOpen, State.pullOpen,
      State.discover, State.pullPeerOpen, State.receiveCall, State.receiveData, State.receiveEnd,
      State.pullEnd, State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend,
      State.pullSendEnd, State.stopReceive, State.pullStop, State.peerStop, State.pullStopped,
      State.close, State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail]
  all_goals repeat first | split | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr rfl

def State.ConnectionPublished (s : State) : Prop :=
  s.publishedConnection ≤ s.receiving.credit.limit.toNat

theorem call_connectionPublished {s : State} (h : s.ConnectionPublished) (action : Action) :
    (call s action).2.ConnectionPublished := by
  rcases call_publishedConnection s action with same | exactCredit
  · unfold State.ConnectionPublished
    rw [same]
    exact Nat.le_trans h (Int.toNat_le_toNat (call_receiving_limit s action))
  · unfold State.ConnectionPublished
    rw [exactCredit]
    exact Nat.le_refl _

theorem execute_connectionPublished {s : State} (h : s.ConnectionPublished) (actions : List Action) :
    (execute s actions).ConnectionPublished := by
  induction actions generalizing s with
  | nil => exact h
  | cons action rest ih => exact ih (call_connectionPublished h action)

theorem every_schedule_connectionPublished (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).ConnectionPublished := by
  apply execute_connectionPublished
  simp [State.ConnectionPublished, State.initial, ReceiveAccount.initial]

theorem Space.grow_limit {s next : Space α} {ordinal : Nat} {make : Nat → α}
    (grown : s.grow ordinal make = some next) : next.limit = s.limit := by
  unfold grow at grown
  split at grown
  · cases taken : Implicit.take ordinal s.implicit <;> simp only [taken] at grown <;> cases grown <;> rfl
  split at grown
  · cases grown
  cases grown
  rfl

theorem Space.retire_limit {s next : Space α} (bounded : s.Bounded) {index : Nat}
    (retired : s.retire index = some next) : s.limit ≤ next.limit := by
  unfold retire at retired
  split at retired
  · cases retired
  cases retired
  have maximum := bounded.2.2.2
  change s.limit ≤ min (s.limit + 1) nameBound
  omega

def State.LimitsGrow (s next : State) : Prop :=
  ∀ kind, (s.tables.get kind).limit ≤ (next.tables.get kind).limit

namespace State

theorem limitsGrow_refl (s : State) : s.LimitsGrow s := fun _ => Nat.le_refl _

theorem limitsGrow_trans {s middle next : State} (left : s.LimitsGrow middle)
    (right : middle.LimitsGrow next) : s.LimitsGrow next := fun kind => Nat.le_trans (left kind) (right kind)

theorem putRow_limitsGrow (s : State) (kind : Kind) (index : Nat) (row : Row) :
    s.LimitsGrow (s.putRow kind index row) := by
  exact Tables.put_each s.tables kind _ (fun k table => (s.tables.get k).limit ≤ table.limit)
    (limitsGrow_refl s) (Nat.le_refl _)

theorem grow_limitsGrow (s : State) (kind : Kind) (ordinal : Nat) {table : Space Row}
    (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    s.LimitsGrow { s with tables := s.tables.put kind table } := by
  apply Tables.put_each s.tables kind _ (fun k table => (s.tables.get k).limit ≤ table.limit)
    (limitsGrow_refl s)
  rw [Space.grow_limit grown]
  exact Nat.le_refl _

theorem fail_limitsGrow (s : State) (cause : CloseCause) : s.LimitsGrow (s.fail cause).2 := by
  unfold fail
  split <;> exact limitsGrow_refl s

end State

theorem call_limitsGrow {s : State} (sized : s.Sized) (action : Action) :
    s.LimitsGrow (call s action).2 := by
  cases action with
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact State.limitsGrow_refl s
    split
    · split <;> try exact State.limitsGrow_refl s
      split <;> try exact State.limitsGrow_refl s
      exact State.grow_limitsGrow s _ _ (by assumption)
    · exact State.limitsGrow_refl s
  | discover key =>
    simp only [call, State.discover]
    split <;> try exact State.limitsGrow_refl s
    split <;> try exact State.limitsGrow_refl s
    split
    · exact State.fail_limitsGrow s _
    cases direction : (Kind.ofStream s.config.server key.stream).direction <;> simp only
    all_goals
      split
      · exact State.fail_limitsGrow s _
      · cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
          (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
        | none => exact State.fail_limitsGrow s _
        | some table =>
          simp only
          have next := State.grow_limitsGrow s _ _ grown
          split
          · exact next
          · exact State.limitsGrow_trans next (State.putRow_limitsGrow _ _ _ _)
  | retire key =>
    simp only [call, State.retire]
    split <;> try exact State.limitsGrow_refl s
    split <;> try exact State.limitsGrow_refl s
    split <;> try exact State.limitsGrow_refl s
    apply Tables.put_each s.tables _ _ (fun k table => (s.tables.get k).limit ≤ table.limit)
      (State.limitsGrow_refl s)
    exact Space.retire_limit (sized _).1 (by assumption)
  | _ =>
    simp only [call, State.requestOpen, State.openCredit, State.pullOpen, State.pullPeerOpen,
      State.receiveCall, State.receiveData, State.receiveEnd, State.pullEnd,
      State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.publishStreamCredit, State.publishConnectionCredit,
      State.publishPeerCredit]
    all_goals repeat first
      | split
      | exact State.limitsGrow_refl s
      | exact State.fail_limitsGrow s _
      | exact State.putRow_limitsGrow s _ _ _

def State.peerPublished (s : State) : Direction → Nat
  | .bidi => s.publishedPeerBidi
  | .uni => s.publishedPeerUni

def State.PeerPublished (s : State) : Prop :=
  ∀ direction, s.peerPublished direction ≤ (s.tables.get (Kind.ofDirection false direction)).limit

theorem call_publishedPeer (s : State) (action : Action) (direction : Direction) :
    (call s action).2.peerPublished direction = s.peerPublished direction ∨
    (call s action).2.peerPublished direction =
      ((call s action).2.tables.get (Kind.ofDirection false direction)).limit := by
  cases direction <;> cases action <;>
    simp only [call, State.requestOpen, State.openCredit, State.completeOpen, State.pullOpen,
      State.discover, State.pullPeerOpen, State.receiveCall, State.receiveData, State.receiveEnd,
      State.pullEnd, State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend,
      State.pullSendEnd, State.stopReceive, State.pullStop, State.peerStop, State.pullStopped,
      State.close, State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail, State.peerPublished]
  all_goals repeat first | split | exact Or.inl rfl | exact Or.inl trivial | exact Or.inr rfl

theorem call_peerPublished {s : State} (h : s.PeerPublished) (sized : s.Sized) (action : Action) :
    (call s action).2.PeerPublished := by
  intro direction
  rcases call_publishedPeer s action direction with same | exactCredit
  · rw [same]
    exact Nat.le_trans (h direction) (call_limitsGrow sized action _)
  · rw [exactCredit]
    exact Nat.le_refl _

theorem execute_peerPublished {s : State} (h : s.PeerPublished) (sized : s.Sized) (actions : List Action) :
    (execute s actions).PeerPublished := by
  induction actions generalizing s with
  | nil => exact h
  | cons action rest ih => exact ih (call_peerPublished h sized action) (call_sized sized action)

theorem every_schedule_peerPublished (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).PeerPublished := by
  apply execute_peerPublished _ (State.initial_sized config)
  intro direction
  cases direction <;> exact Nat.le_refl _

structure State.Published (s : State) : Prop where
  rows : s.RowsPublished
  connection : s.ConnectionPublished
  peer : s.PeerPublished

theorem every_schedule_published (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).Published :=
  ⟨every_schedule_rowsPublished config actions,
    every_schedule_connectionPublished config actions,
    every_schedule_peerPublished config actions⟩

/-- Previously advertised stream allowance fits the same storage ledger
after arbitrary delivery, lease return and terminal transitions. -/
theorem published_stream_liability {s : State} (published : s.Published) (resources : s.Resources)
    (kind : Kind) (row : Nat × Row) (member : row ∈ (s.tables.get kind).rows) :
    row.2.publishedReceive < streamBound ∧
    row.2.publishedReceive ≤ row.2.receive.released + row.2.receive.window := by
  have limit := published.rows kind row member
  have bounded := (resources.rows kind row member).1
  rcases bounded with ⟨_, _, _, _, nonnegative, maximum, backed, _⟩
  unfold Row.Published at limit
  omega

theorem published_connection_liability {s : State} (published : s.Published) (resources : s.Resources) :
    s.publishedConnection < streamBound ∧
    s.publishedConnection ≤ s.receiving.capacity + s.receiving.consumed := by
  have limit := published.connection
  rcases resources.receiving with ⟨_, nonnegative, maximum, _, _, backed⟩
  unfold State.ConnectionPublished at limit
  omega

/-- Rows already present and future streams permitted by the published
count share one finite row budget. Retirement never needs a tombstone list. -/
theorem published_peer_liability {s : State} (published : s.Published) (sized : s.Sized)
    (direction : Direction) :
    s.peerPublished direction ≤ nameBound ∧
    (s.tables.get (Kind.ofDirection false direction)).rows.length +
        Implicit.size (s.tables.get (Kind.ofDirection false direction)).implicit +
        (s.peerPublished direction - (s.tables.get (Kind.ofDirection false direction)).next) ≤
      State.configuredCapacity s.config (Kind.ofDirection false direction) := by
  have allowance := published.peer direction
  have bounded := sized (Kind.ofDirection false direction)
  have live := Space.live_bound bounded.1
  rcases bounded with ⟨⟨count, opened, backed, maximum⟩, _, capacity⟩
  omega

namespace PublicationExamples

example : Examples.advertised.ConnectionPublished := by
  unfold State.ConnectionPublished
  decide

example : (State.initial Examples.config).publishedConnection = 4 ∧
    Examples.renewed.publishedConnection = 4 ∧
    Examples.advertised.publishedConnection = 6 := by decide

example : ¬ ({ State.initial Examples.config with publishedConnection := 5 } : State).ConnectionPublished := by
  unfold State.ConnectionPublished
  decide

example : ¬ ({ State.initial Examples.config with publishedPeerUni := 2 } : State).PeerPublished := by
  intro invalid
  have bound := invalid .uni
  change 2 ≤ 1 at bound
  omega

end PublicationExamples

#print axioms every_schedule_published
#print axioms published_stream_liability
#print axioms published_connection_liability
#print axioms published_peer_liability

end Http3Stream.Boundary

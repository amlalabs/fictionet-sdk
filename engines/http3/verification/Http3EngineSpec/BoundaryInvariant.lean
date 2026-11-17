import Http3EngineSpec.Boundary

/-!
Identity invariants of the concrete stream boundary. Runtime identities
occupy checked finite domains. Trace histories belong to the proof and do not
require a list of old stream names or generations in the provider. Publication
liability and byte provenance need their separate transition invariants.
-/

namespace Http3Stream

def OpenRequest.ForEpoch (request : OpenRequest) (epoch : Nat) : Prop :=
  request.epoch = epoch ∧ request.ticket < counterBound

def OpenNotice.ForEpoch (notice : OpenNotice) (epoch : Nat) : Prop :=
  match notice with
  | .failed request _ => request.ForEpoch epoch
  | .opened request key => request.ForEpoch epoch ∧ key.epoch = epoch ∧ key.stream < streamBound

def Opening.Scalars (s : Opening) : Prop :=
  s.epoch < counterBound ∧
  (∀ request, s.pending = some request → request.ForEpoch s.epoch) ∧
  (∀ notice, s.notice = some notice → notice.ForEpoch s.epoch)

namespace Opening

theorem initial_scalars (server : Bool) : (initial server).Scalars := by
  refine ⟨by change 0 < counterBound; decide, ?_, ?_⟩
  all_goals intro value impossible; cases impossible

theorem request_scalars {s : Opening} (h : s.Scalars) (request : OpenRequest) :
    (s.request request).2.Scalars := by
  unfold Opening.request
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  split <;> try exact h
  refine ⟨h.1, ?_, h.2.2⟩
  intro actual pending
  cases pending
  change request.epoch = s.epoch ∧ request.ticket < counterBound
  exact ⟨by omega, by omega⟩

theorem credit_scalars {s : Opening} (h : s.Scalars) (direction : Direction) (maximum : Nat) :
    (s.credit direction maximum).2.Scalars := by
  unfold credit
  split <;> try exact h
  split <;> try exact h
  cases direction <;> exact h

theorem finish_scalars {s : Opening} (h : s.Scalars) (notice : OpenNotice)
    (valid : notice.ForEpoch s.epoch) : (s.finish notice).Scalars := by
  refine ⟨h.1, ?_, ?_⟩
  · intro request impossible; cases impossible
  · intro actual stored; cases stored; exact valid

theorem advanceName_scalars {s : Opening} (h : s.Scalars) (direction : Direction) :
    (s.advanceName direction).Scalars := by cases direction <;> exact h

theorem advanceName_epoch (s : Opening) (direction : Direction) :
    (s.advanceName direction).epoch = s.epoch := by cases direction <;> rfl

theorem complete_scalars {s : Opening} (h : s.Scalars) : s.complete.2.Scalars := by
  unfold complete
  split <;> try exact h
  cases pending : s.pending with
  | none => exact h
  | some request =>
    have valid := h.2.1 request pending
    simp only
    split
    · exact finish_scalars h (.failed request .closed) valid
    split
    · exact finish_scalars h (.failed request .exhausted) valid
    split <;> try exact h
    apply finish_scalars (advanceName_scalars h request.direction)
    rw [advanceName_epoch]
    refine ⟨valid, rfl, ?_⟩
    exact name_valid (by omega)

theorem take_scalars {s : Opening} (h : s.Scalars) : s.take.2.Scalars := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro value impossible
  cases impossible

theorem close_scalars {s : Opening} (h : s.Scalars) : s.close.Scalars := h

theorem call_scalars {s : Opening} (h : s.Scalars) (action : Action) : (call s action).2.Scalars := by
  cases action with
  | request request => exact request_scalars h request
  | credit direction maximum => exact credit_scalars h direction maximum
  | complete => exact complete_scalars h
  | take => exact take_scalars h
  | close => exact close_scalars h

end Opening

def OpeningPair.Scalars (s : OpeningPair) : Prop := s.bidi.Scalars ∧ s.uni.Scalars

namespace OpeningPair

theorem initial_scalars (server : Bool) : (initial server).Scalars :=
  ⟨Opening.initial_scalars server, Opening.initial_scalars server⟩

theorem routed_scalars {s : OpeningPair} (h : s.Scalars) (direction : Direction) (action : Opening.Action) :
    (s.routed direction action).2.Scalars := by
  cases direction with
  | bidi => exact ⟨Opening.call_scalars h.1 action, h.2⟩
  | uni => exact ⟨h.1, Opening.call_scalars h.2 action⟩

theorem call_scalars {s : OpeningPair} (h : s.Scalars) (action : Action) : (s.call action).2.Scalars := by
  cases action with
  | request request => exact routed_scalars h _ _
  | credit direction maximum => exact routed_scalars h _ _
  | complete direction => exact routed_scalars h _ _
  | take direction => exact routed_scalars h _ _
  | close => exact ⟨Opening.close_scalars h.1, Opening.close_scalars h.2⟩

end OpeningPair

namespace Boundary

theorem Row.pullEnd_key (row : Row) : row.pullEnd.2.receive.key = row.receive.key := by
  unfold Row.pullEnd Receiving.cancelRead
  repeat first | split | rfl

theorem Row.endReceive_key {row next : Row} {ending : StreamEnd}
    (bounded : row.Bounded)
    (ended : row.endReceive ending = some next) : next.receive.key = row.receive.key := by
  have after := Row.endReceive_bounded bounded ending ended
  have fixed := (Row.endReceive_counts ending ended).2.2.2
  exact after.2.2.2.1.trans ((congrArg Sending.key fixed).trans bounded.2.2.2.1.symm)

theorem Row.store_key {row next : Row} {segment : ByteStream.OffsetData UInt8}
    (stored : row.store segment = some next) : next.receive.key = row.receive.key := by
  unfold Row.store Receiving.receive at stored
  repeat first | split at stored | cases stored | rfl

def State.Keys (s : State) : Prop :=
  ∀ kind row, row ∈ (s.tables.get kind).rows →
    row.2.receive.key = ⟨s.epoch, 4 * row.1 + kind.tag s.config.server⟩

namespace State

theorem initial_keys (config : Configuration) : (initial config).Keys := by
  intro kind row member
  cases kind <;> cases member

theorem freshRow_key (s : State) (kind : Kind) (ordinal : Nat) :
    (s.freshRow kind ordinal).receive.key = ⟨s.epoch, 4 * ordinal + kind.tag s.config.server⟩ := by
  cases kind <;> rfl

theorem putRow_keys {s : State} (h : s.Keys) {key : Key} {kind : Kind} {index : Nat} {old : Row}
    (located : s.locate key = some (kind, index, old)) (row : Row)
    (same : row.receive.key = old.receive.key) : (s.putRow kind index row).Keys := by
  obtain ⟨ordinal, found⟩ := locate_found located
  apply Tables.put_each s.tables kind _
    (fun k table => ∀ pair ∈ table.rows,
      pair.2.receive.key = ⟨s.epoch, 4 * pair.1 + k.tag s.config.server⟩) h
  apply Space.update_rows index row
    (fun n value => value.receive.key = ⟨s.epoch, 4 * n + kind.tag s.config.server⟩) (h kind)
  intro pair actual
  rw [found] at actual
  cases actual
  exact same.trans (h kind (ordinal, old) (List.mem_of_getElem? found))

theorem grow_keys {s : State} (h : s.Keys) (kind : Kind) (ordinal : Nat)
    {table : Space Row} (grown : (s.tables.get kind).grow ordinal (s.freshRow kind) = some table) :
    ({ s with tables := s.tables.put kind table } : State).Keys := by
  apply Tables.put_each s.tables kind _
    (fun k table => ∀ pair ∈ table.rows,
      pair.2.receive.key = ⟨s.epoch, 4 * pair.1 + k.tag s.config.server⟩) h
  exact Space.grow_rows grown
    (fun n value => value.receive.key = ⟨s.epoch, 4 * n + kind.tag s.config.server⟩)
    (h kind) (fun n _ => freshRow_key s kind n)

theorem fail_keys {s : State} (h : s.Keys) (cause : CloseCause) : (s.fail cause).2.Keys := by
  unfold fail
  split <;> exact h

theorem receiveCall_keys {s : State} (h : s.Keys) (key : Key) (operation : Row.ReceiveOperation) :
    (s.receiveCall key operation).2.Keys := by
  unfold receiveCall
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    apply putRow_keys h located _
    exact (Row.receiveOperation_fixed row.receive operation).1

theorem receiveData_keys {s : State} (h : s.Keys) (key : Key) (segment : ByteStream.OffsetData UInt8) :
    (s.receiveData key segment).2.Keys := by
  unfold receiveData
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_keys h _
    split
    · exact fail_keys h _
    split
    · exact fail_keys h _
    cases stored : row.store segment with
    | none => exact fail_keys h _
    | some next =>
      simp only
      split
      · exact fail_keys h _
      · exact putRow_keys h located next (Row.store_key stored)

theorem receiveEnd_keys {s : State} (h : s.Keys) (resources : s.Resources) (key : Key) (ending : StreamEnd) :
    (s.receiveEnd key ending).2.Keys := by
  unfold receiveEnd
  split <;> try exact h
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact fail_keys h _
    split
    · exact fail_keys h _
    split
    · exact fail_keys h _
    cases ended : row.endReceive ending with
    | none => exact fail_keys h _
    | some next =>
      simp only
      split
      · exact fail_keys h _
      · exact putRow_keys h located next (Row.endReceive_key (located_bounded resources.rows located) ended)

theorem pullEnd_keys {s : State} (h : s.Keys) (key : Key) : (s.pullEnd key).2.Keys := by
  unfold pullEnd
  cases located : s.locate key with
  | none => exact h
  | some locatedRow =>
    rcases locatedRow with ⟨kind, index, row⟩
    simp only
    split
    · exact h
    · exact putRow_keys h located row.pullEnd.2 row.pullEnd_key

end State

theorem call_keys {s : State} (h : s.Keys) (resources : s.Resources) (action : Action) :
    (call s action).2.Keys := by
  cases action with
  | receiveCall key operation => exact State.receiveCall_keys h key operation
  | receiveData key segment => exact State.receiveData_keys h key segment
  | receiveEnd key ending => exact State.receiveEnd_keys h resources key ending
  | pullEnd key => exact State.pullEnd_keys h key
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact h
    split
    · split <;> try exact h
      split <;> try exact h
      rename_i table grown
      exact State.grow_keys h _ _ grown
    · exact h
  | discover key =>
    simp only [call, State.discover]
    split <;> try exact h
    split <;> try exact h
    split
    · exact State.fail_keys h _
    cases direction : (Kind.ofStream s.config.server key.stream).direction <;> simp only
    all_goals
      split
      · exact State.fail_keys h _
      · cases grown : (s.tables.get (Kind.ofStream s.config.server key.stream)).grow
          (key.stream / 4) (s.freshRow (Kind.ofStream s.config.server key.stream)) with
        | none => exact State.fail_keys h _
        | some table =>
          simp only
          have next := State.grow_keys h _ _ grown
          split
          · exact next
          · apply State.putRow_keys next <;> first | assumption | rfl
  | retire key =>
    simp only [call, State.retire]
    split <;> try exact h
    split <;> try exact h
    split <;> try exact h
    rename_i receiving table consumed retired
    apply Tables.put_each s.tables _ _
      (fun k table => ∀ pair ∈ table.rows,
        pair.2.receive.key = ⟨s.epoch, 4 * pair.1 + k.tag s.config.server⟩) h
    exact Space.retire_rows retired
      (fun n value => value.receive.key = ⟨s.epoch, 4 * n + Kind.tag s.config.server _⟩) (h _)
  | _ =>
    simp only [call, State.requestOpen, State.openCredit, State.pullOpen, State.pullPeerOpen,
      State.reserve, State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.publishStreamCredit, State.publishConnectionCredit,
      State.publishPeerCredit]
    all_goals repeat first
      | split
      | exact h
      | exact State.fail_keys h _
      | (apply State.putRow_keys h <;> first
          | assumption
          | rfl
          | (simp only [Receiving.close, Receiving.cancelRead]; split <;> rfl))

theorem execute_keys {state : State} (keys : state.Keys)
    (resources : state.Resources) (accounted : state.Accounted) (actions : List Action) :
    (execute state actions).Keys := by
  induction actions generalizing state with
  | nil => exact keys
  | cons action rest ih =>
    exact ih (call_keys keys resources action) (call_resources resources accounted action)
      (call_accounted accounted resources.rows action)

theorem call_opening_scalars {s : State} (h : s.opening.Scalars) (action : Action) :
    (call s action).2.opening.Scalars := by
  cases action with
  | requestOpen request => exact OpeningPair.call_scalars h (.request request)
  | openCredit direction maximum => exact OpeningPair.call_scalars h (.credit direction maximum)
  | completeOpen direction =>
    simp only [call, State.completeOpen]
    split <;> try exact h
    split
    · split <;> try exact h
      split <;> try exact h
      exact OpeningPair.routed_scalars h direction .complete
    · exact OpeningPair.routed_scalars h direction .complete
  | pullOpen direction =>
    simp only [call, State.pullOpen]
    split
    · split
      · exact h
      · exact OpeningPair.routed_scalars h direction .take
    · exact OpeningPair.routed_scalars h direction .take
  | _ =>
    simp only [call, State.discover, State.pullPeerOpen,
      State.receiveCall, State.receiveData, State.receiveEnd, State.pullEnd, State.reserve,
      State.grant, State.sendCall, State.sendCredit, State.finishSend, State.pullSendEnd,
      State.stopReceive, State.pullStop, State.peerStop, State.pullStopped, State.close,
      State.pullClose, State.cleanup, State.retire, State.publishStreamCredit,
      State.publishConnectionCredit, State.publishPeerCredit, State.fail]
    all_goals repeat first
      | split
      | exact h
      | exact OpeningPair.call_scalars h .close

theorem execute_opening_scalars {state : State} (h : state.opening.Scalars) (actions : List Action) :
    (execute state actions).opening.Scalars := by
  induction actions generalizing state with
  | nil => exact h
  | cons action rest ih => exact ih (call_opening_scalars h action)

theorem every_schedule_opening_scalars (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).opening.Scalars :=
  execute_opening_scalars (OpeningPair.initial_scalars config.server) actions

theorem every_schedule_keys (config : Configuration) (actions : List Action) :
    (execute (.initial config) actions).Keys :=
  execute_keys (State.initial_keys config) (State.initial_resources config) (State.initial_accounted config) actions

theorem stream_keys_bounded {state : State} (keys : state.Keys) (sized : state.Sized)
    (epoch : state.epoch < counterBound) (kind : Kind) (row : Nat × Row)
    (member : row ∈ (state.tables.get kind).rows) :
    row.2.receive.key.epoch < counterBound ∧ row.2.receive.key.stream < streamBound := by
  rw [keys kind row member]
  refine ⟨epoch, ?_⟩
  have ordinal := (sized kind).2.1.2.1 row.1
    (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) member))
  have count := (sized kind).1.2.1
  have maximum := (sized kind).1.2.2.2
  have tag : kind.tag state.config.server < 4 := by
    unfold Kind.tag
    split <;> split <;> omega
  unfold nameBound at maximum
  unfold streamBound
  dsimp only
  omega

theorem every_schedule_stream_keys (config : Configuration) (actions : List Action)
    (kind : Kind) (row : Nat × Row)
    (member : row ∈ ((execute (.initial config) actions).tables.get kind).rows) :
    row.2.receive.key.epoch < counterBound ∧ row.2.receive.key.stream < streamBound := by
  apply stream_keys_bounded (every_schedule_keys config actions)
    (every_schedule_sized config actions) _ kind row member
  rw [execute_epoch]
  change 0 < counterBound
  decide

namespace IdentityExamples

def config : Configuration :=
  { Examples.config with sendLocalBidiLimit := 2, sendPeerBidiLimit := 3, sendUniLimit := 4 }

example : ((State.initial config).freshRow .localBidi 0).send.credit.limit = 2 ∧
    ((State.initial config).freshRow .peerBidi 0).send.credit.limit = 3 ∧
    ((State.initial config).freshRow .localUni 0).send.credit.limit = 4 ∧
    ((State.initial config).freshRow .peerUni 0).send.credit.limit = 0 := by decide

def request : OpenRequest := ⟨0, 7, .bidi⟩
def opened : State := execute (.initial config)
  [.openCredit .bidi 1, .requestOpen request, .completeOpen .bidi, .pullOpen .bidi]

example : (opened.locate ⟨0, 0⟩).isSome = true ∧
    opened.opening.bidi.notice = none := by decide

example : (opened.locate ⟨1, 0⟩).isNone = true := by decide

example : ((State.initial config).requestOpen ⟨0, counterBound, .bidi⟩).1 =
    .opening (.step (.refused .invalid)) := by decide

example : ∀ actions, (execute (.initial config) actions).Keys := every_schedule_keys config

end IdentityExamples

#print axioms every_schedule_keys
#print axioms every_schedule_opening_scalars
#print axioms every_schedule_stream_keys

end Boundary

end Http3Stream

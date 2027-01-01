import Millis
import EngineHttp1Acceptance.Refusals
import Http1Engine.Effect.Refusal.Run
import EngineHttp1Acceptance.Runs
import EngineHttp1Acceptance.Timeouts
import RfcAcceptance
import StatementPin
import Http1Engine.Top.LengthBodyRfc
import Http1Engine.Top.RetryReturns
import Http1Engine.Top.Returns
import Http1Engine.Top.Timeouts
import Http1Engine.Effect.Overrun.Never
import Http1Engine.Effect.Timeout.Stop
import Http1Engine.Effect.Timeout.ErrorSpace
import Http1Engine.Effect.Timeout.ErrorOrder
import Http1Engine.Effect.Timeout.Origins
import Http1Engine.Effect.Timeout.Limit
import Http1Engine.Accept.InlineHead
import Http1Engine.Accept.RequestHead
import Http1Engine.Accept.RequestFields
import Http1Engine.Effect.Http1.New
import Http1Engine.Effect.Http1.Emit
import Http1Engine.Effect.Http1.Advance
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Http1.RoomBelow
import Http1Engine.Accept.HeadRun
import Http1Engine.Accept.FirstExchange
import Http1Engine.Effect.Fields.Part
import Http1Engine.Effect.Http1.ServerHead
import Http1Engine.Effect.Http1.ReceivedRequest
import Http1Engine.Effect.Rules.EmptyBody
import Http1Engine.Effect.Rules.New
import Http1Engine.Effect.Rules.ReceiveFirst
import Http1Engine.Effect.Rules.Owed
import Queue
import Http1BridgeDecoder
import Http1BridgeEncoderState
import Http1Engine.Top.OverPipe
import Http1Engine.Top.Runs
import Http1Reference.Config
import EngineHttp1Acceptance.OverPipe
import EngineHttp1Acceptance.IntakeRetry

/-! # HTTP/1.1 engine: the RFC acceptance test

`Http1EngineLengthBody.length_body_rfc` checked by `#rfc_acceptance` against
`rfc/http1` (`Http1Spec`): a server engine made by `Http1::new` with the
configuration of the engine's own tests is the satisfiability witness, and an
`advance` that completes a message declaring a 3-octet body with none of its
octets is the mutant the statement refutes (RFC 9112 6.3 item 6). -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineAcceptance

/-! ## The mutant of `rules.Http1.advance` -/

/-- The mutant's one step: from `Head`, a head declaring a 3-octet body
queued as message 0 and the message read as complete at the next step; from
`Body`, the end of the message with none of its octets. -/
def mutStep {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Bool × Http1 B H K C HEAD LINES PENDING USER WIRE :=
  match s.read with
  | .Head =>
    (true, { s with
      read := .Body ⟨0#u64, false, false, false, ⟨false, false, false⟩⟩,
      decoder := { s.decoder with request := { s.decoder.request with kind := .Length 3#u64 } },
      user := ⟨s.user.slots.set 0#usize (some (Event.RequestHead 0#u64)), 0#usize, 1#usize⟩,
      connection := { s.connection with live := false } })
  | .Body rd =>
    (true, { s with
      read := .Head,
      user := ⟨s.user.slots.set 1#usize (some (Event.EndMessage rd.number 0#usize)),
        s.user.head, 2#usize⟩ })
  | _ => (false, s)

/-- `advance` replaced by `mutStep`: a recipient that takes a message whose
Content-Length is 3 as complete after 0 octets. -/
def mutAdvance {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok (mutStep s)

/-- `Http1::new` of the test configuration makes a server engine, reading a
head, with an empty application queue at slot 0. -/
theorem new_ok : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () = ok (some s0) ∧
    s0.read = .Head ∧ s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  exact ⟨_, rfl, rfl, by simp, by simp⟩

private abbrev FixtureEngine := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

private abbrev FixtureDecoder := fictionet_proto_http1.http1.decoder.Decoder 1024#usize 270#usize

private structure FreshServer (s : FixtureEngine) : Prop where
  config : s.config = cfg
  server : s.server = true
  read : s.read = .Head
  write : s.write = .Ready
  live : s.connection.live = true
  peer : s.connection.peer_ended = false
  below : s.below = .Open
  started : s.reading.started = false
  users : s.user.len = 0#usize
  userHead : s.user.head = 0#usize
  userBytes : s.user_octets = 0#usize
  wire : s.wire.len = 0#usize
  parked : s.parked = 0#usize
  rules : connection.Rules.new 1#usize false = ok s.rules
  table : fictionet_core.table.Table.new U64 (Exchange Unit) 1#usize = ok s.exchanges

private structure LoadedRequestHead (s : FixtureEngine) (held : Held Unit)
    (d₀ d₁ : FixtureDecoder) (answer : fictionet_proto_http1.http1.decoder.Step)
    (bytes : Slice U8) : Prop where
  newCall : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
    aRU aMU cBU hHU kKU fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s)
  fresh : FreshServer s
  room : rules.Http1.room_below aRU aMU cBU hHU kKU fixtureClock s = ok true
  load : rules.Http1.receive_stream aRU aMU cBU hHU kKU fixtureClock s
    (.Data Http1AcceptanceInlineHead.headOctets) = ok { s with segment := some held }
  heldBytes : held.bytes = Http1AcceptanceInlineHead.headOctets
  cursor : held.at = 0#usize
  prepare : fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder = ok d₀
  readback : Http1AcceptanceRequestHead.PostHeadReadback d₀ d₁ Http1AcceptanceInlineHead.headSlice bytes answer

/-- The normal fixed-length fixture uses the successful server constructor,
native byte admission and the native decoder's accepted head. -/
private theorem load_request_head :
    ∃ s held d₀ d₁ answer bytes, LoadedRequestHead s held d₀ d₁ answer bytes := by
  obtain ⟨s, newCall, _, userHead, userLen⟩ := new_ok
  have created := (Http1EngineRuns.http1_new_iff aRU aMU cBU hHU kKU fixtureClock
    ⟨0#u64⟩ cfg true () () (some s)).1 newCall
  cases created with
  | unfit _ impossible | noDecoder _ _ impossible => cases impossible
  | created _ initial serverCall _ _ _ initialRules _ initialTable wire wireMade _ _ root same fields =>
    have chosen := Option.some.inj same
    subst root
    obtain ⟨emptyWire, emptyWireMade, holds⟩ := QueueProofs.new_spec (Wire Unit) 6#usize
    have eqWire := Result.ok_injective (wireMade.symm.trans emptyWireMade)
    have wireLen : s.wire.len = 0#usize := by
      apply UScalar.eq_of_val_eq
      simpa [fields.wire_eq, eqWire] using holds.1
    have room : rules.Http1.room_below aRU aMU cBU hHU kKU fixtureClock s = ok true := by
      rw [Http1EngineRuns.room_below_eq]
      simp [fields.handed_eq, fields.segment_eq]
    have enough : 48#usize ≤ s.config.stream_segment := by
      rw [fields.config_eq]
      decide
    obtain ⟨held, load, bytesEq, cursor⟩ := Http1AcceptanceInlineHead.take_head
      aRU aMU cBU hHU kKU fixtureClock s (fields.now_eq.trans fields.last_activity_eq.symm)
        (congrArg Config.idle_timeout fields.config_eq) fields.segment_eq enough
    have preparedExists : ∃ prepared,
        fictionet_proto_http1.http1.decoder.Decoder.impl.request initial = ok prepared := by
      obtain ⟨_, _, begins⟩ := Http1BridgeDecoder.begin_spec initial
      exact ⟨_, (Http1BridgeDecoder.request_spec initial).trans begins⟩
    obtain ⟨prepared, prepare⟩ := preparedExists
    have sameBytes : Http1Bridge.sb Http1AcceptanceInlineHead.headSlice =
        Http1AcceptanceRequestHead.postHead := by decide +kernel
    obtain ⟨answer, finish, bytes, readback⟩ := Http1AcceptanceRequestHead.step_post_length
      (by simpa using serverCall) prepare
      rfl rfl rfl rfl rfl Http1AcceptanceInlineHead.headSlice sameBytes
    refine ⟨s, held, ?_⟩
    refine ⟨prepared, finish, ?_⟩
    exact ⟨answer, bytes, {
      newCall := newCall
      fresh := {
        config := fields.config_eq
        server := fields.server_eq
        read := fields.read_eq
        write := fields.write_eq
        live := fields.live_eq
        peer := fields.peer_ended_eq
        below := fields.below_eq
        started := fields.started_eq
        users := UScalar.eq_of_val_eq (by simpa using userLen)
        userHead := UScalar.eq_of_val_eq (by simpa using userHead)
        userBytes := fields.user_octets_eq
        wire := wireLen
        parked := fields.parked_eq
        rules := by rw [fields.rules_eq]; exact initialRules
        table := by rw [fields.exchanges_eq]; exact initialTable
      }
      room := room
      load := load
      heldBytes := bytesEq
      cursor := cursor
      prepare := by rw [fields.decoder_eq]; exact prepare
      readback := readback
    }⟩

/-! ## Refused lower intake -/

/-- With a request head held, the public intake returns a second event intact. -/
theorem intake_refusal_witness :
    ∃ (fresh : FixtureEngine) (held : Held Unit)
      (returned : fictionet_interface_byte_stream.Event Unit) (after : FixtureEngine),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
        aRU aMU cBU hHU kKU fixtureClock ⟨0#u64⟩ cfg true () () = ok (some fresh) ∧
      rules.Http1.receive_stream aRU aMU cBU hHU kKU fixtureClock fresh
        (.Data Http1AcceptanceInlineHead.headOctets) = ok { fresh with segment := some held } ∧
      let blocked := { fresh with segment := some held }
      let offered := fictionet_interface_byte_stream.Event.Data Http1AcceptanceInlineHead.headOctets
      Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked ⟨1#u64⟩ offered =
        ok (.Err returned, after) ∧
      returned = offered ∧ after = blocked ∧ after.now = blocked.now := by
  obtain ⟨fresh, held, _, _, _, _, loaded⟩ := load_request_head
  let blocked := { fresh with segment := some held }
  let offered := fictionet_interface_byte_stream.Event.Data Http1AcceptanceInlineHead.headOctets
  have refused : Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked ⟨1#u64⟩ offered =
      ok (.Err offered, blocked) := by
    rw [Http1.take_below, Http1EngineRuns.room_below_eq]
    simp [blocked]
  exact ⟨fresh, held, offered, blocked, loaded.newCall, loaded.load, refused,
    (Http1EnginePorts.intake_refusal aRU aMU cBU hHU kKU fixtureClock blocked blocked ⟨1#u64⟩).1
      offered offered refused⟩

/-- The lower intake returns the item but changes who holds the buffer. -/
private def mutTakeBelow {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (event : fictionet_interface_byte_stream.Event B) :
    Result (core.result.Result Unit (fictionet_interface_byte_stream.Event B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) := do
  let (answer, after) ← Http1.take_below aR aM cB hH kK cC s now event
  match answer with
  | .Err returned => ok (.Err returned, { after with handed := !after.handed })
  | .Ok () => ok (.Ok (), after)

private abbrev LowerTake :=
  ∀ {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize},
    core.convert.AsRef B (Slice U8) → core.convert.AsMut B (Slice U8) →
    core.clone.Clone B → fields.Head H → fictionet_proto_http1.http1.send.Knowledge K →
    Clock C → Http1 B H K C HEAD LINES PENDING USER WIRE → fictionet_core.Time →
    fictionet_interface_byte_stream.Event B →
    Result (core.result.Result Unit (fictionet_interface_byte_stream.Event B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE)

private def IntakeRefusalWith (takeBelow : LowerTake) : Prop :=
  ∀ {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s next : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time),
    (∀ ev returned, takeBelow aR aM cB hH kK cC s now ev = ok (.Err returned, next) →
      returned = ev ∧ next = s ∧ next.now = s.now) ∧
    (∀ cmd returned, Http1.take_above aR aM cB hH kK cC s now cmd = ok (.Err returned, next) →
      next = s ∧ next.now = s.now ∧
      (returned = .Busy cmd ∨ ∃ needed, returned = .Room cmd needed))

private def offeredData : fictionet_interface_byte_stream.Event Unit :=
  .Data Http1AcceptanceInlineHead.headOctets

private theorem refused_data_fixture :
    ∃ blocked : FixtureEngine,
      Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked ⟨1#u64⟩ offeredData =
        ok (.Err offeredData, blocked) := by
  obtain ⟨fresh, held, returned, priorAfter, _, _, refused, sameItem, sameState, _⟩ :=
    intake_refusal_witness
  subst returned
  subst priorAfter
  exact ⟨{ fresh with segment := some held }, refused⟩

/-- The refusal contract with its lower intake replaced by the mutant is false. -/
theorem intake_refusal_mutant_refuted : ¬ IntakeRefusalWith @mutTakeBelow := by
  intro claim
  obtain ⟨blocked, run⟩ := refused_data_fixture
  let after := { blocked with handed := !blocked.handed }
  have mutated : mutTakeBelow aRU aMU cBU hHU kKU fixtureClock blocked ⟨1#u64⟩ offeredData =
      ok (.Err offeredData, after) := by
    simp [mutTakeBelow, run, after]
  have unchanged := ((claim aRU aMU cBU hHU kKU fixtureClock blocked after ⟨1#u64⟩).1
    offeredData offeredData mutated).2.1
  have handed : (!blocked.handed) = blocked.handed := congrArg (·.handed) unchanged
  exact (Bool.not_eq_self _).mp handed

/-- Change only the returned item of an actual lower refusal. -/
private def mutReturnOther : LowerTake :=
  fun aR aM cB hH kK cC s now ev => do
    let (answer, after) ← Http1.take_below aR aM cB hH kK cC s now ev
    match answer with
    | .Err _ => ok (.Err .Closed, after)
    | .Ok () => ok (.Ok (), after)

/-- Returning a close event for a refused data event violates the same contract. -/
theorem intake_refusal_wrong_item_refuted : ¬ IntakeRefusalWith mutReturnOther := by
  intro claim
  obtain ⟨blocked, run⟩ := refused_data_fixture
  have mutated : mutReturnOther aRU aMU cBU hHU kKU fixtureClock blocked ⟨1#u64⟩ offeredData =
      ok (.Err .Closed, blocked) := by
    simp [mutReturnOther, run]
  have same := ((claim aRU aMU cBU hHU kKU fixtureClock blocked blocked ⟨1#u64⟩).1
    offeredData .Closed mutated).1
  cases same

private theorem room_for_head (s : FixtureEngine) (needsUser needsWire : Usize)
    (userLen : s.user.len = 0#usize) (wireLen : s.wire.len = 0#usize)
    (userFits : needsUser ≤ 6#usize) (wireFits : needsWire ≤ 6#usize) :
    rules.Http1.room aRU aMU cBU hHU kKU fixtureClock s needsUser needsWire = ok true := by
  apply (Http1EngineRuns.room_iff aRU aMU cBU hHU kKU fixtureClock s needsUser needsWire true).2
  refine .checked (by rw [userLen]; decide) (by rw [wireLen]; decide)
    6#usize (by rw [userLen]; exact usize_sub_eq _ _ _ (by simp) (by simp))
    userFits 6#usize (by rw [wireLen]; exact usize_sub_eq _ _ _ (by simp) (by simp)) ?_
  simp [wireFits]

private theorem fresh_head_step_ready (s : FixtureEngine) (held : Held Unit)
    (fresh : FreshServer s) (heldBytes : held.bytes = Http1AcceptanceInlineHead.headOctets)
    (cursor : held.at = 0#usize) :
    rules.Http1.own_work aRU aMU cBU hHU kKU fixtureClock { s with segment := some held } = ok none ∧
    rules.Http1.readable aRU aMU cBU hHU kKU fixtureClock { s with segment := some held } = ok true := by
  let loaded := { s with segment := some held }
  have initial := Http1EngineRules.rules_new_post fresh.rules
  have pending : loaded.rules.pending = 0#usize := initial.pending
  have ownRoom := room_for_head loaded rules.RULE_EVENTS rules.RULE_WRITES fresh.users fresh.wire
    (by rw [rules.RULE_EVENTS]; decide) (by rw [rules.RULE_WRITES]; decide)
  have readRoom : rules.Http1.read_room aRU aMU cBU hHU kKU fixtureClock loaded = ok true := by
    apply (Http1EngineRuns.read_room_iff aRU aMU cBU hHU kKU fixtureClock loaded true).2
    refine .checked fresh.parked 2#usize
      (by rw [pending]; exact Http1EngineLengthBody.usize_zero_add _) ?_
    apply room_for_head loaded _ _ fresh.users fresh.wire
    · unfold Http1EngineRuns.readRoomEvents
      rw [rules.HEAD_EVENTS]
      decide
    · rw [rules.READ_WRITES]
      decide
  refine ⟨?_, ?_⟩
  · apply (Http1EngineRuns.own_work_iff aRU aMU cBU hHU kKU fixtureClock loaded none).2
    refine .timeoutChecked ownRoom ?_ (fun _ _ => Or.inr ⟨?_, ?_⟩) false ?_ rfl
    · have ready : loaded.write = .Ready := fresh.write
      simp [Http1EngineRuns.writeTickDue, ready]
    · exact (Http1EngineRules.owed_iff loaded.rules .Idle).2 (.idleEmpty pending rfl)
    · have peer : loaded.connection.peer_ended = false := fresh.peer
      have head : loaded.read = .Head := fresh.read
      simp [peer, head, Http1EngineRuns.readIsDiscard]
    · apply Http1EngineRuns.timed_out_none
      exact congrArg Config.idle_timeout fresh.config
  · apply Http1EngineRuns.loaded_head_readable aRU aMU cBU hHU kKU fixtureClock
      loaded held 48#usize readRoom fresh.read fresh.started fresh.server rfl
    · rw [heldBytes]
      exact Http1AcceptanceInlineHead.headOctets_len aRU
    · rw [cursor]
      decide
    · rw [pending]
      decide

private theorem publish_origin_head (s : FixtureEngine) (bytes : Slice U8)
    (origin : s.decoder.request.form = .Origin) (kind : s.decoder.request.kind = .Length 5#u64)
    (methodStart : s.decoder.request.method.start.val ≤ s.decoder.request.method.end.val)
    (methodEnd : s.decoder.request.method.end.val ≤ bytes.val.length)
    (octets : Http1.octets aRU aMU cBU hHU kKU fixtureClock s = ok bytes)
    (receive : ∀ info : connection.Info, info.error = none → ∃ next,
      connection.Rules.receive_request s.rules info = ok (some 0#u64, next))
    (freshTable : fictionet_core.table.Table.new U64 (Exchange Unit) 1#usize = ok s.exchanges)
    (userHead : s.user.head = 0#usize) (userLen : s.user.len = 0#usize)
    (userBytes : s.user_octets = 0#usize) (parked : s.parked = 0#usize)
    (metadata : ∀ view : FixtureEngine,
      view.decoder = s.decoder → view.segment = s.segment → view.head_at = s.head_at →
      ∃ req, rules.Http1.received_request aRU aMU cBU hHU kKU fixtureClock view = ok req) :
    ∃ out, rules.Http1.server_head aRU aMU cBU hHU kKU fixtureClock s = ok out ∧
      Http1EngineLengthBody.Pushed s.user out.user [.RequestHead 0#u64] ∧ out.decoder = s.decoder := by
  obtain ⟨method, part, _⟩ := Http1EngineRuns.part_spec bytes
    s.decoder.request.method.start s.decoder.request.method.end methodStart methodEnd
  let facts := Http1EngineRuns.method_facts_spec method
  let modern := (Http1Bridge.Head.specVersion s.decoder.request.version).atLeast11
  let info := { connection.Info.IDLE with
    asked := facts.asked
    close := s.decoder.request.close
    received := false
    work := .Waiting
    upgrade := s.decoder.request.connection_upgrade
    error := none
    traits := { connection.Info.IDLE.traits with
      modern := modern
      safe := facts.safe
      idempotent := facts.idem }
    expect := { connection.Info.IDLE.expect with
      continue_due := modern && s.decoder.request.expect_continue && !false
      sent100 := false
      expects := s.decoder.request.expect_continue } }
  obtain ⟨nextRules, readRules⟩ := receive info rfl
  let callPrefix : Http1EngineRuns.ServerHeadPrefix aRU aMU cBU hHU kKU fixtureClock s := {
    oc := bytes
    s1 := method
    asked := facts.asked
    safe := facts.safe
    idem := facts.idem
    modern := modern
    empty := false
    info := info
    o := some 0#u64
    rr := nextRules
    hoct := octets
    hpart := part
    hmf := facts.eq
    hmod := Http1EngineRuns.at_least_11_spec _
    hemp := by rw [kind, Http1EngineRules.empty_body_eq]; rfl
    hinfo := {
      asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
      upgrade_eq := rfl, error_eq := rfl, modern_eq := rfl, safe_eq := rfl
      idempotent_eq := rfl, continue_due_eq := rfl, sent100_eq := rfl, expects_eq := rfl
    }
    hrr := readRules
  }
  let initialExchange : Exchange Unit := Exchange.mk (head := none)
    (request := RequestFacts.mk (method := alloc.vec.Vec.new U8)
      (version := fictionet_proto_http1.http1.start.Version.HTTP_11) (te := none) (upgrade := none))
  obtain ⟨nextTable, back, inserted, slot⟩ :=
    Http1AcceptanceFirstExchange.insert_get_mut s.exchanges initialExchange freshTable
  let afterInsert := { s with
    rules := nextRules
    exchanges := nextTable
    oldest := if nextRules.pending = 1#usize then 0#usize else s.oldest }
  have insertCall : rules.Http1.insert aRU aMU cBU hHU kKU fixtureClock
      { s with rules := nextRules } 0#u64 none = ok (some 0#usize, afterInsert) := by
    apply (Http1EngineRuns.http1_insert_iff aRU aMU cBU hHU kKU fixtureClock _ _ _ _ _).2
    exact .inserted initialExchange {
      head_eq := rfl, method_eq := rfl, version_eq := rfl, te_eq := rfl, upgrade_eq := rfl
    } 0#usize nextTable inserted rfl rfl
  obtain ⟨req, readMetadata⟩ := metadata afterInsert rfl rfl rfl
  let exchange := { initialExchange with request := req }
  let withExchange := { afterInsert with exchanges := back (some exchange) }
  let exposed := { withExchange with hidden_field := none }
  have exposeCall : rules.Http1.hide_host aRU aMU cBU hHU kKU fixtureClock
      withExchange (Http1EngineRuns.formIsAbsolute s.decoder.request.form) = ok exposed := by
    rw [origin]
    rfl
  let boundary := ReceiveBoundary.mk (connect := Http1EngineRuns.askedIsConnect facts.asked)
    (close_after := false) (explicit := false)
  let body := Receiving.mk (number := 0#u64) (close := s.decoder.request.close)
    (to_close := false) (discard := false) (after := boundary)
  let reading := { exposed with
    read := Read.Body body
    connection := { exposed.connection with peer11 := exposed.connection.peer11 || modern } }
  let active := { reading with last_activity := reading.now }
  obtain ⟨out, emitted, queued, decoder⟩ := Http1EngineRuns.emit_first_request_head
    aRU aMU cBU hHU kKU fixtureClock active 0#u64 userHead userLen userBytes parked (by decide)
  refine ⟨out, ?_, queued, decoder⟩
  apply (Http1EngineRuns.server_head_iff aRU aMU cBU hHU kKU fixtureClock s out).2
  refine .accepted callPrefix 0#u64 0#usize afterInsert exposed active out req (some initialExchange)
    back (.Body body) rfl insertCall readMetadata slot exposeCall (Or.inr ?_)
    (Http1EngineRuns.active_eq aRU aMU cBU hHU kKU fixtureClock reading) emitted rfl
  refine ⟨rfl, body, ?_, rfl⟩
  exact {
    number_eq := rfl, close_eq := rfl, to_close_eq := rfl, discard_eq := rfl
    connect_eq := rfl, close_after_eq := rfl, explicit_eq := rfl
  }

private structure FixedHeadRun (start loaded finish : FixtureEngine) : Prop where
  newCall : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize
    aRU aMU cBU hHU kKU fixtureClock ⟨0#u64⟩ cfg true () () = ok (some start)
  room : rules.Http1.room_below aRU aMU cBU hHU kKU fixtureClock start = ok true
  load : rules.Http1.receive_stream aRU aMU cBU hHU kKU fixtureClock start
    (.Data Http1AcceptanceInlineHead.headOctets) = ok loaded
  advance : rules.Http1.advance aRU aMU cBU hHU kKU fixtureClock loaded = ok (true, finish)
  queued : Event.RequestHead 0#u64 ∈ Http1EngineLengthBody.madeOf loaded.user finish.user
  request : ∃ head, Http1.request aRU aMU cBU hHU kKU fixtureClock finish = ok head ∧ head.kind = .Length 5#u64

private theorem run_fixed_head : ∃ start loaded finish, FixedHeadRun start loaded finish := by
  obtain ⟨start, held, parsedRun⟩ := load_request_head
  obtain ⟨prepared, updated, parsedRun⟩ := parsedRun
  obtain ⟨answer, bytes, evidence⟩ := parsedRun
  let loaded := { start with segment := some held }
  let afterHeld := { held with «at» := answer.consumed }
  let dispatch := { loaded with
    decoder := updated
    segment := some afterHeld
    reading := { loaded.reading with
      started := core.option.Option.is_none answer.stop
      again := core.option.Option.is_some answer.event && core.option.Option.is_none answer.stop }
    head_at := held.at }
  have heldBytes : fictionet_core.byte_stream.octets.Octets.bytes aRU held.bytes =
      ok Http1AcceptanceInlineHead.headSlice := by
    rw [evidence.heldBytes]
    exact Http1AcceptanceInlineHead.headOctets_bytes aRU
  have tail : fields.tail Http1AcceptanceInlineHead.headSlice held.at =
      ok Http1AcceptanceInlineHead.headSlice := by
    rw [evidence.cursor, Http1EngineLengthBody.tail_eq]
    congr 1
  have dispatchOctets : ∀ view : FixtureEngine, view.decoder = dispatch.decoder →
      view.segment = dispatch.segment → view.head_at = dispatch.head_at →
      Http1.octets aRU aMU cBU hHU kKU fixtureClock view = ok bytes := by
    intro view decoder segment headAt
    apply Http1EngineRuns.http1_octets_of_held aRU aMU cBU hHU kKU fixtureClock
      view segment headAt heldBytes tail
    rw [decoder]
    exact evidence.readback.octets
  have origin : updated.request.form = .Origin := evidence.readback.parsed.form
  have bounds := evidence.readback.parsed.methodIn
  have receiveFirst (info : connection.Info) (clean : info.error = none) :
      ∃ next, connection.Rules.receive_request dispatch.rules info = ok (some 0#u64, next) := by
    obtain ⟨next, got, _⟩ := Http1EngineRules.receive_first start.rules info evidence.fresh.rules clean
    exact ⟨next, got⟩
  obtain ⟨finish, publish, queued, keptDecoder⟩ := publish_origin_head dispatch bytes origin
    evidence.readback.kind bounds.1 bounds.2 (dispatchOctets dispatch rfl rfl rfl)
    receiveFirst evidence.fresh.table evidence.fresh.userHead evidence.fresh.users
    evidence.fresh.userBytes evidence.fresh.parked (by
      intro view decoder segment headAt
      have reads := dispatchOctets view decoder segment headAt
      change view.decoder = updated at decoder
      obtain ⟨te, upgrade⟩ := Http1AcceptanceRequestFields.request_option_fields_absent
        aRU aMU cBU hHU kKU fixtureClock view decoder evidence.readback reads
      have methodStart : view.decoder.request.method.start.val ≤ view.decoder.request.method.end.val := by
        rw [decoder]
        exact bounds.1
      have methodEnd : view.decoder.request.method.end.val ≤ bytes.val.length := by
        rw [decoder]
        exact bounds.2
      obtain ⟨method, part, methodBytes⟩ := Http1EngineRuns.part_spec bytes
        view.decoder.request.method.start view.decoder.request.method.end methodStart methodEnd
      have methodReads : method.val.map (fun b : U8 => UInt8.ofNat b.val) =
          Http1AcceptanceRequestHead.postLine.method := by
        rw [methodBytes, decoder]
        exact evidence.readback.parsed.method
      have methodLen := congrArg List.length methodReads
      have fits : method.val.length < Usize.max := by
        have fixed : Http1AcceptanceRequestHead.postLine.method.length = 4 := by decide +kernel
        rw [List.length_map, fixed] at methodLen
        rw [methodLen]
        scalar_tac
      exact Http1EngineRuns.received_request_no_offers aRU aMU cBU hHU kKU fixtureClock
        view bytes method reads part fits te upgrade)
  have ready := fresh_head_step_ready start held evidence.fresh evidence.heldBytes evidence.cursor
  have below : loaded.below ≠ .Failed := by
    have openBelow : loaded.below = .Open := evidence.fresh.below
    simp [openBelow]
  have heldLength : fictionet_core.byte_stream.octets.Octets.len aRU held.bytes = ok 48#usize := by
    rw [evidence.heldBytes]
    exact Http1AcceptanceInlineHead.headOctets_len aRU
  have remaining : held.at < 48#usize := by rw [evidence.cursor]; decide
  have consumed : held.at + answer.consumed = ok answer.consumed := by
    rw [evidence.cursor]
    exact Http1EngineLengthBody.usize_zero_add _
  have advance := Http1EngineRuns.advance_started_request_head aRU aMU cBU hHU kKU fixtureClock
    loaded finish held 48#usize answer.consumed Http1AcceptanceInlineHead.headSlice
    Http1AcceptanceInlineHead.headSlice prepared updated answer evidence.fresh.live below
    ready.1 ready.2 evidence.fresh.read evidence.fresh.server evidence.fresh.started rfl heldLength
    remaining heldBytes tail evidence.prepare evidence.readback.step consumed evidence.readback.event publish
  refine ⟨start, loaded, finish, {
    newCall := evidence.newCall
    room := evidence.room
    load := evidence.load
    advance := advance
    queued := ?_
    request := ?_
  }⟩
  · rw [Http1EngineLengthBody.madeOf_pushed queued]
    simp
  · refine ⟨updated.request, ?_, evidence.readback.kind⟩
    change fictionet_proto_http1.http1.decoder.Decoder.request_head finish.decoder = ok updated.request
    exact (Http1EngineRuns.decoder_request_head_eq _).trans
      (congrArg (fun d : FixtureDecoder => ok d.request) keptDecoder)

end Http1EngineAcceptance

open Http1EngineAcceptance

#rfc_acceptance Http1EngineLengthBody.length_body_rfc
  (witness :=
    let ⟨start, loaded, finish, run⟩ := run_fixed_head
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, fixtureClock, ⟨0#u64⟩, cfg, true, (), (), start, run.newCall, 2,
      (fun i => if i = 0 then start else if i = 1 then loaded else finish),
      (fun i => if i = 0 then 1 else 2),
      (fun _ => ⟨0#u64⟩), (fun _ => .Data Http1AcceptanceInlineHead.headOctets),
      (fun _ => .Close), (fun _ => true), (fun _ => none), (fun _ => none), rfl,
      (fun i hi => by
        match i, hi with
        | 0, _ => exact ⟨run.room, run.load⟩
        | 1, _ => exact run.advance),
      1, 0#u64, 5#u64, by decide, by decide, Or.inl ⟨run.queued, run.request⟩, trivial⟩)
  (mutant rules.Http1.advance := @mutAdvance)
  (refutes := fun claim => by
    obtain ⟨s0, hnew, hread, hhead, hlen⟩ := new_ok
    have e0 : mutStep s0 = (true, (mutStep s0).2) := by
      unfold mutStep; rw [hread]
    have e1 : mutStep (mutStep s0).2 = (true, (mutStep (mutStep s0).2).2) := by
      unfold mutStep; rw [hread]
    -- Two `advance` steps of the mutant: the head of message 0 declaring 3
    -- octets, then the end of message 0 with none of them.
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () ()
      s0 hnew) 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => ⟨0#u64⟩) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
      (fun _ => none) (fun _ => none) rfl
      (by
        intro i hi
        match i, hi with
        | 0, _ => show ok (mutStep s0) = ok (true, (mutStep s0).2); exact congrArg ok e0
        | 1, _ =>
          show ok (mutStep (mutStep s0).2) = ok (true, (mutStep (mutStep s0).2).2)
          exact congrArg ok e1)
      0 0#u64 3#u64 (by decide) (by decide)
      (Or.inl ⟨by simp [mutStep, hread, hhead, hlen], ⟨_, rfl, by simp [mutStep, hread]⟩⟩)
    -- The trace read off the run is `[declared 3, complete]`.
    simp [mutStep, hread, hhead, hlen, List.range_succ] at hrun
    -- `complete` after 0 of the 3 declared octets.
    exact absurd ((hrun.2 [.declared 3] .complete [] rfl).1 rfl)
      (by simp [Http1Spec.LengthBodyEvent.received])
  )
  (pin := 2125332371813376117)

/-! ## HTTP/1 over the in-memory pipe

`Http1EngineOverPipe.http1_over_pipe` checked the same way. The witness is a
schedule from `Pipe::new` (four octets), two `Over::new` and two engines
from `Http1::new` with the configuration of the engine's own tests (a client
at end `A`, a server at end `B`), over a world whose `Make` makes no buffer:
`Over::up` and `Over::down` at each end, then the server's application
reads its event queue. The theorem supplies the resulting run. The mutant is the `advance`
above, refuted on the server engine. -/

open Http1OverPipeAcceptance

#rfc_acceptance Http1EngineOverPipe.http1_over_pipe
  (witness :=
    let ⟨sA, hA, _⟩ := client_fresh
    let ⟨sB, hB, _⟩ := server_fresh
    ⟨Unit, Unit, Unit, NoClock, Unit, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize, 4#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      fun _ => ⟨0#u64⟩, fun _ => cfg, isServer, fun _ => (), fun _ => (), fun _ => 64#usize, mkU, mkU_law,
      fixtureOps.read, fixtureOps.write, fixtureOps.clone, fixtureOps.head, fixtureOps.date,
      fixtureOps.knowledge, (fun _ _ _ => ⟨_, rfl⟩),
      5, fun i => if i < 2 then .A else .B,
      fun i => if i = 4 then 4 else if i = 1 ∨ i = 3 then 1 else 0,
      fun _ => ⟨0#u64⟩, fun _ => .Close, pipeE, overAt,
      (fun e => match e with | .A => sA | .B => sB), (), pipeE_new, over_new,
      (fun e => match e with | .A => hA | .B => hB),
      trivial⟩)
  (mutant rules.Http1.advance := @mutAdvance)
  (refutes := fun claim => by
    obtain ⟨sA, hA, -⟩ := client_fresh
    obtain ⟨s0, hnew, hread, hhead, hlen⟩ := new_ok
    have e0 : mutStep s0 = (true, (mutStep s0).2) := by
      unfold mutStep; rw [hread]
    have e1 : mutStep (mutStep s0).2 = (true, (mutStep (mutStep s0).2).2) := by
      unfold mutStep; rw [hread]
    -- The server engine of a joint run from `Http1::new`: two `advance` steps of the
    -- mutant, the head of message 0 declaring 3 octets, then the end of message 0
    -- with none of them.
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
      (fun _ => ⟨0#u64⟩) (fun _ => cfg) isServer (fun _ => ()) (fun _ => ()) (fun _ => 64#usize) mkU mkU_law
      fixtureOps.read fixtureOps.write fixtureOps.clone fixtureOps.head fixtureOps.date
      fixtureOps.knowledge (fun _ _ _ => ⟨_, rfl⟩)
      0 (fun _ => .A) (fun _ => 0) (fun _ => ⟨0#u64⟩) (fun _ => .Close)
      pipeE overAt (fun e => match e with | .A => sA | .B => s0) () pipeE_new over_new
      (fun e => match e with | .A => hA | .B => hnew)).1 .B 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => ⟨0#u64⟩) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
      (fun _ => none) (fun _ => none) rfl
      (by
        intro i hi
        match i, hi with
        | 0, _ => show ok (mutStep s0) = ok (true, (mutStep s0).2); exact congrArg ok e0
        | 1, _ =>
          show ok (mutStep (mutStep s0).2) = ok (true, (mutStep (mutStep s0).2).2)
          exact congrArg ok e1)
      0 0#u64 3#u64 (by decide) (by decide)
      (Or.inl ⟨by simp [mutStep, hread, hhead, hlen], ⟨_, rfl, by simp [mutStep, hread]⟩⟩)
    simp [mutStep, hread, hhead, hlen, List.range_succ] at hrun
    exact absurd ((hrun.2 [.declared 3] .complete [] rfl).1 rfl)
      (by simp [Http1Spec.LengthBodyEvent.received])
  )
  (pin := 17135571902989984353)

/-! ## Full HTTP/1.1 server and client engine runs against `Http1Connection`

`Http1EngineRuns.http1_server_meets_rfc` and `Http1EngineRuns.http1_client_meets_rfc`
checked by `#rfc_acceptance` against `rfc/http1` (`Http1Spec`):
- Server witness: a fresh server engine made by `Http1::new` with the test configuration
  and `Http1Spec.Ref.serverChoices`. Mutant: a `command` handler that accepts
  `Command.Process 0` on a fresh connection without refusing it, violating RFC 9112 9.2
  (`ServerTraceOk`: cannot process a request that was never received).
- Client witness: a fresh client engine made by `Http1::new` with the test configuration
  and `Http1Spec.Ref.clientChoices`. Mutant: an `advance` handler that delivers an
  unsolicited 200 `ResponseHead` on a fresh connection with no outstanding request,
  violating RFC 9112 9.2 (`ClientTraceOk`). -/

open Http1EngineRunsAcceptance

#rfc_acceptance Http1EngineRuns.http1_server_meets_rfc
  (witness :=
    let ⟨s0, hnew, fresh⟩ := server_fresh
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      Http1Spec.Ref.serverChoices, ⟨0#u64⟩, cfg, (), (),
      strictServer_serverChoices, rfl, rfl, rfl, by scalar_tac, by simp [cfg]; scalar_tac,
      s0, hnew, 1, fun _ => s0, fun _ => 4, fun _ => ⟨0#u64⟩, fun _ => .Closed,
      fun _ => .Close, fun _ => false, fun _ => none, fun _ => none, rfl,
      fun i hi => by
        match i, hi with
        | 0, _ => exact pull_fresh fresh,
      trivial⟩)
  (mutant rules.Http1.command := @mutServerCommand)
  (refutes := fun claim => by
    obtain ⟨s0, hnew, htakes, hlen⟩ := server_new_cmd_ok
    obtain ⟨log, htr, -, hno2, -, hcmd⟩ :=
      (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
        Http1Spec.Ref.serverChoices ⟨0#u64⟩ cfg () ()
        strictServer_serverChoices rfl rfl rfl (by scalar_tac) (by simp [cfg]; scalar_tac)
        s0 hnew) 1
        (fun _ => s0) (fun _ => 3) (fun _ => ⟨0#u64⟩) (fun _ => .Closed)
        (fun _ => .Process 0#u64) (fun _ => false) (fun _ => none) (fun _ => none)
        rfl (fun i hi => by
          match i, hi with
          | 0, _ => exact ⟨htakes, rfl⟩)
    rcases hcmd 0 (by decide) rfl with href | ⟨k, -, hproc⟩
    · have hlen1 := (href (by simp [hlen])).1
      omega
    · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hproc
      obtain ⟨m, v, fs, hrecv⟩ := (htr pre (.process k) post hsplit).2.2.2.2.1 k rfl |>.1
      exact hno2 (fun i hi => by match i, hi with | 0, _ => decide) k m v fs
        (hsplit ▸ List.mem_append_left _ hrecv)
  )
  (pin := 12863721011440062560)

#rfc_acceptance Http1EngineRuns.http1_client_meets_rfc
  (witness :=
    let ⟨s0, hnew, fresh⟩ := client_fresh
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      Http1Spec.Ref.clientChoices, ⟨0#u64⟩, cfg, (), (),
      strictClient_clientChoices, rfl, rfl, by scalar_tac, by simp [cfg]; scalar_tac,
      s0, hnew, 1, fun _ => s0, fun _ => 4, fun _ => ⟨0#u64⟩, fun _ => .Closed,
      fun _ => .Close, fun _ => false, fun _ => none, fun _ => none, rfl,
      fun i hi => by
        match i, hi with
        | 0, _ => exact pull_fresh fresh,
      trivial⟩)
  (mutant rules.Http1.advance := @mutClientAdvance)
  (refutes := fun claim => by
    obtain ⟨s0, hnew, hhead, hlen⟩ := client_new_ok
    obtain ⟨log, htr, -, -, hno3, hadv, -⟩ :=
      (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
        Http1Spec.Ref.clientChoices ⟨0#u64⟩ cfg () ()
        strictClient_clientChoices rfl rfl (by scalar_tac) (by simp [cfg]; scalar_tac)
        s0 hnew) 1
        (fun i => if i = 0 then s0 else (mutClientStep s0).2)
        (fun _ => 2) (fun _ => ⟨0#u64⟩) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
        (fun _ => none) (fun _ => none)
        rfl (fun i hi => by
          match i, hi with
          | 0, _ => rfl)
    obtain ⟨m, v, fs, t, hrecv, -⟩ :=
      (hadv 0 (by decide) rfl).1 0#u64 200#u16 200#u16 (by simp [mutClientStep, hhead, hlen])
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hrecv
    have hhead_m := ((htr pre (.recvResponse m 200 v fs t) post hsplit).2.2.2.2.1 m 200 v fs t rfl).1
    have hnil : Http1Spec.outstandingMethods pre = [] :=
      outstandingMethods_nil_of_no_send (fun m' c' hm' =>
        hno3 (fun i hi => by match i, hi with | 0, _ => decide) m' c'
          (hsplit ▸ List.mem_append_left _ hm'))
    rw [hnil] at hhead_m
    cases hhead_m
  )
  (pin := 4663760129007254863)

#rfc_coverage (spec := Http1Connection)
  Http1Spec.LengthBodyTraceOk => Http1EngineLengthBody.length_body_rfc
  Http1Spec.LengthBodyStopOk => not covered
  Http1Spec.ServerTraceOk => Http1EngineRuns.http1_server_meets_rfc
  Http1Spec.ClientTraceOk => Http1EngineRuns.http1_client_meets_rfc
  Http1Spec.ClientStopOk => Http1EngineRuns.http1_client_meets_rfc

/-- info: Http1Engine.Top.PortIntake 16766188682391246398 -/
#guard_msgs in
#statement_pin Http1EnginePorts.intake_refusal

/--
info: Http1Engine.PortIntakeSpec 18424014847163545222
Http1Engine.Top.PortIntake 6206617990174175938
-/
#guard_msgs in
#statement_pin Http1EnginePorts.intake_room

/--
info: Http1Engine.PortIntakeSpec 6313563899182717846
Http1Engine.Top.PortIntake 6057440080114309138
Http1Engine.Top.RetryReturns 16314666326059702192
-/
#guard_msgs in
#statement_pin Http1EnginePorts.intake_room_retry_returns

/--
info: Http1Engine.TimeoutCalls 6645067415739127880
Http1Engine.TimeoutSpec 15119326711666945997
Http1Engine.Top.Timeouts 12601708279802120195
Http1Properties.Timeouts 8872038110783369733
Millis 9517390324948697783
Queue 15578908260622339479
-/
#guard_msgs in
#statement_pin Http1EngineRuns.http1_timeouts

/--
info: Http1Engine.Effect.Returns.Step 14909467926144594947
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1EngineReturns.step_returns

/--
info: Http1Engine.Effect.Returns.TakeBelow 12280933761362762932
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1EngineReturns.take_below_returns

/--
info: Http1Engine.PublicReturns 6779927946046067221
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
Http1Engine.Top.Returns 9268546135063413579
-/
#guard_msgs in
#statement_pin Http1EngineReturns.public_returns

/--
info: Http1Engine.Effect.Core.Result 13951634078428905561
Http1Engine.Effect.Timeout.Turns 13264423009433355100
Http1Engine.StepActivity 8702010049136536267
Http1Engine.TimeoutCalls 14316927753241839094
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_step_activity

/--
info: Http1Engine.Effect.Core.Result 13951634078428905561
Http1Engine.Effect.Timeout.Wait 990460979107483930
Http1Engine.StepWait 4654730500085497719
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_step_wait

/--
info: Http1Engine.Effect.Core.Result 13951634078428905561
Http1Engine.Effect.Timeout.Effects 8023109466867784819
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.StepEffects 2878991717239426340
Http1Engine.TimeoutCalls 6645067415739127880
Http1Engine.TimeoutSpec 9846840281641085927
Http1Properties.Timeouts 8872038110783369733
Millis 9517390324948697783
Queue 15578908260622339479
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_step_effects

/--
info: Http1Engine.Effect.Timeout.Space 5091586080158563880
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpace 5719916086325693882
Http1Engine.TimeoutSpec 3867951531328802753
-/
#guard_msgs in
#statement_pin Http1EngineRuns.http1_timeout_space

/--
info: Http1Engine.ClockLimit 12736106344535525117
Http1Engine.Effect.Timeout.Limit 2902149043812756961
Http1Engine.TimeoutCalls 10020794677072932917
Http1Engine.TimeoutSpec 6079153677514651643
Http1Properties.Timeouts 8872038110783369733
Millis 9517390324948697783
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_clock_limit

/--
info: Http1Engine.CommandWait 2549794325947841160
Http1Engine.Effect.Timeout.Commands 8363203027241259313
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_command_wait

/--
info: Http1Engine.CommandWait 13691827169742232122
Http1Engine.Effect.Core.Result 13951634078428905561
Http1Engine.Effect.Timeout.Origins 15328257571269269748
Http1Engine.IdleOrigin 17903990962060233719
Http1Engine.StepActivity 11160420160829944973
Http1Engine.TimeoutCalls 3168012050010918699
Http1Engine.TimeoutSpec 17909509382197700793
Http1Properties.Timeouts 3521908348513004451
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_idle_origin

/--
info: Http1Engine.Effect.Timeout.Stop 10232189815064079731
Http1Engine.IdleOrigin 401384264156220522
Http1Engine.IdleStop 17178312698248104508
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.StepEffects 4317436489480381
Http1Engine.TimeoutCalls 10020794677072932917
Http1Engine.TimeoutSpec 8661256051191353826
Http1Properties.Timeouts 3521908348513004451
Millis 9517390324948697783
Queue 15578908260622339479
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_idle_stop

/--
info: Http1Engine.DeliverySpace 16915384180591212173
Http1Engine.Effect.Timeout.Delivery 10761563251798558980
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_delivery_space

/--
info: Http1Engine.Effect.Overrun.Never 18224372360618573986
Http1Engine.Overrun 7339305507815910965
Http1Engine.TimeoutCalls 7842854893794825211
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_never_overruns

/--
info: Http1Engine.DeliverySpace 14818760587577156232
Http1Engine.Effect.Timeout.Stop 4909540821146810362
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.StepEffects 4317436489480381
Http1Engine.TimeoutCalls 10020794677072932917
Http1Engine.TimeoutSpec 11472078167469858313
Http1Properties.Timeouts 3521908348513004451
Queue 15578908260622339479
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_idle_without_pull

/--
info: Http1Engine.Effect.Timeout.ErrorSpace 62851555406835204
Http1Engine.ErrorSpace 9841244072471962083
Http1Engine.PublicReturns 9584947041905397658
Http1Engine.TimeoutCalls 6197364357338236038
Http1Engine.TimeoutSpec 1825285323371800341
Millis 9517390324948697783
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_error_space

/--
info: Http1Engine.Effect.Timeout.ErrorOrder 15443167720535580497
Http1Engine.ErrorOrder 16929881114692088605
Http1Engine.TimeoutCalls 4254780304633166411
Http1Engine.TimeoutSpec 17909509382197700793
-/
#guard_msgs in
#statement_pin Http1Timeout.http1_error_order

/--
info: Http1Engine.Effect.Core.Result 13951634078428905561
Http1Engine.Effect.Refusal.Run 10066478288571110327
Http1Engine.Refusals 1654648358874185508
Http1Engine.StepActivity 7710251007220292081
Http1Engine.TimeoutCalls 16284548475517400129
Http1Engine.TimeoutSpec 10100248354018109246
-/
#guard_msgs in
#statement_pin Http1Reports.rejected_heads

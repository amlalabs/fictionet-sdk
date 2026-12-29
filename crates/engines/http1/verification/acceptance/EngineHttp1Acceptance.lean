import RfcAcceptance
import StatementPin
import Http1Engine.Top.LengthBodyRfc
import Http1Engine.Top.RetryReturns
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
import EngineHttp1Acceptance.PipeExample
import EngineHttp1Acceptance.Fixture
import EngineHttp1Acceptance.RequestExample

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

theorem server_ok :
    ∃ d, fictionet_proto_http1.http1.decoder.Decoder.impl.server 1024#usize 270#usize cfg.decoder
      = ok (some d) := by
  unfold fictionet_proto_http1.http1.decoder.Decoder.impl.server
    fictionet_proto_http1.http1.decoder.Decoder.new
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits cfg.decoder.limits true 1024 270 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respNeed, cfg]
    scalar_tac
  simp [this, fictionet_proto_http1.http1.lines.Scanner.new,
    fictionet_proto_http1.http1.chunk_line.ChunkLine.new,
    fictionet_proto_http1.http1.numeral.Numeral.new, fictionet_proto_http1.http1.decoder.bounds]

/-- `Http1::new` of the test configuration makes a server engine, reading a
head, with an empty application queue at slot 0. -/
theorem new_ok : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s0) ∧
    s0.read = .Head ∧ s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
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
    aRU aMU cBU hHU kKU fixtureClock 0#u64 cfg true () () = ok (some s)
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
    0#u64 cfg true () () (some s)).1 newCall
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
      aRU aMU cBU hHU kKU fixtureClock s fields.segment_eq enough
    have preparedExists : ∃ prepared,
        fictionet_proto_http1.http1.decoder.Decoder.impl.request initial = ok prepared := by
      obtain ⟨_, _, begins⟩ := Http1BridgeDecoder.begin_spec initial
      exact ⟨_, (Http1BridgeDecoder.request_spec initial).trans begins⟩
    obtain ⟨prepared, prepare⟩ := preparedExists
    have sameBytes : Http1Bridge.sb Http1AcceptanceInlineHead.headSlice =
        Http1AcceptanceRequestHead.postHead := by decide +kernel
    obtain ⟨answer, finish, bytes, readback⟩ := Http1AcceptanceRequestHead.step_post_length
      (by simpa using serverCall) prepare (by scalar_tac)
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
        aRU aMU cBU hHU kKU fixtureClock 0#u64 cfg true () () = ok (some fresh) ∧
      rules.Http1.receive_stream aRU aMU cBU hHU kKU fixtureClock fresh
        (.Data Http1AcceptanceInlineHead.headOctets) = ok { fresh with segment := some held } ∧
      let blocked := { fresh with segment := some held }
      let offered := fictionet_interface_byte_stream.Event.Data Http1AcceptanceInlineHead.headOctets
      Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked 1#u64 offered =
        ok (.Err returned, after) ∧
      returned = offered ∧ after = blocked ∧ after.now = blocked.now := by
  obtain ⟨fresh, held, _, _, _, _, loaded⟩ := load_request_head
  let blocked := { fresh with segment := some held }
  let offered := fictionet_interface_byte_stream.Event.Data Http1AcceptanceInlineHead.headOctets
  have refused : Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked 1#u64 offered =
      ok (.Err offered, blocked) := by
    rw [Http1.take_below, Http1EngineRuns.room_below_eq]
    simp [blocked]
  exact ⟨fresh, held, offered, blocked, loaded.newCall, loaded.load, refused,
    (Http1EnginePorts.intake_refusal aRU aMU cBU hHU kKU fixtureClock blocked blocked 1#u64).1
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
      Http1.take_below aRU aMU cBU hHU kKU fixtureClock blocked 1#u64 offeredData =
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
  have mutated : mutTakeBelow aRU aMU cBU hHU kKU fixtureClock blocked 1#u64 offeredData =
      ok (.Err offeredData, after) := by
    simp [mutTakeBelow, run, after]
  have unchanged := ((claim aRU aMU cBU hHU kKU fixtureClock blocked after 1#u64).1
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
  have mutated : mutReturnOther aRU aMU cBU hHU kKU fixtureClock blocked 1#u64 offeredData =
      ok (.Err .Closed, blocked) := by
    simp [mutReturnOther, run]
  have same := ((claim aRU aMU cBU hHU kKU fixtureClock blocked blocked 1#u64).1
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
  let exposed := { withExchange with visible_fields := none }
  have exposeCall : rules.Http1.expose_request_fields aRU aMU cBU hHU kKU fixtureClock
      withExchange (Http1EngineRuns.formIsAbsolute s.decoder.request.form) = ok exposed := by
    rw [origin]
    exact (Http1EngineRuns.expose_request_fields_iff aRU aMU cBU hHU kKU fixtureClock _ _ false).2
      (.relative rfl rfl)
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
    aRU aMU cBU hHU kKU fixtureClock 0#u64 cfg true () () = ok (some start)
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
      aRU, aMU, cBU, hHU, kKU, fixtureClock, 0#u64, cfg, true, (), (), start, run.newCall, 2,
      (fun i => if i = 0 then start else if i = 1 then loaded else finish),
      (fun i => if i = 0 then 1 else 2),
      (fun _ => 0#u64), (fun _ => .Data Http1AcceptanceInlineHead.headOctets),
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
    have hrun := (claim aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () ()
      s0 hnew) 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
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
  (pin := 13272111403507510612)

/-! ## HTTP/1 over the in-memory pipe

`Http1EngineOverPipe.http1_over_pipe` checked the same way. The witness is a
joint run from `Pipe::new` (four octets), two `Over::new` and two engines
from `Http1::new` with the configuration of the engine's own tests (a client
at end `A`, a server at end `B`), over a world whose `Make` makes no buffer:
`Over::up` and `Over::down` at each end, then the server's application
reads its event queue. Each call succeeds and leaves the fresh states unchanged. The mutant is the `advance`
above, refuted on the server engine. -/

namespace Http1OverPipeAcceptance

open Http1EngineAcceptance fictionet_interface_streams

/-- A world that makes no buffer: its `Make` law holds with nothing to read. -/
def mkU : over.Make Unit Unit := { make := fun m _ _ => ok (none, m) }

theorem mkU_law : ∀ (m : Unit) (first second : Slice U8) (buf : Unit) (m' : Unit),
    mkU.make m first second = ok (some buf, m') →
    ∃ s, aRU.as_ref buf = ok s ∧ s.val = first.val ++ second.val := by
  intro m first second buf m' h
  simp [mkU] at h

/-- The engine at each end: a client at `A`, a server at `B`. -/
def isServer : pipe.End → Bool
  | .A => false
  | .B => true

def overAt (e : pipe.End) : over.Over pipe.End Unit :=
  { slot := e, out := none, control := none, done := 0#usize, segment := 64#usize,
    sending := .Open, told := .Nothing, finish := .Untold }

theorem over_new (e : pipe.End) : over.Over.new aRU cBU e 64#usize = ok (overAt e) := rfl

/-- The fresh engine's queue fields. -/
structure Fresh {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  front : s.front = none
  user : s.user.len = 0#usize

theorem server_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl⟩

theorem client_fresh : ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
    Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg false () () = ok (some s0) ∧ Fresh s0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, rfl, rfl⟩

abbrev E := Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

/-- The ring of a new pipe of four octets. -/
def ringE : pipe.Ring 4#usize :=
  { octets := Array.repeat 4#usize 0#u8, start := 0#usize, held := 0#usize, writing := .Open }

/-- The pipe `Pipe::new` makes. -/
def pipeE : pipe.Pipe 4#usize := { rings := Array.make 2#usize [ringE, ringE], life := .Open }

theorem pipeE_new : pipe.Pipe.new 4#usize = ok pipeE := by
  simp [pipe.Pipe.new, pipe.Ring.new, pipeE, ringE]

theorem lit_sub_4_0 : (4#usize - 0#usize) = ok 4#usize := Streams.Over.usub_eq (by simp)
theorem lit_add_0_0 : (0#usize + 0#usize) = ok 0#usize := Streams.Over.uadd_eq (by simp)

def sE : Slice U8 := Slice.from [] (by simp)

theorem readableE (e : pipe.End) :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipeE e = ok (sE, sE) := by
  cases e <;> simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipeE, pipe.incoming, Array.index_usize, pipe.Ring.readable, ringE,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sE, lit_sub_4_0, lit_add_0_0]

def infoE : pipe.Status := { ready := 0#u64, queued := 0#u64, ending := .Open }

private theorem cast_empty_length :
    UScalar.cast .U64 (0#usize) = 0#u64 :=
  UScalar.eq_of_val_eq (by rw [Streams.Over.cast_u64]; rfl)

theorem statusE (e : pipe.End) :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipeE e = ok (some infoE) := by
  cases e <;> simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status,
    pipe.Pipe.aborted, pipeE, pipe.Pipe.info, pipe.incoming, pipe.outgoing, Array.index_usize, ringE,
    lift, infoE, cast_empty_length]

theorem stream_command_fresh {s : E} (h : Fresh s) :
    Http1.give_below aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s =
      ok (none, s) := by
  simp [Http1.give_below, rules.Http1.give_down, h.front, core.option.Option.take]
  rw [← h.front]

theorem pull_fresh {s : E} (h : Fresh s) :
    Http1.give_above aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s =
      ok (none, s) := by
  simp [Http1.give_above, fictionet_core.queue.Queue.pop, h.user]

abbrev inPl := Streams.Pipe.inPlace 4#usize
abbrev cls := Streams.Pipe.calls 4#usize
abbrev ending := pipe.Status.Insts.Fictionet_interface_streamsOverEnding

theorem len_sE : sE.len = 0#usize := UScalar.eq_of_val_eq (by rfl)

theorem cutE (e : pipe.End) : over.Over.cut aRU cBU inPl mkU (overAt e) pipeE () = ok (none, ()) := by
  unfold over.Over.cut
  simp [overAt, readableE, len_sE, lit_add_0_0]

theorem pieceE (e : pipe.End) :
    over.Over.piece aRU cBU inPl cls mkU (overAt e) pipeE () 0#u64 = ok (none, pipeE, ()) := by
  unfold over.Over.piece
  simp only [cutE, bind_ok, uncurry_apply_pair]

theorem endE (e : pipe.End) :
    over.Over.end aRU cBU inPl ending (overAt e) pipeE = ok (none, overAt e) := by
  unfold over.Over.end
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended, infoE]

theorem reportE (e : pipe.End) :
    over.Over.report aRU cBU inPl ending (overAt e) pipeE = ok (none, overAt e) := by
  unfold over.Over.report over.Over.report_finish
  simp [overAt, statusE, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.queued, infoE]

theorem upE (e : pipe.End) :
    over.Over.up aRU cBU inPl cls ending mkU (overAt e) pipeE () 0#u64 =
      ok (none, overAt e, pipeE, ()) := by
  unfold over.Over.up
  simp only [pieceE, endE, reportE, bind_ok, uncurry_apply_pair]

theorem downE {s : E} (h : Fresh s) (e : pipe.End) :
    over.Over.down aRU cBU inPl cls
        (Http1EngineOverPipe.streamCommands aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock)
        (overAt e) pipeE 0#u64 s = ok (overAt e, pipeE, s) := by
  simp only [over.Over.down]
  rw [over.Over.down_loop.eq_1]
  simp [overAt, over.Over.next_command, Http1EngineOverPipe.streamCommands, stream_command_fresh h]
  rw [over.Over.down_loop.eq_1]
  simp

end Http1OverPipeAcceptance

open Http1OverPipeAcceptance

#rfc_acceptance Http1EngineOverPipe.http1_over_pipe
  (witness :=
    let ⟨sA, hA, fA⟩ := client_fresh
    let ⟨sB, hB, fB⟩ := server_fresh
    ⟨Unit, Unit, Unit, NoClock, Unit, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize, 4#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      fun _ => 0#u64, fun _ => cfg, isServer, fun _ => (), fun _ => (), fun _ => 64#usize, mkU, mkU_law,
      5, fun _ => pipeE, fun _ e => overAt e,
      fun _ e => match e with | .A => sA | .B => sB,
      fun _ => (), fun i => if i < 2 then .A else .B,
      fun i => if i = 4 then 4 else if i = 1 ∨ i = 3 then 1 else 0,
      fun _ => 0#u64, fun _ => none, fun _ => .Close, fun _ => false, fun _ => none,
      fun _ => false, fun _ _ => none, pipeE_new, fun e => over_new e,
      (fun e => match e with | .A => hA | .B => hB), fun _ => rfl,
      fun i hi => by
        match i, hi with
        | 0, _ => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, upE .A, rfl, rfl⟩
        | 1, _ => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, downE fA .A, rfl, rfl⟩
        | 2, _ => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, upE .B, rfl, rfl⟩
        | 3, _ => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, downE fB .B, rfl, rfl⟩
        | 4, _ => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, pull_fresh fB, rfl, rfl, rfl, rfl⟩,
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
      (fun _ => 0#u64) (fun _ => cfg) isServer (fun _ => ()) (fun _ => ()) (fun _ => 64#usize) mkU mkU_law 0
      (fun _ => pipeE) (fun _ e => overAt e) (fun _ e => match e with | .A => sA | .B => s0)
      (fun _ => ()) (fun _ => .A) (fun _ => 0) (fun _ => 0#u64) (fun _ => none)
      (fun _ => .Close) (fun _ => false) (fun _ => none) (fun _ => false) (fun _ _ => none) pipeE_new (fun e => over_new e)
      (fun e => match e with | .A => hA | .B => hnew) (fun _ => rfl)
      (fun i hi => absurd hi (Nat.not_lt_zero i))).1 .B 2
      (fun i => if i = 0 then s0 else if i = 1 then (mutStep s0).2 else (mutStep (mutStep s0).2).2)
      (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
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
  (pin := 11226547424689988348)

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

namespace Http1EngineRunsAcceptance

open Http1EngineAcceptance Http1OverPipeAcceptance

/-- A server `command` mutant that silently accepts commands without refusing them. -/
def mutServerCommand {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (_cmd : Command B H) :
    Result (Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok s

/-- A client `advance` step that delivers an unsolicited 200 response head on an empty queue. -/
def mutClientStep {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Bool × Http1 B H K C HEAD LINES PENDING USER WIRE :=
  (true, { s with
    user := ⟨s.user.slots.set 0#usize (some (Event.ResponseHead 0#u64 200#u16 200#u16)),
      0#usize, 1#usize⟩ })

/-- A client `advance` mutant that emits an unsolicited 200 response head. -/
def mutClientAdvance {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (_aR : core.convert.AsRef B (Slice U8)) (_aM : core.convert.AsMut B (Slice U8))
    (_cB : core.clone.Clone B) (_hH : fields.Head H)
    (_kK : fictionet_proto_http1.http1.send.Knowledge K) (_cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Result (Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :=
  ok (mutClientStep s)

theorem strictServer_serverChoices : Http1Spec.Ref.StrictServer Http1Spec.Ref.serverChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem strictClient_clientChoices : Http1Spec.Ref.StrictClient Http1Spec.Ref.clientChoices :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem server_new_with_buffers {B : Type}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (head : fields.Head Unit) :
    ∃ s0 : Http1 B Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aR aM clone head kKU
        NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s0) ∧
      rules.Http1.takes_command aR aM clone head kKU NoClock.Insts.Fictionet_engine_http1Clock s0 = ok true ∧
      s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire B) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event B) 6#usize
  unfold Http1.new
  rw [fits_with_buffers]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  refine ⟨_, rfl, ?_, by simp⟩
  unfold rules.Http1.takes_command rules.Http1.command_room rules.Http1.room
  simp [cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.RULE_EVENTS,
    fictionet_core.queue.Queue.impl.len, connection.Rules.full,
    usize_add_eq 4#usize 2#usize 6#usize (by simp),
    usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp),
    usize_sub_eq 128#usize 0#usize 128#usize (by simp) (by simp)]

theorem server_new_cmd_ok :
    ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s0) ∧
      rules.Http1.takes_command aRU aMU cBU hHU kKU NoClock.Insts.Fictionet_engine_http1Clock s0 = ok true ∧
      s0.user.len.val = 0 :=
  server_new_with_buffers aRU aMU cBU hHU

private abbrev trailerCommand : Command (Slice U8) Unit :=
  .FinishWith () (Slice.new U8)

private def trailerRetryBytes : Slice U8 :=
  Slice.from [0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

private theorem trailer_preflight
    {s : Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize}
    (live : s.connection.live = true) (bytes : Slice U8) :
    rules.Http1.short_room sliceRef sliceMut sliceClone hHU kKU
      NoClock.Insts.Fictionet_engine_http1Clock s (.FinishWith () bytes) =
      ok (if bytes.len < 5#usize then some 5#usize else none) := by
  have fieldsRoom : rules.fields_room hHU () 270#usize = ok (some 2#usize) := by
    simp only [rules.fields_room, hHU, bind_ok, lift]
    rw [rules.fields_room_loop.eq_1]
    rfl
  have chunkWidth : (Array.to_slice (Array.make 3#usize [48#u8, 13#u8, 10#u8])).len =
      3#usize := rfl
  obtain ⟨count, added, sum⟩ := CodecMeaning.checked_add_ok 3#usize 2#usize (by scalar_tac)
  have countEq : count = 5#usize := UScalar.eq_of_val_eq sum
  subst count
  simp only [rules.Http1.short_room, live, fieldsRoom, lift, bind_ok, sliceRef, chunkWidth, added,
    ↓reduceIte]
  split <;> rfl

/-- No octets fit in the caller's empty buffer, so the upper port returns the command with its size. -/
theorem intake_upper_room_witness :
    ∃ s : Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
        s 1#u64 trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) := by
  obtain ⟨s, newCall, room, _⟩ := server_new_with_buffers sliceRef sliceMut sliceClone hHU
  refine ⟨s, newCall, ?_⟩
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone hHU kKU
    NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg true () () (some s)).1 newCall
  cases created with
  | unfit _ impossible | noDecoder _ _ impossible => cases impossible
  | created _ _ _ _ _ _ _ _ _ _ _ _ _ root same fields =>
    have chosen := Option.some.inj same
    subst root
    have short : rules.Http1.short_room sliceRef sliceMut sliceClone hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock s trailerCommand = ok (some 5#usize) := by
      rw [trailer_preflight fields.live_eq, ite_eq_left (by decide : (Slice.new U8).len < 5#usize)]
    unfold Http1.take_above
    rw [rules.Http1.room_above, room]
    simp only [bind_ok, ↓reduceIte, short]

private def RetryCallbacks (bytes : Slice U8) : Prop :=
  let returns := fun {A : Type} (call : Result A) => ∃ value, call = ok value
  sliceRef.as_ref bytes = ok bytes ∧ 5 ≤ bytes.length ∧
  returns (sliceMut.as_mut bytes) ∧
  (∀ b, returns (sliceRef.as_ref b)) ∧
  (∀ b, returns (sliceClone.clone b)) ∧
  (∀ head, returns (hHU.octets head) ∧ returns (hHU.fields head) ∧
    ∀ i, returns (hHU.field head i)) ∧
  (∀ clock time, returns (NoClock.Insts.Fictionet_engine_http1Clock.date clock time)) ∧
  (∀ knowledge,
    (∀ fieldName, returns (kKU.list_based knowledge fieldName) ∧
      returns (kKU.connection_specific knowledge fieldName) ∧
      returns (kKU.end_to_end knowledge fieldName) ∧
      returns (kKU.trailer_allowed knowledge fieldName)) ∧
    (∀ fieldName value, returns (kKU.sensitive_field knowledge fieldName value)) ∧
    (∀ proto, returns (kKU.other_default_port knowledge proto) ∧
      returns (kKU.honors_request knowledge proto)) ∧
    (∀ below above, returns (kKU.layer_below knowledge below above)) ∧
    (∀ actual offered, returns (kKU.prefers knowledge actual offered)))

private theorem retry_callbacks : RetryCallbacks trailerRetryBytes := by
  refine ⟨rfl, by simp [trailerRetryBytes], ⟨(trailerRetryBytes, id), rfl⟩,
    (fun b => ⟨b, rfl⟩), (fun b => ⟨b, rfl⟩), ?_, ?_, ?_⟩
  · exact fun _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · exact fun _ _ => ⟨_, rfl⟩
  · intro _
    exact ⟨fun _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩,
      fun _ _ => ⟨_, rfl⟩, fun _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩,
      fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

/-- A five-octet replacement and the caller operations used by the room retry. -/
theorem intake_room_retry_callbacks : ∃ bytes, RetryCallbacks bytes :=
  ⟨trailerRetryBytes, retry_callbacks⟩

private abbrev RetryEngine :=
  Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

private theorem fresh_finish_commands (head : fields.Head Unit) :
    ∃ s after : RetryEngine,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone head kKU
        fixtureClock 0#u64 cfg true () () = ok (some s) ∧
      rules.Http1.room_above sliceRef sliceMut sliceClone head kKU fixtureClock s = ok true ∧
      rules.Http1.time sliceRef sliceMut sliceClone head kKU fixtureClock s 0#u64 = ok s ∧
      s.connection.live = true ∧ s.segment = none ∧
      rules.Http1.command sliceRef sliceMut sliceClone head kKU fixtureClock s .Finish = ok after ∧
      (∀ bytes, rules.Http1.command sliceRef sliceMut sliceClone head kKU fixtureClock s
        (.FinishWith () bytes) = ok after) ∧
      after = { s with user := after.user } ∧ after.user.len.val = 1 := by
  obtain ⟨s, newCall, room, _⟩ := server_new_with_buffers sliceRef sliceMut sliceClone head
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone head kKU
    fixtureClock 0#u64 cfg true () () (some s)).1 newCall
  cases created with
  | unfit _ impossible | noDecoder _ _ impossible => cases impossible
  | created _ _ _ _ encoderCall _ _ _ _ _ _ _ userCall root same fields =>
    have chosen := Option.some.inj same
    subst root
    obtain ⟨_, encoderNew, _, _, idle, _⟩ :=
      Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
    have encoderIdle : s.encoder.state = .Idle := by
      rw [fields.encoder_eq, Library.ok_inj (encoderCall.symm.trans encoderNew)]
      exact idle
    obtain ⟨_, userNew, empty⟩ := QueueProofs.new_spec (Event (Slice U8)) 6#usize
    have emptyUser : QueueProofs.Holds s.user [] := by
      rw [fields.user_eq, Library.ok_inj (userCall.symm.trans userNew)]
      exact empty
    let ev : Event (Slice U8) := .Refused .Invalid
    obtain ⟨result, user, pushed, taken | full⟩ := QueueProofs.push_spec s.user [] emptyUser ev
    · obtain ⟨_, rfl, userHeld⟩ := taken
      let after := { s with user := user }
      have emitted : rules.Http1.emit sliceRef sliceMut sliceClone head kKU fixtureClock s ev =
          ok after := by
        have add : s.user_octets + 0#usize = ok s.user_octets :=
          usize_add_eq _ _ _ (by simp)
        exact (Http1EngineRuns.emit_iff sliceRef sliceMut sliceClone head kKU
          fixtureClock s after ev).2
          (.unparked 0#usize rfl user pushed s.user_octets add rfl rfl)
      have cancelled : fictionet_proto_http1.http1.encoder.Encoder.cancel_pending kKU s.encoder =
          ok s.encoder := by
        simp only [Http1Bridge.Encoder.cancel_pending_spec, encoderIdle]
      have ready : { s with write := .Ready, encoder := s.encoder } = s := by
        rw [← fields.write_eq]
      refine ⟨s, after, newCall, room, ?_, fields.live_eq, fields.segment_eq, ?_, ?_, rfl,
        userHeld.1⟩
      · simp [rules.Http1.time, fields.now_eq]
      · simp only [rules.Http1.command, fields.live_eq, ↓reduceIte, rules.Http1.send_end,
          fields.write_eq, bind_ok, uncurry_apply_pair, Bool.false_eq_true, cancelled]
        rw [ready]
        exact emitted
      · intro bytes
        simp only [rules.Http1.command, fields.live_eq, ↓reduceIte, rules.Http1.send_end,
          fields.write_eq, bind_ok, uncurry_apply_pair, Bool.false_eq_true, cancelled]
        rw [ready]
        exact emitted
    · exact (False.elim (by have := full.1; simp at this))

/-- The replacement reaches the command handler and its application refusal. -/
theorem intake_room_retry_run :
    ∃ s after : RetryEngine,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
        fixtureClock 0#u64 cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s 0#u64 trailerCommand =
        ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s 0#u64
        (.FinishWith () trailerRetryBytes) = ok (.Ok (), after) ∧
      after = { s with user := after.user } ∧ after.user.len.val = 1 ∧ after.segment = none := by
  obtain ⟨s, after, newCall, room, time, live, slot, _, finish, same, held⟩ :=
    fresh_finish_commands hHU
  have enough : ¬ trailerRetryBytes.len < 5#usize := by decide
  have tooShort : (Slice.new U8).len < 5#usize := by decide
  refine ⟨s, after, newCall, ?_, ?_, same, held, ?_⟩
  · simp only [Http1.take_above, room, bind_ok, ↓reduceIte, trailer_preflight live, tooShort]
  · simp only [Http1.take_above, room, bind_ok, ↓reduceIte, trailer_preflight live, enough,
      time, finish]
  · rw [same, slot]

/-- A queue head past the last slot makes the retry fail even with enough room. -/
theorem malformed_queue_retry_counterexample :
    ∃ s : RetryEngine, s.user.head = 7#usize ∧ s.user.len = 0#usize ∧
      RetryCallbacks trailerRetryBytes ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s 0#u64 trailerCommand =
        ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s 0#u64
        (.FinishWith () trailerRetryBytes) = fail .integerOverflow := by
  obtain ⟨seed, _, _, _, _, _, _, _⟩ := intake_room_retry_run
  let s : RetryEngine := { seed with
    config := cfg
    connection := { seed.connection with live := true }
    write := .Ready
    server := true
    user := { seed.user with head := 7#usize, len := 0#usize }
    wire := { seed.wire with len := 0#usize }
    wire_octets := 0#usize
    encoder := { seed.encoder with state := .Idle }
    now := 0#u64 }
  have allowed : rules.Http1.room_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s =
      ok true := by
    simp [rules.Http1.room_above, rules.Http1.takes_command, rules.Http1.command_room,
      rules.Http1.room, s, cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.RULE_EVENTS,
      fictionet_core.queue.Queue.impl.len, connection.Rules.full,
      usize_add_eq 4#usize 2#usize 6#usize (by simp),
      usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp),
      usize_sub_eq 128#usize 0#usize 128#usize (by simp) (by simp)]
  have preflight := trailer_preflight (s := s) rfl
  have short : (Slice.new U8).len < 5#usize := by decide
  have enough : ¬ trailerRetryBytes.len < 5#usize := by decide
  have tick : rules.Http1.time sliceRef sliceMut sliceClone hHU kKU fixtureClock s 0#u64 =
      ok s := by simp [rules.Http1.time, s]
  have idle : fictionet_proto_http1.http1.encoder.Encoder.cancel_pending kKU s.encoder =
      ok s.encoder := by simp [Http1Bridge.Encoder.cancel_pending_spec, s]
  have size : (6#usize : Usize) - 7#usize = fail .integerOverflow := by
    change UScalar.sub 6#usize 7#usize = _
    simp [UScalar.sub]
  have pushed : fictionet_core.queue.Queue.push s.user (.Refused .Invalid) =
      fail .integerOverflow := by
    unfold fictionet_core.queue.Queue.push
    have empty : s.user.len = 0#usize := rfl
    have past : s.user.head = 7#usize := rfl
    simp [empty, past, size]
  refine ⟨s, rfl, rfl, retry_callbacks, ?_, ?_⟩
  · simp only [trailerCommand, Http1.take_above, allowed, bind_ok, ↓reduceIte, preflight, short]
  · simp only [Http1.take_above, allowed, bind_ok, ↓reduceIte, preflight, enough, tick]
    have live : s.connection.live = true := rfl
    have ready : s.write = .Ready := rfl
    simp [rules.Http1.command, rules.Http1.send_end, rules.Http1.emit, live, ready, idle, pushed]

private abbrev RetryIntake :=
  RetryEngine → fictionet_core.Time → Command (Slice U8) Unit →
    Result (core.result.Result Unit (CommandRefused (Slice U8) Unit) × RetryEngine)

private theorem retry_refusal_turn (take : RetryIntake) (s : RetryEngine)
    (refused : take s 0#u64 trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s)) :
    ∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
      fixtureClock take (fun _ => some s) i := by
  intro _ _
  apply Exists.intro (ok s)
  refine And.intro ?_ rfl
  refine Or.inr (Or.inl ?_)
  apply Exists.intro 0#u64
  apply Exists.intro trailerCommand
  simp [refused]

/-- The public run includes a refusal, and the retry returns without asking for room. -/
theorem reached_room_retry_witness :
    ∃ (states : Nat → Option RetryEngine) (s : RetryEngine),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
        fixtureClock 0#u64 cfg true () () = ok (some s) ∧ states 0 = some s ∧
      (∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
        fixtureClock (Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock) states i) ∧
      states 1 = some s ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s 0#u64 trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1EnginePorts.commandBuffer trailerCommand =
        some (Slice.new U8, fun bytes => .FinishWith () bytes) ∧
      RetryCallbacks trailerRetryBytes ∧
      ∃ answer after,
        Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock
          s 0#u64 (.FinishWith () trailerRetryBytes) = ok (answer, after) ∧
        ∀ rejected needed, answer ≠ .Err (.Room rejected needed) := by
  have run := intake_room_retry_run
  revert run
  simp only [forall_exists_index, and_imp]
  intro s after made refused taken _ _ _
  apply Exists.intro (fun _ => some s)
  apply Exists.intro s
  simp only [made, refused, retry_callbacks, true_and, Http1EnginePorts.commandBuffer,
    trailerCommand, eq_self]
  refine And.intro (retry_refusal_turn _ s refused) ?_
  apply Exists.intro (.Ok ())
  exact ⟨after, taken, fun _ _ impossible => by cases impossible⟩

/-- A mutant that changes a successful trailer command into a repeated room refusal. -/
def mutRepeatRoom {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time)
    (command : Command B H) : Result (core.result.Result Unit (CommandRefused B H) ×
        Http1 B H K C HEAD LINES PENDING USER WIRE) := do
  let (answer, after) ← Http1.take_above aR aM cB hH kK cC s now command
  match command, answer with
  | .FinishWith _ _, .Ok () => ok (.Err (.Room command 5#usize), s)
  | _, _ => ok (answer, after)

/-- The wrong intake reaches the same state and asks for room again on retry. -/
theorem reached_room_retry_mutant_run :
    ∃ (states : Nat → Option RetryEngine) (s : RetryEngine),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
        fixtureClock 0#u64 cfg true () () = ok (some s) ∧ states 0 = some s ∧
      (∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
        fixtureClock (mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock) states i) ∧
      (∀ i, states i = some s) ∧
      mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s 0#u64 trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1EnginePorts.commandBuffer trailerCommand =
        some (Slice.new U8, fun bytes => .FinishWith () bytes) ∧
      RetryCallbacks trailerRetryBytes ∧
      mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s 0#u64 (.FinishWith () trailerRetryBytes) =
          ok (.Err (.Room (.FinishWith () trailerRetryBytes) 5#usize), s) ∧
      ¬ ∃ answer after,
        mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
            s 0#u64 (.FinishWith () trailerRetryBytes) = ok (answer, after) ∧
          ∀ rejected needed, answer ≠ .Err (.Room rejected needed) := by
  have run := intake_room_retry_run
  revert run
  simp only [forall_exists_index, and_imp]
  intro s after made refused taken _ _ _
  have same : mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
      s 0#u64 trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) := by
    simp [mutRepeatRoom, refused]
  have repeated : mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
      s 0#u64 (.FinishWith () trailerRetryBytes) =
        ok (.Err (.Room (.FinishWith () trailerRetryBytes) 5#usize), s) := by
    simp [mutRepeatRoom, taken]
  apply Exists.intro (fun _ => some s)
  apply Exists.intro s
  simp only [made, same, repeated, retry_callbacks, true_and, Http1EnginePorts.commandBuffer,
    trailerCommand, eq_self, implies_true]
  refine And.intro (retry_refusal_turn _ s same) ?_
  rintro ⟨answer, result, run, noRoom⟩
  have answered := (Prod.mk.inj (Library.ok_inj run.symm)).1
  exact noRoom _ _ answered

/-- The intake that repeats a room refusal fails the engine's retry statement. -/
theorem intake_room_retry_mutant_refuted :
    ¬ Http1EnginePorts.IntakeRoomRetryReturns (HEAD := 1024#usize) (LINES := 270#usize)
      (PENDING := 1#usize) (USER := 6#usize) (WIRE := 6#usize)
      sliceRef sliceMut sliceClone hHU kKU fixtureClock
      (mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock) := by
  intro claim
  have run := reached_room_retry_mutant_run
  revert run
  simp only [forall_exists_index, and_imp]
  intro states s made start turns same refused buffer callbacks _ failed
  have reached : Http1EnginePorts.RetryReachedWith sliceRef sliceMut sliceClone hHU kKU fixtureClock
      (mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock) s := by
    apply Exists.intro states
    apply Exists.intro 1
    apply Exists.intro 0#u64
    apply Exists.intro cfg
    apply Exists.intro true
    apply Exists.intro ()
    apply Exists.intro ()
    apply Exists.intro s
    exact ⟨made, start, turns, same 1⟩
  obtain ⟨old, replace, found, retry⟩ := claim s s 0#u64 trailerCommand trailerCommand 5#usize
    reached refused
  rw [buffer] at found
  cases Option.some.inj found
  unfold RetryCallbacks at callbacks
  revert callbacks
  simp only [and_imp]
  intro read enough writable refs clones heads clock knows
  exact failed (retry trailerRetryBytes trailerRetryBytes read enough refs writable clones
    heads clock knows)

/-- The queued application event blocks reading, leaving a new segment in the sole receive slot. -/
private theorem paused_receiver_data (head : fields.Head Unit) {s primed : RetryEngine}
    (newCall : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone
      hHU kKU fixtureClock 0#u64 cfg true () () = ok (some s))
    (same : primed = { s with user := primed.user }) (heldEvent : primed.user.len.val = 1)
    (data : fictionet_core.byte_stream.octets.Octets (Slice U8)) {len backing : Usize}
    (dataLen : fictionet_core.byte_stream.octets.Octets.len sliceRef data = ok len)
    (dataBacking : fictionet_core.byte_stream.octets.Octets.backing_len sliceRef data = ok backing)
    (segmentFits : len ≤ cfg.stream_segment) (backingFits : backing ≤ cfg.stream_backing) :
    ∃ blocked : RetryEngine, blocked.segment = some ⟨data, 0#usize⟩ ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock primed 0#u64 (.Data data) =
        ok (.Ok (), blocked) ∧
      ∀ event, Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock blocked 0#u64 event =
        ok (.Err event, blocked) := by
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone head kKU fixtureClock
    0#u64 cfg true () () (some s)).1 newCall
  cases created with
  | unfit _ impossible | noDecoder _ _ impossible => cases impossible
  | created _ _ _ _ _ _ rulesNew _ _ _ wireNew _ _ root sameNew fields =>
    have chosen := Option.some.inj sameNew
    subst root
    let blocked := { primed with segment := some ⟨data, 0#usize⟩ }
    have userLen : blocked.user.len = 1#usize := UScalar.eq_of_val_eq heldEvent
    obtain ⟨_, wireMade, wireEmpty⟩ := QueueProofs.new_spec (Wire (Slice U8)) 6#usize
    have wireLen : blocked.wire.len = 0#usize := by
      change primed.wire.len = 0#usize
      rw [same, fields.wire_eq, Library.ok_inj (wireNew.symm.trans wireMade)]
      exact UScalar.eq_of_val_eq wireEmpty.1
    have rulesSame : blocked.rules = s.rules := by
      change primed.rules = s.rules
      rw [same]
    have rulesEmpty := Http1EngineRules.rules_new_post rulesNew
    have pending : blocked.rules.pending = 0#usize := by
      rw [rulesSame, fields.rules_eq]
      exact rulesEmpty.pending
    have owed : connection.Rules.owed blocked.rules = ok .Idle :=
      (Http1EngineRules.owed_iff blocked.rules .Idle).2 (.idleEmpty pending rfl)
    have parked : blocked.parked = 0#usize := by
      change primed.parked = 0#usize
      rw [same, fields.parked_eq]
    have roomNo : rules.Http1.room sliceRef sliceMut sliceClone head kKU fixtureClock
        blocked (Http1EngineRuns.readRoomEvents 2#usize) rules.READ_WRITES = ok false := by
      apply (Http1EngineRuns.room_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
      refine .userShort (by rw [userLen]; decide) (by rw [wireLen]; decide) 5#usize
        (by rw [userLen]; exact usize_sub_eq _ _ _ (by simp) (by simp)) ?_ rfl
      rw [Http1EngineRuns.readRoomEvents, rules.HEAD_EVENTS]
      decide
    have readRoom : rules.Http1.read_room sliceRef sliceMut sliceClone head kKU fixtureClock blocked =
        ok false :=
      (Http1EngineRuns.read_room_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
        (.checked parked 2#usize (by rw [pending]; exact usize_add_eq _ _ _ (by simp)) roomNo)
    have ownRoom : rules.Http1.room sliceRef sliceMut sliceClone head kKU fixtureClock
        blocked rules.RULE_EVENTS rules.RULE_WRITES = ok true :=
      (Http1EngineRuns.room_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
        (.checked (by rw [userLen]; decide) (by rw [wireLen]; decide) 5#usize
          (by rw [userLen]; exact usize_sub_eq _ _ _ (by simp) (by simp))
          (by rw [rules.RULE_EVENTS]; decide) 6#usize
          (by rw [wireLen]; exact usize_sub_eq _ _ _ (by simp) (by simp))
          (by rw [rules.RULE_WRITES]; decide))
    have readHead : blocked.read = .Head := by
      change primed.read = .Head
      rw [same, fields.read_eq]
    have ready : blocked.write = .Ready := by
      change primed.write = .Ready
      rw [same, fields.write_eq]
    have peer : blocked.connection.peer_ended = false := by
      change primed.connection.peer_ended = false
      rw [same, fields.peer_ended_eq]
    have noTimeout : rules.Http1.timed_out sliceRef sliceMut sliceClone head kKU fixtureClock
        blocked = ok false := by
      apply Http1EngineRuns.timed_out_none
      change primed.config.idle_timeout = none
      rw [same, fields.config_eq]
      rfl
    have noOwn : rules.Http1.own_work sliceRef sliceMut sliceClone head kKU fixtureClock blocked =
        ok none := by
      apply (Http1EngineRuns.own_work_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
      refine .timeoutChecked ownRoom ?_ (fun _ _ => Or.inr ⟨owed, ?_⟩) false noTimeout rfl
      · simp [Http1EngineRuns.writeTickDue, ready]
      · simp [peer, readHead, Http1EngineRuns.readIsDiscard]
    have live : blocked.connection.live = true := by
      change primed.connection.live = true
      rw [same, fields.live_eq]
    have below : blocked.below = .Open := by
      change primed.below = .Open
      rw [same, fields.below_eq]
    have idle : rules.Http1.advance sliceRef sliceMut sliceClone head kKU fixtureClock blocked =
        ok (false, blocked) := by
      apply (Http1EngineRuns.advance_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
      refine .received live (by rw [below]; intro impossible; cases impossible) blocked ?_ ?_
      · exact (Http1EngineRuns.drive_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
          (.none rfl rfl noOwn)
      · apply (Http1EngineRuns.receive_iff sliceRef sliceMut sliceClone head kKU fixtureClock ..).2
        exact .notReadable (by simp [rules.Http1.readable, readRoom]) rfl
    have settle : Http1.settle sliceRef sliceMut sliceClone head kKU fixtureClock blocked =
        ok (false, blocked) := by
      rw [Http1EngineLengthBody.settle_eq, Http1.settle_loop.eq_1]
      simp [idle]
    have clocked : rules.Http1.time sliceRef sliceMut sliceClone head kKU fixtureClock primed 0#u64 =
        ok primed := by
      have atZero : primed.now = 0#u64 := by rw [same, fields.now_eq]
      simp [rules.Http1.time, atZero]
    have primedSlot : primed.segment = none := by rw [same, fields.segment_eq]
    have notHanded : primed.handed = false := by rw [same, fields.handed_eq]
    have configRead : primed.config = cfg := by rw [same, fields.config_eq]
    have received : rules.Http1.receive_stream sliceRef sliceMut sliceClone head kKU fixtureClock primed
        (.Data data) = ok blocked := by
      simpa [rules.Http1.receive_stream, primedSlot, configRead, dataLen, dataBacking, blocked]
        using And.intro segmentFits backingFits
    refine ⟨blocked, rfl, ?_, ?_⟩
    · simp [Http1.take_below, Http1EngineRuns.room_below_eq, primedSlot, notHanded,
        clocked, received, settle]
    · intro event
      simp [Http1.take_below, Http1EngineRuns.room_below_eq, blocked]

open fictionet_interface_streams

/-- After a public application command fills the event budget, the first pipe fragment is held. -/
theorem pipe_data_intake (head : fields.Head Unit) :
    ∃ s primed blocked : RetryEngine,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone head kKU
        fixtureClock 0#u64 cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock s 0#u64 .Finish =
        ok (.Ok (), primed) ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock primed 0#u64
        (.Data Streams.Over.Example.o₁) = ok (.Ok (), blocked) ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock blocked 0#u64
        (.Data Streams.Over.Example.o₁) = ok (.Err (.Data Streams.Over.Example.o₁), blocked) ∧
      s.segment = none ∧ blocked.segment = some ⟨Streams.Over.Example.o₁, 0#usize⟩ := by
  obtain ⟨s, primed, created, room, time, live, slot, finish, _, same, held⟩ :=
    fresh_finish_commands head
  have priming : Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock s 0#u64
      .Finish = ok (.Ok (), primed) := by
    simp only [Http1.take_above, room, bind_ok, ↓reduceIte, rules.Http1.short_room, live, time, finish]
  have length : fictionet_core.byte_stream.octets.Octets.len sliceRef Streams.Over.Example.o₁ =
      ok 1#usize := by
    simp only [fictionet_core.byte_stream.octets.Octets.len, Streams.Over.Example.o₁,
      fictionet_core.piece.Piece.len, Result.ok.injEq]
    exact UScalar.eq_of_val_eq (by simp [Streams.Over.sat_sub_val])
  have backing : fictionet_core.byte_stream.octets.Octets.backing_len sliceRef
      Streams.Over.Example.o₁ = ok 1#usize := by
    simp [fictionet_core.byte_stream.octets.Octets.backing_len, Streams.Over.Example.o₁,
      fictionet_core.piece.Piece.buffer, sliceRef, Streams.Over.Example.len_sG]
  obtain ⟨blocked, occupied, first, refused⟩ := paused_receiver_data head created same held
    Streams.Over.Example.o₁ length backing (by simp [cfg]) (by simp [cfg])
  exact ⟨s, primed, blocked, created, priming, first, refused _, slot, occupied⟩


/-- The two refusals in the pipe run leave the receiver's logical step index fixed. -/
theorem pipe_retried_refusal
    (head : fields.Head Unit) (request : Command (Slice U8) Unit)
    {client sending sent : RetryEngine} {out : EngineHttp1PipeExample.Octets} {bytes : Slice U8}
    (clientNew : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone
      head kKU fixtureClock 0#u64 cfg false () () = ok (some client))
    (accepted : Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock
      client 0#u64 request = ok (.Ok (), sending))
    (offered : Http1.give_below sliceRef sliceMut sliceClone head kKU fixtureClock sending =
      ok (some (.Write out), sent))
    (read : fictionet_core.byte_stream.octets.Octets.bytes sliceRef out = ok bytes)
    (long : 3 ≤ bytes.length) (prefixBytes : bytes.val.take 2 = [71#u8, 71#u8]) :
    ∃ ix : pipe.End → Nat → Nat, ix .B 0 = 0 ∧
      0 < ix .B 5 ∧ ix .B 6 = ix .B 5 ∧ ix .B 7 = ix .B 6 := by
  obtain ⟨server, primed, blocked, serverNew, prime, intake, refused, empty, occupied⟩ :=
    pipe_data_intake head
  let cmd : core.ops.function.FnMut RetryEngine Unit
      (Option (fictionet_interface_byte_stream.Command (Slice U8))) :=
    Http1EngineOverPipe.streamCommands sliceRef sliceMut sliceClone head kKU fixtureClock
  have downFirst := EngineHttp1PipeExample.down_initial cmd sending sent out bytes offered read long
    prefixBytes
  have downNext := EngineHttp1PipeExample.down_resume cmd sent out bytes read long prefixBytes
  let event : fictionet_interface_byte_stream.Event (Slice U8) := .Data Streams.Over.Example.o₁
  let pp (i : Nat) := if i < 3 then EngineHttp1PipeExample.initial
    else if i = 3 ∨ i = 5 then Streams.Over.Example.pipe₀ else Streams.Over.Example.pipe₁
  let ov (i : Nat) : pipe.End → over.Over pipe.End (Slice U8)
    | .A => if i < 3 then EngineHttp1PipeExample.sender
      else EngineHttp1PipeExample.heldWrite out (if i < 5 then 1#usize else 2#usize)
    | .B => Streams.Over.Example.over₀
  let eng (i : Nat) : pipe.End → RetryEngine
    | .A => if i = 0 then client else if i < 3 then sending else sent
    | .B => if i < 2 then server else if i < 4 then primed else blocked
  let who (i : Nat) : pipe.End := if i = 0 ∨ i = 2 ∨ i = 4 then .A else .B
  let act (i : Nat) : Nat := if i < 2 then 2 else if i = 2 ∨ i = 4 then 1 else 0
  let fed (i : Nat) := if i = 3 ∨ i = 5 ∨ i = 6 then some event else none
  let command (i : Nat) := if i = 0 then request else .Finish
  let retry (i : Nat) := decide (i = 6)
  let pending (i : Nat) : pipe.End → Option (fictionet_interface_byte_stream.Event (Slice U8))
    | .A => none
    | .B => if 6 ≤ i then some event else none
  have untouched (i : Nat) (within : i < 7) (other : pipe.End) (different : other ≠ who i) :
      ov (i + 1) other = ov i other ∧ eng (i + 1) other = eng i other ∧
        pending (i + 1) other = pending i other := by
    have turn : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases turn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases other <;> first | contradiction | exact ⟨rfl, rfl, rfl⟩
  have joint := Http1EngineOverPipe.http1_over_pipe sliceRef sliceMut sliceClone head kKU fixtureClock
    (fun _ => 0#u64) (fun _ => cfg) Http1OverPipeAcceptance.isServer (fun _ => ()) (fun _ => ()) (fun _ => 4#usize)
    Streams.Over.Example.world Streams.Over.Example.makeLaw 7 pp ov eng (fun _ => ())
    who act (fun _ => 0#u64) fed command (fun _ => false) (fun _ => none) retry pending
    EngineHttp1PipeExample.initial_new
    (fun e => by cases e <;> rfl)
    (fun e => by
      cases e
      · exact clientNew
      · exact serverNew)
    (fun e => by cases e <;> rfl)
    (fun i hi => by
      match i, hi with
      | 0, h => exact ⟨untouched 0 h, Or.inl accepted, rfl, rfl, rfl, rfl⟩
      | 1, h => exact ⟨untouched 1 h, Or.inl prime, rfl, rfl, rfl, rfl⟩
      | 2, h => exact ⟨untouched 2 h, downFirst, rfl, rfl⟩
      | 3, h => exact ⟨untouched 3 h, rfl, Streams.Over.Example.up₀, Or.inl ⟨intake, rfl⟩⟩
      | 4, h => exact ⟨untouched 4 h, downNext, rfl, rfl⟩
      | 5, h => exact ⟨untouched 5 h, rfl, Streams.Over.Example.up₀, Or.inr ⟨refused, rfl, rfl⟩⟩
      | 6, h => exact ⟨untouched 6 h, ⟨event, rfl, rfl, Or.inr ⟨refused, rfl, rfl⟩⟩, rfl, rfl, rfl⟩)
  obtain ⟨_, ix, st, _, _, _, _, _, _, _, aligned, _⟩ := joint.2
  obtain ⟨initial, start, _, _, reads, keeps, _⟩ := aligned .B
  have progress : 0 < ix .B 5 := by
    apply Nat.pos_of_ne_zero
    intro stopped
    have final : st .B 0 = blocked := stopped ▸ reads 5 (by decide)
    have sameSegment := congrArg (·.segment) (initial.symm.trans final)
    change server.segment = blocked.segment at sameSegment
    rw [empty, occupied] at sameSegment
    cases sameSegment
  exact ⟨ix, start, progress,
    keeps 5 (by decide) rfl (Or.inl ⟨Or.inr rfl, event, rfl, refused⟩),
    keeps 6 (by decide) rfl (Or.inl ⟨Or.inl rfl, event, rfl, refused⟩)⟩


/-- A freshly constructed client and server run the refusal and retry on a real one-octet pipe. -/
theorem intake_pipe_retry_witness :
    ∃ ix : pipe.End → Nat → Nat, ix .B 0 = 0 ∧
      0 < ix .B 5 ∧ ix .B 6 = ix .B 5 ∧ ix .B 7 = ix .B 6 := by
  obtain ⟨_, _, _, _, _, created, taken, given, readable, longer, starts⟩ :=
    Http1RequestFixture.actual_client_write
  exact pipe_retried_refusal Http1RequestFixture.headApi Http1RequestFixture.request
    created taken given readable longer starts

theorem client_new_ok :
    ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock 0#u64 cfg false () () = ok (some s0) ∧
      s0.user.head.val = 0 ∧ s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := client_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire Unit) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event Unit) 6#usize
  unfold Http1.new
  rw [fits_ok]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new]
  exact ⟨_, rfl, by simp, by simp⟩

theorem outstandingMethods_nil_of_no_send {pre : List Http1Spec.ClientEvent}
    (hno : ∀ m c, Http1Spec.ClientEvent.sendRequest m c ∉ pre) :
    Http1Spec.outstandingMethods pre = [] := by
  induction pre using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have hpre : Http1Spec.outstandingMethods l = [] :=
      ih (fun m c hm => hno m c (List.mem_append_left [e] hm))
    unfold Http1Spec.outstandingMethods
    rw [List.foldl_append]
    change (match e with
      | .sendRequest m _ => Http1Spec.outstandingMethods l ++ [m]
      | .recvResponse _ s _ _ _ =>
        if Http1Spec.isInformational s then Http1Spec.outstandingMethods l
        else (Http1Spec.outstandingMethods l).drop 1
      | _ => Http1Spec.outstandingMethods l) = []
    rw [hpre]
    cases e with
    | sendRequest m c => exact absurd (by simp) (hno m c)
    | recvResponse _ s _ _ _ => simp
    | recvUnsolicited | deliverUnsolicited | close => rfl

end Http1EngineRunsAcceptance

open Http1EngineRunsAcceptance

#rfc_acceptance Http1EngineRuns.http1_server_meets_rfc
  (witness :=
    let ⟨s0, hnew, fresh⟩ := server_fresh
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      Http1Spec.Ref.serverChoices, 0#u64, cfg, (), (),
      strictServer_serverChoices, rfl, rfl, rfl, by scalar_tac, by simp [cfg]; scalar_tac,
      s0, hnew, 1, fun _ => s0, fun _ => 4, fun _ => 0#u64, fun _ => .Closed,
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
        Http1Spec.Ref.serverChoices 0#u64 cfg () ()
        strictServer_serverChoices rfl rfl rfl (by scalar_tac) (by simp [cfg]; scalar_tac)
        s0 hnew) 1
        (fun _ => s0) (fun _ => 3) (fun _ => 0#u64) (fun _ => .Closed)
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
  (pin := 1467774015542823099)

#rfc_acceptance Http1EngineRuns.http1_client_meets_rfc
  (witness :=
    let ⟨s0, hnew, fresh⟩ := client_fresh
    ⟨Unit, Unit, Unit, NoClock, 1024#usize, 270#usize, 1#usize, 6#usize, 6#usize,
      aRU, aMU, cBU, hHU, kKU, NoClock.Insts.Fictionet_engine_http1Clock,
      Http1Spec.Ref.clientChoices, 0#u64, cfg, (), (),
      strictClient_clientChoices, rfl, rfl, by scalar_tac, by simp [cfg]; scalar_tac,
      s0, hnew, 1, fun _ => s0, fun _ => 4, fun _ => 0#u64, fun _ => .Closed,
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
        Http1Spec.Ref.clientChoices 0#u64 cfg () ()
        strictClient_clientChoices rfl rfl (by scalar_tac) (by simp [cfg]; scalar_tac)
        s0 hnew) 1
        (fun i => if i = 0 then s0 else (mutClientStep s0).2)
        (fun _ => 2) (fun _ => 0#u64) (fun _ => .Closed) (fun _ => .Close) (fun _ => true)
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
  (pin := 2219329299066727568)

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
Http1Engine.Top.PortIntake 17682286932565683896
Http1Engine.Top.RetryReturns 16314666326059702192
-/
#guard_msgs in
#statement_pin Http1EnginePorts.intake_room_retry_returns

import Millis
import EngineHttp1Acceptance.OverPipe
import EngineHttp1Acceptance.PipeExample
import EngineHttp1Acceptance.RequestExample
import Http1Engine.Top.RetryReturns
import Http1Engine.Effect.Http1.Advance
import Http1Engine.Effect.Http1.Emit
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Http1.RoomBelow
import Http1Engine.Effect.Rules.Owed

/-! Refusal and retry on the application port and over a one-octet pipe. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRunsAcceptance

open Http1EngineAcceptance Http1OverPipeAcceptance

private theorem server_new_with_buffers {B : Type}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (clone : core.clone.Clone B) (head : fields.Head Unit) :
    ∃ s0 : Http1 B Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aR aM clone head kKU
        NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () = ok (some s0) ∧
      rules.Http1.takes_command aR aM clone head kKU NoClock.Insts.Fictionet_engine_http1Clock s0 = ok true ∧
      s0.user.len.val = 0 := by
  obtain ⟨d, hd⟩ := server_ok
  obtain ⟨e, he, -⟩ := Http1Bridge.Encoder.new_spec (LINES := 270#usize) kKU () cfg.decoder.limits
  obtain ⟨t, ht⟩ := table_new_ok U64 (Exchange Unit) 1#usize
  obtain ⟨q, hq⟩ := queue_new_ok (Wire B) 6#usize
  obtain ⟨u, hu⟩ := queue_new_ok (Event B) 6#usize
  unfold Http1.new
  rw [fits_with_buffers]
  simp only [bind_ok, ↓reduceIte, hd, he, ht, hq, hu, connection.Rules.new,
    Machines.as_micros_eq]
  refine ⟨_, rfl, ?_, by simp⟩
  unfold rules.Http1.takes_command rules.Http1.command_room rules.Http1.room
  simp [cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.HEAD_EVENTS,
    fictionet_core.queue.Queue.impl.len, connection.Rules.full,
    usize_add_eq 4#usize 2#usize 6#usize (by simp),
    usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp),
    usize_sub_eq 128#usize 0#usize 128#usize (by simp) (by simp)]

theorem server_new_cmd_ok :
    ∃ s0 : Http1 Unit Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize aRU aMU cBU hHU kKU
        NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () = ok (some s0) ∧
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
        NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU NoClock.Insts.Fictionet_engine_http1Clock
        s ⟨1#u64⟩ trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) := by
  obtain ⟨s, newCall, room, _⟩ := server_new_with_buffers sliceRef sliceMut sliceClone hHU
  refine ⟨s, newCall, ?_⟩
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone hHU kKU
    NoClock.Insts.Fictionet_engine_http1Clock ⟨0#u64⟩ cfg true () () (some s)).1 newCall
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
        fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s) ∧
      rules.Http1.room_above sliceRef sliceMut sliceClone head kKU fixtureClock s = ok true ∧
      rules.Http1.time sliceRef sliceMut sliceClone head kKU fixtureClock s ⟨0#u64⟩ = ok s ∧
      s.connection.live = true ∧ s.segment = none ∧
      rules.Http1.command sliceRef sliceMut sliceClone head kKU fixtureClock s .Finish = ok after ∧
      (∀ bytes, rules.Http1.command sliceRef sliceMut sliceClone head kKU fixtureClock s
        (.FinishWith () bytes) = ok after) ∧
      after = { s with user := after.user } ∧ after.user.len.val = 1 := by
  obtain ⟨s, newCall, room, _⟩ := server_new_with_buffers sliceRef sliceMut sliceClone head
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone head kKU
    fixtureClock ⟨0#u64⟩ cfg true () () (some s)).1 newCall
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
      · simp [rules.Http1.time, Machines.as_micros_eq, fields.now_eq]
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
        fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨0#u64⟩ trailerCommand =
        ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨0#u64⟩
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
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨0#u64⟩ trailerCommand =
        ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨0#u64⟩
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
    now := ⟨0#u64⟩ }
  have allowed : rules.Http1.room_above sliceRef sliceMut sliceClone hHU kKU fixtureClock s =
      ok true := by
    simp [rules.Http1.room_above, rules.Http1.takes_command, rules.Http1.command_room,
      rules.Http1.room, s, cfg, rules.RULE_WRITES, rules.READ_WRITES, rules.HEAD_EVENTS,
      fictionet_core.queue.Queue.impl.len, connection.Rules.full,
      usize_add_eq 4#usize 2#usize 6#usize (by simp),
      usize_sub_eq 6#usize 0#usize 6#usize (by simp) (by simp),
      usize_sub_eq 128#usize 0#usize 128#usize (by simp) (by simp)]
  have preflight := trailer_preflight (s := s) rfl
  have short : (Slice.new U8).len < 5#usize := by decide
  have enough : ¬ trailerRetryBytes.len < 5#usize := by decide
  have tick : rules.Http1.time sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨0#u64⟩ =
      ok s := by simp [rules.Http1.time, Machines.as_micros_eq, s]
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
    (refused : take s ⟨0#u64⟩ trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s)) :
    ∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
      fixtureClock take (fun _ => some s) i := by
  intro _ _
  apply Exists.intro (ok s)
  refine And.intro ?_ rfl
  refine Or.inr (Or.inl ?_)
  apply Exists.intro ⟨0#u64⟩
  apply Exists.intro trailerCommand
  simp [refused]

/-- The public run includes a refusal, and the retry returns without asking for room. -/
theorem reached_room_retry_witness :
    ∃ (states : Nat → Option RetryEngine) (s : RetryEngine),
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
        fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s) ∧ states 0 = some s ∧
      (∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
        fixtureClock (Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock) states i) ∧
      states 1 = some s ∧
      Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s ⟨0#u64⟩ trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1EnginePorts.commandBuffer trailerCommand =
        some (Slice.new U8, fun bytes => .FinishWith () bytes) ∧
      RetryCallbacks trailerRetryBytes ∧
      ∃ answer after,
        Http1.take_above sliceRef sliceMut sliceClone hHU kKU fixtureClock
          s ⟨0#u64⟩ (.FinishWith () trailerRetryBytes) = ok (answer, after) ∧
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
        fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s) ∧ states 0 = some s ∧
      (∀ i, i < 1 → Http1EnginePorts.RetryPublicTurn sliceRef sliceMut sliceClone hHU kKU
        fixtureClock (mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock) states i) ∧
      (∀ i, states i = some s) ∧
      mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s ⟨0#u64⟩ trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) ∧
      Http1EnginePorts.commandBuffer trailerCommand =
        some (Slice.new U8, fun bytes => .FinishWith () bytes) ∧
      RetryCallbacks trailerRetryBytes ∧
      mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
        s ⟨0#u64⟩ (.FinishWith () trailerRetryBytes) =
          ok (.Err (.Room (.FinishWith () trailerRetryBytes) 5#usize), s) ∧
      ¬ ∃ answer after,
        mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
            s ⟨0#u64⟩ (.FinishWith () trailerRetryBytes) = ok (answer, after) ∧
          ∀ rejected needed, answer ≠ .Err (.Room rejected needed) := by
  have run := intake_room_retry_run
  revert run
  simp only [forall_exists_index, and_imp]
  intro s after made refused taken _ _ _
  have same : mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
      s ⟨0#u64⟩ trailerCommand = ok (.Err (.Room trailerCommand 5#usize), s) := by
    simp [mutRepeatRoom, refused]
  have repeated : mutRepeatRoom sliceRef sliceMut sliceClone hHU kKU fixtureClock
      s ⟨0#u64⟩ (.FinishWith () trailerRetryBytes) =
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
    apply Exists.intro ⟨0#u64⟩
    apply Exists.intro cfg
    apply Exists.intro true
    apply Exists.intro ()
    apply Exists.intro ()
    apply Exists.intro s
    exact ⟨made, start, turns, same 1⟩
  obtain ⟨old, replace, found, retry⟩ := claim s s ⟨0#u64⟩ trailerCommand trailerCommand 5#usize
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
      hHU kKU fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s))
    (same : primed = { s with user := primed.user }) (heldEvent : primed.user.len.val = 1)
    (data : fictionet_core.byte_stream.octets.Octets (Slice U8)) {len backing : Usize}
    (dataLen : fictionet_core.byte_stream.octets.Octets.len sliceRef data = ok len)
    (dataBacking : fictionet_core.byte_stream.octets.Octets.backing_len sliceRef data = ok backing)
    (segmentFits : len ≤ cfg.stream_segment) (backingFits : backing ≤ cfg.stream_backing) :
    ∃ blocked : RetryEngine, blocked.segment = some ⟨data, 0#usize⟩ ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock primed ⟨0#u64⟩ (.Data data) =
        ok (.Ok (), blocked) ∧
      ∀ event, Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock blocked ⟨0#u64⟩ event =
        ok (.Err event, blocked) := by
  have created := (Http1EngineRuns.http1_new_iff sliceRef sliceMut sliceClone head kKU fixtureClock
    ⟨0#u64⟩ cfg true () () (some s)).1 newCall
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
    have clocked : rules.Http1.time sliceRef sliceMut sliceClone head kKU fixtureClock primed ⟨0#u64⟩ =
        ok primed := by
      have atZero : primed.now = 0#u64 := by rw [same, fields.now_eq]
      simp [rules.Http1.time, Machines.as_micros_eq, atZero]
    have primedSlot : primed.segment = none := by rw [same, fields.segment_eq]
    have notHanded : primed.handed = false := by rw [same, fields.handed_eq]
    have configRead : primed.config = cfg := by rw [same, fields.config_eq]
    have received : rules.Http1.receive_stream sliceRef sliceMut sliceClone head kKU fixtureClock primed
        (.Data data) = ok blocked := by
      have initial : primed.now = primed.last_activity := by
        rw [same, fields.now_eq, fields.last_activity_eq]
      obtain ⟨held, loaded, bytes, cursor⟩ :=
        Http1EngineRuns.take_below_data sliceRef sliceMut sliceClone head kKU fixtureClock primed
          data len backing dataLen dataBacking initial (congrArg Config.idle_timeout configRead)
          (by simp [primedSlot, configRead, core.option.Option.is_some, not_lt_of_ge segmentFits,
            not_lt_of_ge backingFits])
      cases held
      simp only at bytes cursor
      subst_vars
      exact loaded
    refine ⟨blocked, rfl, ?_, ?_⟩
    · simp [Http1.take_below, Http1EngineRuns.room_below_eq, primedSlot, notHanded,
        clocked, received, settle]
    · intro event
      simp [Http1.take_below, Http1EngineRuns.room_below_eq, blocked]

open fictionet_interface_streams

theorem first_fragment_sizes :
    fictionet_core.byte_stream.octets.Octets.len sliceRef Streams.Over.Example.o₁ = ok 1#usize ∧
    fictionet_core.byte_stream.octets.Octets.backing_len sliceRef Streams.Over.Example.o₁ = ok 1#usize := by
  constructor
  · simp only [fictionet_core.byte_stream.octets.Octets.len, Streams.Over.Example.o₁,
      fictionet_core.piece.Piece.len, Result.ok.injEq]
    exact UScalar.eq_of_val_eq (by simp [Streams.Over.sat_sub_val])
  · simp [fictionet_core.byte_stream.octets.Octets.backing_len, Streams.Over.Example.o₁,
      fictionet_core.piece.Piece.buffer, sliceRef, Streams.Over.Example.len_sG]

/-- After a public application command fills the event budget, the first pipe fragment is held. -/
theorem pipe_data_intake (head : fields.Head Unit) :
    ∃ s primed blocked : RetryEngine,
      Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone head kKU
        fixtureClock ⟨0#u64⟩ cfg true () () = ok (some s) ∧
      Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock s ⟨0#u64⟩ .Finish =
        ok (.Ok (), primed) ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock primed ⟨0#u64⟩
        (.Data Streams.Over.Example.o₁) = ok (.Ok (), blocked) ∧
      Http1.take_below sliceRef sliceMut sliceClone head kKU fixtureClock blocked ⟨0#u64⟩
        (.Data Streams.Over.Example.o₁) = ok (.Err (.Data Streams.Over.Example.o₁), blocked) ∧
      s.segment = none ∧ blocked.segment = some ⟨Streams.Over.Example.o₁, 0#usize⟩ := by
  obtain ⟨s, primed, created, room, time, live, slot, finish, _, same, held⟩ :=
    fresh_finish_commands head
  have priming : Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock s ⟨0#u64⟩
      .Finish = ok (.Ok (), primed) := by
    simp only [Http1.take_above, room, bind_ok, ↓reduceIte, rules.Http1.short_room, live, time, finish]
  obtain ⟨length, backing⟩ := first_fragment_sizes
  obtain ⟨blocked, occupied, first, refused⟩ := paused_receiver_data head created same held
    Streams.Over.Example.o₁ length backing (by simp [cfg]) (by simp [cfg])
  exact ⟨s, primed, blocked, created, priming, first, refused _, slot, occupied⟩


/-- The two refusals in the pipe run leave the receiver's logical step index fixed. -/
theorem pipe_retried_refusal
    (head : fields.Head Unit) (request : Command (Slice U8) Unit)
    {client sending sent : RetryEngine} {out : EngineHttp1PipeExample.Octets} {bytes : Slice U8}
    (_clientNew : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone
      head kKU fixtureClock ⟨0#u64⟩ cfg false () () = ok (some client))
    (accepted : Http1.take_above sliceRef sliceMut sliceClone head kKU fixtureClock
      client ⟨0#u64⟩ request = ok (.Ok (), sending))
    (offered : Http1.give_below sliceRef sliceMut sliceClone head kKU fixtureClock sending =
      ok (some (.Write out), sent))
    (read : fictionet_core.byte_stream.octets.Octets.bytes sliceRef out = ok bytes)
    (long : 3 ≤ bytes.length) (prefixBytes : bytes.val.take 2 = [71#u8, 71#u8]) :
    ∃ ix : pipe.End → Nat → Nat, ix .B 0 = 0 ∧
      0 < ix .B 5 ∧ ix .B 6 = ix .B 5 ∧ ix .B 7 = ix .B 6 := by
  obtain ⟨server, primed, blocked, _, prime, intake, refused, empty, occupied⟩ :=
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
  obtain ⟨r, joint⟩ := Http1EngineOverPipe.over_pipe sliceRef sliceMut sliceClone head kKU fixtureClock
    Streams.Over.Example.world pp ov eng (fun _ => ())
    who act (fun _ => ⟨0#u64⟩) fed command (fun _ => false) (fun _ => none) retry pending
    EngineHttp1PipeExample.initial_new Streams.Over.Example.makeLaw
    (fun e => by cases e <;> exact ⟨rfl,rfl⟩)
    (fun e => by cases e <;> rfl) (T := 7)
    (fun i hi => by
      match i, hi with
      | 0, h => exact ⟨untouched 0 h, Or.inl accepted, rfl, rfl, rfl, rfl⟩
      | 1, h => exact ⟨untouched 1 h, Or.inl prime, rfl, rfl, rfl, rfl⟩
      | 2, h => exact ⟨untouched 2 h, downFirst, rfl, rfl⟩
      | 3, h => exact ⟨untouched 3 h, rfl, Streams.Over.Example.up₀, Or.inl ⟨intake, rfl⟩⟩
      | 4, h => exact ⟨untouched 4 h, downNext, rfl, rfl⟩
      | 5, h => exact ⟨untouched 5 h, rfl, Streams.Over.Example.up₀, Or.inr ⟨refused, rfl, rfl⟩⟩
      | 6, h => exact ⟨untouched 6 h, ⟨event, rfl, rfl, Or.inr ⟨refused, rfl, rfl⟩⟩, rfl, rfl, rfl⟩)
  have aligned := joint.invB.aligned
  have progress : 0 < r.ixB 5 := by
    apply Nat.pos_of_ne_zero
    intro stopped
    have final := aligned.pass 5 (by decide)
    rw [stopped, Http1EngineOverPipe.stOf_zero] at final
    have sameSegment := congrArg (·.segment) final
    change server.segment = blocked.segment at sameSegment
    rw [empty, occupied] at sameSegment
    cases sameSegment
  exact ⟨(fun e => match e with | .A => r.ixA | .B => r.ixB), aligned.at0, progress,
    aligned.stays 5 (by decide) ⟨rfl, Or.inl ⟨Or.inr rfl, event, rfl, refused⟩⟩,
    aligned.stays 6 (by decide) ⟨rfl, Or.inl ⟨Or.inl rfl, event, rfl, refused⟩⟩⟩


/-- A freshly constructed client and server run the refusal and retry on a real one-octet pipe. -/
theorem intake_pipe_retry_witness :
    ∃ ix : pipe.End → Nat → Nat, ix .B 0 = 0 ∧
      0 < ix .B 5 ∧ ix .B 6 = ix .B 5 ∧ ix .B 7 = ix .B 6 := by
  obtain ⟨_, _, _, _, _, created, taken, given, readable, longer, starts⟩ :=
    Http1RequestFixture.actual_client_write
  exact pipe_retried_refusal Http1RequestFixture.headApi Http1RequestFixture.request
    created taken given readable longer starts

end Http1EngineRunsAcceptance

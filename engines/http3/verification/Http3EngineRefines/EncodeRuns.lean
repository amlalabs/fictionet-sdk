import Http3EngineRefines.FrameRuns
import Http3EngineRefines.FeedbackRuns
import Http3EngineRefines.Encode

/-! # Witness run for an encoder instruction from the application

`encode_run`: a client opens its control stream and types the server's
stream `3` as the peer's control stream (`client_run`). It takes the
server's SETTINGS with a field section limit of 16384 and
SETTINGS_QPACK_MAX_TABLE_CAPACITY 34 (RFC 9114 section 7.2.4, RFC 9204
section 5), so the peer's maximum table capacity is 34. It asks for its
encoder stream (`OpenQpack Encoder`, RFC 9204 section 4.2), the provider
takes the request, the stream opens as `6` and the provider takes its type.
The application then sends Set Dynamic Table Capacity 34 (RFC 9204 sections
3.2.3 and 4.3.1): `handle` takes it, the encoder's table capacity becomes 34
and the instruction is the one command queued, on stream `6`. From the same
state, Set Dynamic Table Capacity 35 (past the peer's maximum) and a
Duplicate of relative index 0 (no entry, section 4.3.4) have no spec step,
and `handle` refuses both as `Invalid` (`encode` is a world event) with the
engine unchanged. Every event is taken through `handle` from `new`, each
engine state is related to the named spec state, and the run is the spec's
`Run` from `initial`. `example_encode_run` runs it on the example client. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-! ## The server's SETTINGS with a dynamic table -/

/-- A field section limit of 16384 and a dynamic table of 34 octets. -/
def tableSettings : fictionet_engine_http3.SettingsFrame := ⟨⟨some 16384#u64, 34#u64, 0#u64⟩, false, true⟩

/-- Its entries as the spec's reader gives them. -/
def tableEntries : List Http3Spec.Setting := settingsOf tableSettings

theorem table_settings_rel : FrameRel (.Settings tableSettings) (.settings tableEntries) := by
  refine settingsOf_rel _ ⟨fun n hn => ?_, ?_, ?_⟩
  · simp only [tableSettings, Option.some.injEq] at hn
    subst hn
    simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  · simp [tableSettings, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  · simp [tableSettings, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem table_entries : tableEntries = [⟨1, 34⟩, ⟨7, 0⟩, ⟨6, 16384⟩] := by
  simp [tableEntries, settingsOf, tableSettings]

/-- The client after the server's SETTINGS: the peer allows a table of 34. -/
def clientTable (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (clientTyped c n) 3 { peerControlRow with settingsSeen := true } with
    settingsReceived := true, peerSettings := { fields := some 16384, table := 34 } }

theorem client_table_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (early : n.earlyAttempted = false) (acc : n.earlyAccepted = false) (x rp : Bool) :
    Http3Engine.receiveFrame c (clientTyped c n) 3 (.settings tableEntries) true x rp = clientTable c n := by
  rw [receive_control true x rp table_settings_rel (client_typed_row c n) rfl rfl]
  have hp : (clientTyped c n).peerSettings = {} := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  have wf : Http3Engine.SettingsWellFormed tableEntries := by
    rw [table_entries]
    simp [Http3Engine.SettingsWellFormed, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max,
      Http3Spec.isReservedH2Setting]
  have nd : (tableEntries.map Http3Spec.Setting.id).Nodup := by rw [table_entries]; decide
  have hv : Http3Engine.settingsValues tableEntries = { fields := some 16384, table := 34 } := by
    rw [table_entries]; rfl
  have ha : (clientTyped c n).negotiated.earlyAccepted = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, acc]
  unfold Http3Engine.controlFrame
  simp [peerControlRow, prefixRow, wf, nd, hv, hp, ha, clientTable]

theorem quiet_client_table (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (clientTable c n) :=
  let q := quiet_put (quiet_client_typed c n) 3 { peerControlRow with settingsSeen := true }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

/-! ## The encoder stream -/

/-- The client asked for its encoder stream. -/
def encoderAsked (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.requestCritical (clientTable c n) .encoder

/-- The encoder stream opened as `6`: its type is queued. -/
def encoderOpen (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.flushFeedback (Http3Engine.startup c (dropOne (encoderAsked c n)) .encoder 6)

/-- The type has left: the encoder stream is ready for instructions. -/
def encoderReady (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  dropOne (encoderOpen c n)

/-- After Set Dynamic Table Capacity 34 from the application. -/
def encodeSized (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.encodeInstruction (encoderReady c n) (.setCapacity 34)
    ((encoderReady c n).qpack.encoding.resize 34)

theorem encoder_asked_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (encoderAsked c n).lower = [.requestOpen ⟨0, 1, .uni⟩] ∧ (encoderAsked c n).closed = false ∧
    (encoderAsked c n).localControl = some 2 ∧ (encoderAsked c n).upper = [] ∧
    Output.deferred (encoderAsked c n) = 0 ∧ (encoderAsked c n).qpack.outstanding = [] := by
  simp [encoderAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest, Http3Engine.Critical.ticket,
    clientTable, clientTyped, clientPeer, controlSent, controlOpened, Http3Engine.initial, Http3Engine.putStream,
    Output.deferred]

theorem encoder_open_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (encoderOpen c n).lower = [.prefix 6 2] ∧ (encoderOpen c n).closed = false ∧
    (encoderOpen c n).localControl = some 2 ∧ (encoderOpen c n).upper = [] ∧
    Output.deferred (encoderOpen c n) = 0 ∧ (encoderOpen c n).qpack.outstanding = [] ∧
    (encoderOpen c n).localEncoder = some 6 := by
  simp [encoderOpen, dropOne, encoderAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
    Http3Engine.Critical.ticket, Http3Engine.startup, Http3Engine.flushFeedback, clientTable, clientTyped,
    clientPeer, controlSent, controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit,
    Output.deferred]

theorem quiet_encoder_ready (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Quiet (encoderReady c n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro _; simp [encoderReady, encoderOpen, dropOne, encoderAsked, Http3Engine.requestCritical,
        Http3Engine.startup, Http3Engine.flushFeedback, clientTable, clientTyped, clientPeer, controlSent,
        controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit])
    | simp [encoderReady, encoderOpen, dropOne, encoderAsked, Http3Engine.requestCritical,
        Http3Engine.startup, Http3Engine.flushFeedback, clientTable, clientTyped, clientPeer, controlSent,
        controlOpened, Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]

theorem encoder_ready_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (encoderReady c n).localEncoder = some 6 ∧ (encoderReady c n).peerSettings.table = 34 ∧
    (encoderReady c n).qpack.encoding = {} ∧
    (n.earlyAttempted = false → (encoderReady c n).earlyPending = false) := by
  refine ⟨?_, ?_, ?_, fun early => ?_⟩
  all_goals
    simp [encoderReady, encoderOpen, dropOne, encoderAsked, Http3Engine.requestCritical, Http3Engine.startup,
      Http3Engine.flushFeedback, clientTable, clientTyped, clientPeer, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.emit]
  all_goals simp [early]

theorem encode_sized_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (encodeSized c n).lower = [.encoder 6 (.setCapacity 34)] ∧ (encodeSized c n).closed = false ∧
    (encodeSized c n).qpack.encoding = { capacity := 34 } ∧ (encodeSized c n).upper = [] ∧
    Output.deferred (encodeSized c n) = 0 ∧ (encodeSized c n).qpack.outstanding = [] := by
  have q := quiet_encoder_ready c n
  obtain ⟨he, -, hq, -⟩ := encoder_ready_facts c n
  simp [encodeSized, Http3Engine.encodeInstruction, Http3Engine.emit, q.lower, q.closed, q.upper, he, hq,
    Output.deferred, q.deferred, q.feedback, q.outstanding, Http3Engine.Table.resize, Http3Engine.fitEntries]

/-! ## The steps -/

theorem encoder_asked_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.Step c (clientTable c n) (.openQpack .encoder) (encoderAsked c n) := by
  refine Or.inl ⟨(quiet_client_table c n).closed, ?_, _, _,
    .core _ (.openQpack _ _ ⟨by decide, ?_, ?_, ?_, ?_⟩), Or.inl rfl,
    (close_quiet (encoder_asked_facts c n).2.1).symm⟩ <;>
    simp [Http3Engine.InputReady, clientTable, clientTyped, clientPeer, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.missingCritical]

theorem encoder_asked_unique (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (clientTable c n) (.openQpack .encoder) a' → a' = encoderAsked c n := by
  apply step_unique
  · intro m hm; cases hm; rfl
  · apply plain_of
    intro out hout
    rw [(encoder_asked_facts c n).1] at hout
    simp only [List.mem_singleton] at hout
    subst hout; trivial
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (encoder_asked_facts c n).2.1

/-- One queued command and nothing else owed fits the floor. -/
theorem one_command_bounded {c : Http3Engine.Config} {a : Http3Engine.Connection} {x : Http3Engine.Lower}
    (hl : a.lower = [x]) (hu : a.upper = []) (hd : Output.deferred a = 0) (ho : a.qpack.outstanding = [])
    (app : Output.applicationCharge [x] ≤ 1) (man : Output.mandatoryCharge [x] ≤ 1)
    (items : Output.applicationItems [x] ≤ 1)
    {cap : Output.Capacity} (floor : Output.Floor c cap) : Output.Bounded cap a := by
  have fl := floor.1
  have fo := floor.2.2.2.1
  have fi := floor.2.2.2.2
  unfold Output.startupCharge at fl
  unfold Output.openCharge at fo fi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; omega
  · rw [hl, hd]; omega
  · rw [hu]; simp
  · rw [ho]; simp [Http3Engine.outstandingStorage]
  · rw [hl]; omega
  · rw [hu]; simp

theorem encoder_opened_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (client : c.role = .client) :
    Http3Engine.Step c (dropOne (encoderAsked c n)) (.opened ⟨0, 1, .uni⟩ 6) (encoderOpen c n) := by
  refine Or.inl ⟨(encoder_asked_facts c n).2.1, ?_, _, _,
    .core _ (.opened _ _ .encoder 6 ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩), Or.inl rfl,
    (close_quiet (encoder_open_facts c n).2.1).symm⟩ <;>
    simp [Http3Engine.InputReady, dropOne, encoderAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
      Http3Engine.Critical.ticket, clientTable, clientTyped, clientPeer, controlSent, controlOpened,
      Http3Engine.initial, Http3Engine.putStream, Http3Engine.missingCritical, Http3Engine.VarInt,
      Http3Spec.varintMax, Wire.Varint.max, client]

theorem encoder_opened_unique {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (dropOne (encoderAsked c n)) (.opened ⟨0, 1, .uni⟩ 6) a' → a' = encoderOpen c n := by
  apply step_unique
  · intro m hm
    cases hm with
    | allocated _ _ _ _ application => simp at application
    | opened _ kind _ _ correlated _ _ _ =>
      cases kind with
      | control =>
        simp [dropOne, encoderAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
          Http3Engine.Critical.ticket, clientTable, clientTyped, clientPeer, controlSent, controlOpened,
          Http3Engine.initial, Http3Engine.putStream] at correlated
      | encoder => rfl
      | decoder =>
        simp [dropOne, encoderAsked, Http3Engine.requestCritical, Http3Engine.criticalRequest,
          Http3Engine.Critical.ticket, clientTable, clientTyped, clientPeer, controlSent, controlOpened,
          Http3Engine.initial, Http3Engine.putStream] at correlated
  · intro added produced
    have hl : (dropOne (encoderAsked c n)).lower = [] := by simp [dropOne, (encoder_asked_facts c n).1]
    rw [(encoder_open_facts c n).1, hl, List.nil_append] at produced
    subst produced
    intro out hout
    simp only [List.mem_singleton] at hout
    subst hout; simp [Plain]
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (encoder_open_facts c n).2.1

/-- Set Dynamic Table Capacity 34 is the one step. -/
theorem encode_sized_step {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    Http3Engine.CanEncodeInstruction c (encoderReady c n) (.setCapacity 34) none
      ((encoderReady c n).qpack.encoding.resize 34) := by
  obtain ⟨he, ht, hq, -⟩ := encoder_ready_facts c n
  refine ⟨by rw [he]; simp, ?_, ?_, fun _ hf => by cases hf⟩
  · simp [Http3Engine.applyEncoder, ht]
  · intro x hx; rw [hq] at hx; cases hx

theorem encode_sized_unique {c : Http3Engine.Config} (n : Http3Engine.Negotiated) :
    ∀ a', Http3Engine.Step c (encoderReady c n) (.encode (.setCapacity 34) none) a' → a' = encodeSized c n := by
  obtain ⟨he, ht, hq, -⟩ := encoder_ready_facts c n
  have q := quiet_encoder_ready c n
  apply step_unique
  · intro m hm
    cases hm with
    | encode _ _ next valid =>
      have happ := valid.2.1
      rw [hq, ht] at happ
      have hn : next = (encoderReady c n).qpack.encoding.resize 34 := by
        rw [hq]; simpa [Http3Engine.applyEncoder] using happ.symm
      rw [hn]; rfl
  · apply plain_of
    intro out hout
    rw [(encode_sized_facts c n).1] at hout
    simp only [List.mem_singleton] at hout
    subst hout; trivial
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · exact (encode_sized_facts c n).2.1

/-- Past the peer's maximum, or a Duplicate on the empty table: no step. -/
theorem encode_refused {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (i : Http3Engine.EncoderInstr)
    (none_ : Http3Engine.applyEncoder c.staticTable 34 {} i = none) :
    ¬ ∃ a', Http3Engine.Step c (encoderReady c n) (.encode i none) a' := by
  obtain ⟨-, ht, hq, -⟩ := encoder_ready_facts c n
  exact no_step (fun a' hc => by
      cases hc with
      | encode _ _ next valid =>
        have happ := valid.2.1
        rw [hq, ht, none_] at happ
        cases happ) (by simp) (by simp)

theorem past_maximum (c : Http3Engine.Config) :
    Http3Engine.applyEncoder c.staticTable 34 {} (.setCapacity 35) = none := by
  simp [Http3Engine.applyEncoder]

theorem duplicate_empty (c : Http3Engine.Config) :
    Http3Engine.applyEncoder c.staticTable 34 {} (.duplicate 0) = none := by
  simp [Http3Engine.applyEncoder, Http3Engine.nameReference]

/-! ## The run -/

/-- The encode run (see the module header). -/
theorem encode_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false) (acc : n.earlyAccepted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s6 s11 s12, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧
      Takes s6 [.Frame 3#u64 (.Settings tableSettings) true, .OpenQpack .Encoder, .Drain 1#u64 0#u64,
        .Opened ⟨0#u64, 1#u64, .Uni⟩ 6#u64, .Drain 1#u64 0#u64] s11 ∧
      Rel c s11 (encoderReady c n) ∧
      (encoderReady c n).localEncoder = some 6 ∧ (encoderReady c n).peerSettings.table = 34 ∧
      Http3.handle s11 (.Encode (.SetCapacity 34#u64)) = ok (.Ok (), s12) ∧
      Rel c s12 (encodeSized c n) ∧
      (encodeSized c n).lower = [.encoder 6 (.setCapacity 34)] ∧
      (encodeSized c n).qpack.encoding.capacity = 34 ∧
      Http3.handle s11 (.Encode (.SetCapacity 35#u64)) = ok (.Err .Invalid, s11) ∧
      Http3.handle s11 (.Encode (.Duplicate 0#u64)) = ok (.Err .Invalid, s11) ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false,
          .frame 3 (.settings tableEntries) true false false, .openQpack .encoder, .drain 1 0,
          .opened ⟨0, 1, .uni⟩ 6, .drain 1 0, .encode (.setCapacity 34) none]
        (encodeSized c n) := by
  obtain ⟨_, s6, _, _, _, _, t6, run6, rel6, _⟩ :=
    client_run hc n setup attempted accepted remembered client early s started
  have q6 := quiet_client_typed c n
  have pending : (clientTyped c n).earlyPending = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  -- the server's SETTINGS with a table
  have ready6 : Http3Engine.InputReady c (clientTyped c n)
      (.frame (3#u64).val (.settings tableEntries) true false false) := by
    simp [Http3Engine.InputReady, q6.restart, pending]
  have src : Http3Engine.FramedSource peerControlRow := ⟨rfl, Or.inl rfl⟩
  obtain ⟨s7, h7, rel7, st7⟩ := frame_taken rel6 q6.closed 3#u64 (.Settings tableSettings) true
    (x := false) (rp := false) table_settings_rel (client_typed_row c n) src ready6
    (by rw [u3, client_table_eq n early acc]; exact Or.inl (quiet_client_table c n).closed)
    (by rw [u3, client_table_eq n early acc]; exact quiet_bounded (quiet_client_table c n) _)
  rw [u3, client_table_eq n early acc] at rel7 st7
  -- the encoder stream is asked for, opens, and its type leaves
  obtain ⟨al, ac, actl, au, ad, ao⟩ := encoder_asked_facts c n
  have st8 := encoder_asked_step (c := c) n
  obtain ⟨s8, h8, rel8⟩ := take rel7 (ev := .OpenQpack .Encoder) rfl st8 (encoder_asked_unique c n)
    (fun fl => one_command_bounded al au ad ao (by decide) (by decide) (by decide) fl)
  have st9 := drop_one_step (c := c) al (by rw [actl]; simp)
  obtain ⟨s9, h9, rel9⟩ := take rel8 (ev := .Drain 1#u64 0#u64) rfl st9
    (drop_one_unique al (by simpa [dropOne] using ac)) (fun _ => dropped_bounded al au ad ao _)
  obtain ⟨ol, oc, octl, ou, od, oo, -⟩ := encoder_open_facts c n
  have st10 := encoder_opened_step (c := c) n client
  obtain ⟨s10, h10, rel10⟩ := take rel9 (ev := .Opened ⟨0#u64, 1#u64, .Uni⟩ 6#u64) rfl st10
    (encoder_opened_unique n) (fun fl => one_command_bounded ol ou od oo (by decide) (by decide) (by decide) fl)
  have st11 := drop_one_step (c := c) ol (by rw [octl]; simp)
  obtain ⟨s11, h11, rel11⟩ := take rel10 (ev := .Drain 1#u64 0#u64) rfl st11
    (drop_one_unique ol (by simpa [dropOne] using oc)) (fun _ => dropped_bounded ol ou od oo _)
  -- Set Dynamic Table Capacity 34 from the application
  have q11 := quiet_encoder_ready c n
  obtain ⟨he, ht, -, hp⟩ := encoder_ready_facts c n
  have ready11 : ∀ i, Http3Engine.InputReady c (encoderReady c n) (.encode i none) := fun _ => by
    simp [Http3Engine.InputReady, q11.restart, hp early]
  obtain ⟨sl, sc, sq, su, sd, so⟩ := encode_sized_facts c n
  have st12 : Http3Engine.Step c (encoderReady c n) (.encode (.setCapacity 34) none) (encodeSized c n) :=
    Or.inl ⟨q11.closed, ready11 _, _, _, .core _ (.encode _ _ none _ (encode_sized_step n)), Or.inl rfl,
      (close_quiet sc).symm⟩
  obtain ⟨s12, h12, rel12⟩ := take rel11 (ev := .Encode (.SetCapacity 34#u64)) rfl st12 (encode_sized_unique n)
    (fun fl => one_command_bounded sl su sd so (by decide) (by decide) (by decide) fl)
  -- past the maximum, and a Duplicate on the empty table
  have r35 := refused_no_step rel11 (ev := .Encode (.SetCapacity 35#u64)) (e := .encode (.setCapacity 35) none)
    rfl (encode_refused n _ (past_maximum c))
  have r0 := refused_no_step rel11 (ev := .Encode (.Duplicate 0#u64)) (e := .encode (.duplicate 0) none)
    rfl (encode_refused n _ (duplicate_empty c))
  have hw : ∀ i, Output.world (.encode i none) = true := fun _ => rfl
  simp only [hw, ↓reduceIte] at r35 r0
  refine ⟨s6, s11, s12, t6, .cons _ _ _ _ _ h7 (.cons _ _ _ _ _ h8 (.cons _ _ _ _ _ h9
    (.cons _ _ _ _ _ h10 (.cons _ _ _ _ _ h11 (.nil _))))), rel11, he, ht, h12, rel12, sl, by rw [sq], r35, r0,
    ?_⟩
  exact run_append run6 (.cons _ _ _ _ _ st7 (.cons _ _ _ _ _ st8 (.cons _ _ _ _ _ st9
    (.cons _ _ _ _ _ st10 (.cons _ _ _ _ _ st11 (.cons _ _ _ _ _ st12 (.nil _)))))))

/-- The encode run on the example client: Set Dynamic Table Capacity 34 is
queued on stream `6`; 35 and Duplicate 0 are refused. -/
theorem example_encode_run : ∃ (s s6 s11 s12 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧
    Takes s6 [.Frame 3#u64 (.Settings tableSettings) true, .OpenQpack .Encoder, .Drain 1#u64 0#u64,
        .Opened ⟨0#u64, 1#u64, .Uni⟩ 6#u64, .Drain 1#u64 0#u64] s11 ∧
    Rel Http3Engine.Examples.config s11 (encoderReady Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s11 (.Encode (.SetCapacity 34#u64)) = ok (.Ok (), s12) ∧
    Rel Http3Engine.Examples.config s12 (encodeSized Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    (encodeSized Http3Engine.Examples.config Http3Engine.Examples.negotiated).lower =
      [.encoder 6 (.setCapacity 34)] ∧
    (encodeSized Http3Engine.Examples.config Http3Engine.Examples.negotiated).qpack.encoding.capacity = 34 ∧
    Http3.handle s11 (.Encode (.SetCapacity 35#u64)) = ok (.Err .Invalid, s11) ∧
    Http3.handle s11 (.Encode (.Duplicate 0#u64)) = ok (.Err .Invalid, s11) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s6, s11, s12, t6, t11, rel11, _, _, h12, rel12, l12, cap12, r35, r0, _⟩ := encode_run
    exampleConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl rfl s hs
  exact ⟨s, s6, s11, s12, hs, t6, t11, rel11, h12, rel12, l12, cap12, r35, r0⟩

#print axioms encode_run
#print axioms example_encode_run

end Http3EngineRefines

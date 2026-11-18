import Http3EngineRefines.CancelRuns

/-! # Witness runs: frames on the peer's control stream and a request stream

From the engine `new` returns, through `handle`, each run ending related
to a named spec state, and each the spec's `Run` from `initial`:

- `client_frames_run`: a client takes the server's SETTINGS on control
  stream `3` (the peer settings change from the defaults to a field section
  limit of 16384), then a GOAWAY with bound `0` (one notice for the
  application, RFC 9114 sections 5.2, 7.2.4 and 7.2.6).
- `client_missing_run`: a GOAWAY before SETTINGS closes with
  H3_MISSING_SETTINGS (RFC 9114 section 6.2.1).
- `server_push_run`: a server types the client's control stream `2`, takes
  its SETTINGS, then MAX_PUSH_ID 5 (RFC 9114 section 7.2.7).
- `server_unknown_run`: a server takes a frame of unknown type 0x21 with 7
  payload octets on request stream `0`, counted toward the unknown-input
  limit (RFC 9114 sections 7.2.8 and 10.5).

Each frame is the `FrameRel` image of a frame the spec's reader decodes
(`frame_step`), so these are runs of the spec's `frame` input. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- A frame `handle` takes: from a related live state, a frame the Rust
names on a framed row, whose spec successor `receiveFrame` keeps the
connection open or the rows unchanged and fits the capacity. -/
theorem frame_taken {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER} {a : Http3Engine.Connection}
    (h : Rel c s a) (closed : a.closed = false) (w : U64) (f : fictionet_engine_http3.PeerFrame) (d : Bool)
    {v : Http3Engine.Frame} {x rp : Bool} (hf : FrameRel f v) {r : Http3Engine.Stream}
    (found : a.streams w.val = some r) (source : Http3Engine.FramedSource r)
    (ready : Http3Engine.InputReady c a (.frame w.val v d x rp))
    (quiet : (Http3Engine.receiveFrame c a w.val v d x rp).closed = false ∨
      (Http3Engine.receiveFrame c a w.val v d x rp).streams = a.streams)
    (bounded : Output.Bounded (capacity s.config) (Http3Engine.receiveFrame c a w.val v d x rp)) :
    ∃ s', Http3.handle s (.Frame w f d) = ok (.Ok (), s') ∧
      Rel c s' (Http3Engine.receiveFrame c a w.val v d x rp) ∧
      Http3Engine.Step c a (.frame w.val v d x rp) (Http3Engine.receiveFrame c a w.val v d x rp) := by
  have step := step_core h.toCore closed ready (frame_step d x rp hf found source) quiet
  obtain ⟨o, ho, hpre, hto⟩ := live_frame h closed w f d hf ready
  cases o with
  | none => exact absurd ⟨_, step⟩ hpre
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨_, charge, commit⟩ := hto _ rfl
    have he : EventRel (.Frame w f d) (.frame w.val v d x rp) := by
      simp only [EventRel]; exact ⟨v, x, rp, hf, rfl⟩
    obtain ⟨s', hs', rel⟩ := handle_taken h closed he trivial ready ho charge commit bounded
    exact ⟨s', hs', rel, step⟩

/-! ## SETTINGS and GOAWAY on a client -/

/-- The server's SETTINGS: a field section limit of 16384, no dynamic
table, no reserved or repeated setting. -/
def exampleSettings : fictionet_engine_http3.SettingsFrame := ⟨⟨some 16384#u64, 0#u64, 0#u64⟩, false, true⟩

/-- Its entries as the spec's reader gives them. -/
def exampleEntries : List Http3Spec.Setting := settingsOf exampleSettings

theorem example_settings_rel : FrameRel (.Settings exampleSettings) (.settings exampleEntries) := by
  refine settingsOf_rel _ ⟨fun n hn => ?_, ?_, ?_⟩
  · simp only [exampleSettings, Option.some.injEq] at hn
    subst hn
    simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  · simp [exampleSettings, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  · simp [exampleSettings, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem example_entries : exampleEntries = [⟨1, 0⟩, ⟨7, 0⟩, ⟨6, 16384⟩] := by
  simp [exampleEntries, settingsOf, exampleSettings]

/-- The peer's control row. -/
def peerControlRow : Http3Engine.Stream := { prefixRow with kind := .control }

/-- The client after the server's SETTINGS: the row has seen SETTINGS, and
the peer's settings are a field section limit of 16384. -/
def clientSettings (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (clientTyped c n) 3 { peerControlRow with settingsSeen := true } with
    settingsReceived := true, peerSettings := { fields := some 16384 } }

/-- Then after the server's GOAWAY with bound `0`. -/
def clientGoaway (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.emit { clientSettings c n with peerGoaway := some 0 } [] [.goaway 0]

/-- A GOAWAY before SETTINGS: H3_MISSING_SETTINGS. -/
def clientMissing (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError (clientTyped c n) .missingSettings

theorem client_typed_row (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientTyped c n).streams 3 = some peerControlRow := by
  simp [clientTyped, Http3Engine.putStream, peerControlRow]

theorem client_settings_row (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientSettings c n).streams 3 = some { peerControlRow with settingsSeen := true } := by
  simp [clientSettings, Http3Engine.putStream]

theorem u3 : (3#u64 : U64).val = 3 := by simp

theorem goaway_zero : FrameRel (.Goaway 0#u64) (.goaway 0) :=
  ⟨by simp, by simp [Http3Engine.VarInt]⟩

theorem client_settings_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated)
    (early : n.earlyAttempted = false) (acc : n.earlyAccepted = false) (x rp : Bool) :
    Http3Engine.receiveFrame c (clientTyped c n) 3 (.settings exampleEntries) true x rp = clientSettings c n := by
  rw [receive_control true x rp example_settings_rel (client_typed_row c n) rfl rfl]
  have hp : (clientTyped c n).peerSettings = {} := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  have wf : Http3Engine.SettingsWellFormed exampleEntries := by
    rw [example_entries]
    simp [Http3Engine.SettingsWellFormed, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max,
      Http3Spec.isReservedH2Setting]
  have nd : (exampleEntries.map Http3Spec.Setting.id).Nodup := by rw [example_entries]; decide
  have hv : Http3Engine.settingsValues exampleEntries = { fields := some 16384 } := by
    rw [example_entries]; rfl
  have ha : (clientTyped c n).negotiated.earlyAccepted = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, acc]
  unfold Http3Engine.controlFrame
  simp [peerControlRow, prefixRow, wf, nd, hv, hp, ha, clientSettings]

theorem client_goaway_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (client : c.role = .client)
    (x rp : Bool) :
    Http3Engine.receiveFrame c (clientSettings c n) 3 (.goaway 0) true x rp = clientGoaway c n := by
  rw [receive_control true x rp goaway_zero (client_settings_row c n)
    rfl rfl]
  unfold Http3Engine.controlFrame
  have hg : (clientSettings c n).peerGoaway = none := by
    simp [clientSettings, clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial]
  have hids : (clientSettings c n).streamIds = [2, 3] := by
    simp [clientSettings, clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened]
  simp [peerControlRow, prefixRow, hg, hids, client, Http3Engine.VarInt, clientGoaway, Http3Engine.goawayStream,
    clientSettings, Http3Engine.putStream, clientTyped, clientPeer, controlSent, controlOpened, controlRow]

theorem client_missing_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (x rp : Bool) :
    Http3Engine.receiveFrame c (clientTyped c n) 3 (.goaway 0) true x rp = clientMissing c n := by
  rw [receive_control true x rp goaway_zero (client_typed_row c n)
    rfl rfl]
  unfold Http3Engine.controlFrame
  simp [peerControlRow, prefixRow, clientMissing]

theorem quiet_client_settings (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (clientSettings c n) :=
  let q := quiet_put (quiet_client_typed c n) 3 { peerControlRow with settingsSeen := true }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem client_goaway_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientGoaway c n).upper = [.goaway 0] ∧ (clientGoaway c n).peerGoaway = some 0 ∧
    (clientGoaway c n).closed = false ∧ (clientGoaway c n).lower = [] := by
  have q := quiet_client_settings c n
  simp [clientGoaway, Http3Engine.emit, q.upper, q.closed, q.lower]

theorem client_goaway_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientGoaway c n) := by
  have q := quiet_client_settings c n
  obtain ⟨hu, -, -, hl⟩ := client_goaway_facts c n
  have hd : Output.deferred (clientGoaway c n) = 0 := by
    simp [Output.deferred, clientGoaway, Http3Engine.emit, q.deferred, q.feedback]
  have ho : (clientGoaway c n).qpack.outstanding = [] := by
    simp [clientGoaway, Http3Engine.emit, q.outstanding]
  have up : ([Http3Engine.Upper.goaway 0].map Output.upper).sum = 1 := rfl
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl]; exact Nat.zero_le _
  · rw [hl, hd]; exact Nat.zero_le _
  · rw [hu, up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · rw [hu]; simp; omega

theorem client_missing_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientMissing c n).closed = true ∧ (clientMissing c n).lower = [.close .missingSettings] ∧
    (clientMissing c n).streams = (clientTyped c n).streams ∧
    ((clientMissing c n).upper.map Output.upper).sum = 1 := by
  have q := quiet_client_typed c n
  simp [clientMissing, Http3Engine.connectionError, Http3Engine.emit, q.lower, q.upper, Output.upper]

theorem client_missing_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientMissing c n) := by
  have q := quiet_client_typed c n
  obtain ⟨-, hl, -, up⟩ := client_missing_facts c n
  have hd : Output.deferred (clientMissing c n) = 0 := by
    simp [Output.deferred, clientMissing, Http3Engine.connectionError, Http3Engine.emit, q.deferred, q.feedback]
  have ho : (clientMissing c n).qpack.outstanding = [] := by
    simp [clientMissing, Http3Engine.connectionError, Http3Engine.emit, q.outstanding]
  have m : Output.mandatoryCharge [Http3Engine.Lower.close .missingSettings] = 1 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.close .missingSettings] = 0 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; omega
  · rw [up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · simp [clientMissing, Http3Engine.connectionError, Http3Engine.emit, q.upper]
      omega

/-- A client takes the server's SETTINGS, then its GOAWAY. -/
theorem client_frames_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false) (acc : n.earlyAccepted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s6 s7 s8, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧ Rel c s6 (clientTyped c n) ∧
      Http3.handle s6 (.Frame 3#u64 (.Settings exampleSettings) true) = ok (.Ok (), s7) ∧
      Rel c s7 (clientSettings c n) ∧
      (clientTyped c n).peerSettings = {} ∧ (clientSettings c n).peerSettings = { fields := some 16384 } ∧
      (clientSettings c n).settingsReceived = true ∧
      Http3.handle s7 (.Frame 3#u64 (.Goaway 0#u64) true) = ok (.Ok (), s8) ∧
      Rel c s8 (clientGoaway c n) ∧ (clientGoaway c n).upper = [.goaway 0] ∧
      (clientGoaway c n).peerGoaway = some 0 ∧ (clientGoaway c n).closed = false ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false,
          .frame 3 (.settings exampleEntries) true false false, .frame 3 (.goaway 0) true false false]
        (clientGoaway c n) := by
  obtain ⟨_, s6, _, _, _, _, t6, run6, rel6, _⟩ :=
    client_run hc n setup attempted accepted remembered client early s started
  have q6 := quiet_client_typed c n
  have pending : (clientTyped c n).earlyPending = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  have ready6 : Http3Engine.InputReady c (clientTyped c n)
      (.frame (3#u64).val (.settings exampleEntries) true false false) := by
    simp [Http3Engine.InputReady, q6.restart, pending]
  have src : Http3Engine.FramedSource peerControlRow := ⟨rfl, Or.inl rfl⟩
  obtain ⟨s7, h7, rel7, st7⟩ := frame_taken rel6 q6.closed 3#u64 (.Settings exampleSettings) true
    (x := false) (rp := false) example_settings_rel (client_typed_row c n) src ready6
    (by rw [u3, client_settings_eq n early acc]; exact Or.inl (quiet_client_settings c n).closed)
    (by rw [u3, client_settings_eq n early acc]; exact quiet_bounded (quiet_client_settings c n) _)
  rw [u3, client_settings_eq n early acc] at rel7 st7
  have q7 := quiet_client_settings c n
  have pending7 : (clientSettings c n).earlyPending = false := by
    simpa [clientSettings, Http3Engine.putStream] using pending
  have ready7 : Http3Engine.InputReady c (clientSettings c n) (.frame (3#u64).val (.goaway 0) true false false) := by
    simp [Http3Engine.InputReady, q7.restart, pending7]
  have hg := goaway_zero
  obtain ⟨s8, h8, rel8, st8⟩ := frame_taken rel7 q7.closed 3#u64 (.Goaway 0#u64) true
    (x := false) (rp := false) hg (client_settings_row c n) ⟨rfl, Or.inl rfl⟩ ready7
    (by rw [u3, client_goaway_eq n client]; exact Or.inl (client_goaway_facts c n).2.2.1)
    (by rw [u3, client_goaway_eq n client]; exact client_goaway_bounded n rel7.floor)
  rw [u3, client_goaway_eq n client] at rel8 st8
  obtain ⟨gu, gg, gc, _⟩ := client_goaway_facts c n
  refine ⟨s6, s7, s8, t6, rel6, h7, rel7, ?_, rfl, rfl, h8, rel8, gu, gg, gc, ?_⟩
  · simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  · exact run_append run6 (.cons _ _ _ _ _ st7 (.cons _ _ _ _ _ st8 (.nil _)))

/-- A GOAWAY before the server's SETTINGS closes the connection with
H3_MISSING_SETTINGS. -/
theorem client_missing_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s6 s7, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
        .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧ Rel c s6 (clientTyped c n) ∧
      Http3.handle s6 (.Frame 3#u64 (.Goaway 0#u64) true) = ok (.Ok (), s7) ∧
      Rel c s7 (clientMissing c n) ∧ (clientMissing c n).closed = true ∧
      (clientMissing c n).lower = [.close .missingSettings] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false,
          .frame 3 (.goaway 0) true false false]
        (clientMissing c n) := by
  obtain ⟨_, s6, _, _, _, _, t6, run6, rel6, _⟩ :=
    client_run hc n setup attempted accepted remembered client early s started
  have q6 := quiet_client_typed c n
  have pending : (clientTyped c n).earlyPending = false := by
    simp [clientTyped, clientPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, early]
  have ready6 : Http3Engine.InputReady c (clientTyped c n) (.frame (3#u64).val (.goaway 0) true false false) := by
    simp [Http3Engine.InputReady, q6.restart, pending]
  have hg := goaway_zero
  obtain ⟨mc, ml, ms, _⟩ := client_missing_facts c n
  obtain ⟨s7, h7, rel7, st7⟩ := frame_taken rel6 q6.closed 3#u64 (.Goaway 0#u64) true
    (x := false) (rp := false) hg (client_typed_row c n) ⟨rfl, Or.inl rfl⟩ ready6
    (by rw [u3, client_missing_eq]; exact Or.inr ms)
    (by rw [u3, client_missing_eq]; exact client_missing_bounded n rel6.floor)
  rw [u3, client_missing_eq] at rel7 st7
  exact ⟨s6, s7, t6, rel6, h7, rel7, mc, ml, run_append run6 (.cons _ _ _ _ _ st7 (.nil _))⟩

/-! ## MAX_PUSH_ID on a server -/

/-- The server after the client's unidirectional stream `2` opened. -/
def serverPeer (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putStream (controlSent c n 3) 2 prefixRow

/-- Then after its type: the client's control stream. -/
def serverTyped (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (serverPeer c n) 2 peerControlRow with peerControl := some 2 }

/-- Then after the client's SETTINGS. -/
def serverPeerSettings (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { Http3Engine.putStream (serverTyped c n) 2 { peerControlRow with settingsSeen := true } with
    settingsReceived := true, peerSettings := { fields := some 16384 } }

/-- Then after the client's MAX_PUSH_ID 5. -/
def serverPush (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { serverPeerSettings c n with peerMaximumPush := some 5 }

theorem server_peer_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server) :
    Http3Engine.peerOpen c (controlSent c n 3) 2 = serverPeer c n := by
  simp [Http3Engine.peerOpen, server, controlSent, controlOpened, Http3Engine.initial, serverPeer, prefixRow,
    Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]

theorem server_typed_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Http3Engine.peerPrefix c (serverPeer c n) 2 0 false = serverTyped c n := by
  simp [Http3Engine.peerPrefix, serverPeer, serverTyped, Http3Engine.putStream, controlSent, controlOpened,
    Http3Engine.initial, prefixRow, peerControlRow]

theorem quiet_server_typed (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (serverTyped c n) :=
  let q := quiet_put (quiet_put (quiet_sent c n 3) 2 prefixRow) 2 peerControlRow
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem quiet_server_settings (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Quiet (serverPeerSettings c n) :=
  let q := quiet_put (quiet_server_typed c n) 2 { peerControlRow with settingsSeen := true }
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem quiet_server_push (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Quiet (serverPush c n) :=
  let q := quiet_server_settings c n
  ⟨q.closed, q.restart, q.lower, q.upper, q.deferred, q.feedback, q.outstanding, q.pushes, q.sentGoaway⟩

theorem server_typed_row (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (serverTyped c n).streams 2 = some peerControlRow := by
  simp [serverTyped, Http3Engine.putStream]

theorem server_settings_row (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (serverPeerSettings c n).streams 2 = some { peerControlRow with settingsSeen := true } := by
  simp [serverPeerSettings, Http3Engine.putStream]

theorem u2 : (2#u64 : U64).val = 2 := by simp

theorem server_settings_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server)
    (x rp : Bool) :
    Http3Engine.receiveFrame c (serverTyped c n) 2 (.settings exampleEntries) true x rp = serverPeerSettings c n := by
  rw [receive_control true x rp example_settings_rel (server_typed_row c n) rfl rfl]
  have hp : (serverTyped c n).peerSettings = {} := by
    simp [serverTyped, serverPeer, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial, server]
  have wf : Http3Engine.SettingsWellFormed exampleEntries := by
    rw [example_entries]
    simp [Http3Engine.SettingsWellFormed, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max,
      Http3Spec.isReservedH2Setting]
  have nd : (exampleEntries.map Http3Spec.Setting.id).Nodup := by rw [example_entries]; decide
  have hv : Http3Engine.settingsValues exampleEntries = { fields := some 16384 } := by
    rw [example_entries]; rfl
  unfold Http3Engine.controlFrame
  simp [peerControlRow, prefixRow, wf, nd, hv, hp, server, serverPeerSettings]

theorem max_push_five : FrameRel (.MaxPushId 5#u64) (.maxPushId 5) :=
  ⟨by simp, by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]⟩

theorem server_push_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (server : c.role = .server)
    (x rp : Bool) :
    Http3Engine.receiveFrame c (serverPeerSettings c n) 2 (.maxPushId 5) true x rp = serverPush c n := by
  rw [receive_control true x rp max_push_five (server_settings_row c n) rfl rfl]
  have hm : (serverPeerSettings c n).peerMaximumPush = none := by
    simp [serverPeerSettings, serverTyped, serverPeer, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial]
  unfold Http3Engine.controlFrame
  simp [peerControlRow, prefixRow, server, hm, serverPush, Http3Engine.VarInt, Http3Spec.varintMax,
    Wire.Varint.max]

/-- A server types the client's control stream `2`, takes its SETTINGS,
then MAX_PUSH_ID 5. -/
theorem server_push_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s6 s7 s8, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 2#u64, .Prefix 2#u64 0#u64 false] s6 ∧ Rel c s6 (serverTyped c n) ∧
      Http3.handle s6 (.Frame 2#u64 (.Settings exampleSettings) true) = ok (.Ok (), s7) ∧
      Rel c s7 (serverPeerSettings c n) ∧ (serverPeerSettings c n).settingsReceived = true ∧
      Http3.handle s7 (.Frame 2#u64 (.MaxPushId 5#u64) true) = ok (.Ok (), s8) ∧
      Rel c s8 (serverPush c n) ∧ (serverPeerSettings c n).peerMaximumPush = none ∧
      (serverPush c n).peerMaximumPush = some 5 ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 2, .prefix 2 0 false,
          .frame 2 (.settings exampleEntries) true false false, .frame 2 (.maxPushId 5) true false false]
        (serverPush c n) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted
    remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨_, s4, _, _, _, t4, _, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started 3#u64
    (by simp [server]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 3
  have q5 : Quiet (serverPeer c n) := quiet_put q4 2 prefixRow
  have credit2 : Http3Engine.PeerOpenCredit c (controlSent c n 3) 2 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, server]
    exact Nat.lt_of_lt_of_le (by decide) scalar.1
  have provider2 : Http3Engine.ProviderPeerStream c 2 := by
    simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
      Http3Spec.varintMax, Wire.Varint.max, server]
  have st5 : Http3Engine.Step c (controlSent c n 3) (.peerOpen 2) (serverPeer c n) := by
    rw [← server_peer_eq n server]
    exact peer_step q4 (by rw [server_peer_eq n server]; exact q5.closed) (Or.inl server) provider2
      (by simp [controlSent, controlOpened]) credit2
  have un5 : ∀ a', Http3Engine.Step c (controlSent c n 3) (.peerOpen 2) a' → a' = serverPeer c n := by
    rw [← server_peer_eq n server]; exact peer_unique q4 (by rw [server_peer_eq n server]; exact q5)
  obtain ⟨s5, h5, rel5⟩ := take rel4 (ev := .PeerOpen 2#u64) rfl st5 un5 (fun _ => quiet_bounded q5 _)
  have q6 := quiet_server_typed c n
  have st6 : Http3Engine.Step c (serverPeer c n) (.prefix 2 0 false) (serverTyped c n) := by
    rw [← server_typed_eq c n]
    refine Or.inl ⟨q5.closed, ?_, _, _, .core _ (.prefix _ 2 0 false (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
      ⟨prefixRow, ?_, rfl, rfl⟩), Or.inl rfl, ?_⟩
    · simp only [Http3Engine.InputReady, q5.restart]; exact Or.inl server
    · simp [serverPeer, Http3Engine.putStream]
    · rw [server_typed_eq c n]; exact (close_quiet q6.closed).symm
  have un6 : ∀ a', Http3Engine.Step c (serverPeer c n) (.prefix 2 0 false) a' → a' = serverTyped c n :=
    quiet_unique q5 q6 (fun m hm => by cases hm; exact server_typed_eq c n) (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
  obtain ⟨s6, h6, rel6⟩ := take rel5 (ev := .Prefix 2#u64 0#u64 false) rfl st6 un6 (fun _ => quiet_bounded q6 _)
  -- SETTINGS
  have ready6 : Http3Engine.InputReady c (serverTyped c n)
      (.frame (2#u64).val (.settings exampleEntries) true false false) := by
    simp [Http3Engine.InputReady, q6.restart, server]
  obtain ⟨s7, h7, rel7, st7⟩ := frame_taken rel6 q6.closed 2#u64 (.Settings exampleSettings) true
    (x := false) (rp := false) example_settings_rel (server_typed_row c n) ⟨rfl, Or.inl rfl⟩ ready6
    (by rw [u2, server_settings_eq n server]; exact Or.inl (quiet_server_settings c n).closed)
    (by rw [u2, server_settings_eq n server]; exact quiet_bounded (quiet_server_settings c n) _)
  rw [u2, server_settings_eq n server] at rel7 st7
  -- MAX_PUSH_ID
  have q7 := quiet_server_settings c n
  have ready7 : Http3Engine.InputReady c (serverPeerSettings c n) (.frame (2#u64).val (.maxPushId 5) true false false) := by
    simp [Http3Engine.InputReady, q7.restart, server]
  obtain ⟨s8, h8, rel8, st8⟩ := frame_taken rel7 q7.closed 2#u64 (.MaxPushId 5#u64) true
    (x := false) (rp := false) max_push_five (server_settings_row c n) ⟨rfl, Or.inl rfl⟩ ready7
    (by rw [u2, server_push_eq n server]; exact Or.inl (quiet_server_push c n).closed)
    (by rw [u2, server_push_eq n server]; exact quiet_bounded (quiet_server_push c n) _)
  rw [u2, server_push_eq n server] at rel8 st8
  refine ⟨s6, s7, s8, takes_append t4 (.cons _ _ _ _ _ h5 (.cons _ _ _ _ _ h6 (.nil _))), rel6, h7, rel7, rfl,
    h8, rel8, ?_, rfl, ?_⟩
  · simp [serverPeerSettings, serverTyped, serverPeer, Http3Engine.putStream, controlSent, controlOpened,
      Http3Engine.initial]
  · exact run_append run4 (.cons _ _ _ _ _ st5 (.cons _ _ _ _ _ st6 (.cons _ _ _ _ _ st7
      (.cons _ _ _ _ _ st8 (.nil _)))))

/-! ## An unknown frame on a request stream -/

/-- A frame of unknown type 0x21 (not reserved, RFC 9114 section 7.2.8)
with 7 payload octets. -/
def unknownPayload : Http3Engine.Bytes := List.replicate 7 0

theorem unknown_rel : FrameRel (.Unknown 0x21#u64 7#u64) (.unknown 0x21 unknownPayload) :=
  ⟨unknownPayload, by simp [unknownPayload], by simp, by simp [Http3Engine.VarInt, Http3Spec.varintMax,
    Wire.Varint.max], by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max],
    Or.inr (by decide)⟩

/-- The server after the unknown frame on request stream `0`: 7 octets
counted. -/
def serverUnknown (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { serverOpened c n with unknownBytes := 7 }

theorem u0 : (0#u64 : U64).val = 0 := by simp

theorem server_unknown_eq {c : Http3Engine.Config} (n : Http3Engine.Negotiated) (room : 7 ≤ c.maximumUnknownBytes)
    (x rp : Bool) :
    Http3Engine.receiveFrame c (serverOpened c n) 0 (.unknown 0x21 unknownPayload) false x rp =
      serverUnknown c n := by
  have hs : (serverOpened c n).streams 0 = some requestRow := by simp [serverOpened, Http3Engine.putStream]
  rw [receive_request false x rp unknown_rel hs rfl rfl]
  have hu : Http3Engine.UnknownFrame 0x21 := by
    refine ⟨by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max], by decide, by decide⟩
  have hb : (serverOpened c n).unknownBytes = 0 := by
    simp [serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]
  simp [hu, Http3Engine.receiveUnknown, hb, room, unknownPayload, serverUnknown]

/-- A server takes a frame of unknown type 0x21 on request stream `0`; its 7
payload octets count toward the unknown-input limit. -/
theorem server_unknown_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (server : c.role = .server) (room : 7 ≤ c.maximumUnknownBytes)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s5 s6, Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
        .Drain 2#u64 0#u64, .PeerOpen 0#u64] s5 ∧ Rel c s5 (serverOpened c n) ∧
      Http3.handle s5 (.Frame 0#u64 (.Unknown 0x21#u64 7#u64) false) = ok (.Ok (), s6) ∧
      Rel c s6 (serverUnknown c n) ∧ (serverOpened c n).unknownBytes = 0 ∧ (serverUnknown c n).unknownBytes = 7 ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0, .peerOpen 0,
          .frame 0 (.unknown 0x21 unknownPayload) false false false]
        (serverUnknown c n) := by
  obtain ⟨o, ho, hs⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup attempted accepted
    remembered
  rw [started] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨_, _, _, scalar⟩ := hs
  obtain ⟨_, s4, _, _, _, t4, _, rel4, run4⟩ := control_run hc n setup attempted accepted remembered s started 3#u64
    (by simp [server]) (by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max])
  have q4 := quiet_sent c n 3
  have qo : Quiet (serverOpened c n) := quiet_put q4 0 requestRow
  have credit0 : Http3Engine.PeerOpenCredit c (controlSent c n 3) 0 := by
    simp [Http3Engine.PeerOpenCredit, Http3Engine.peerRowCount, Http3Engine.localStreamId, controlSent,
      controlOpened, server]
    exact Nat.lt_of_lt_of_le (by decide) (scalar.2.2.1 server).1
  have sto : Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) (serverOpened c n) := by
    rw [← server_request_eq n server]
    exact peer_step q4 (by rw [server_request_eq n server]; exact qo.closed) (Or.inl server)
      (by simp [Http3Engine.ProviderPeerStream, Http3Engine.ProviderStreamId, Http3Engine.VarInt,
        Http3Spec.varintMax, Wire.Varint.max, server])
      (by simp [controlSent, controlOpened]) credit0
  have uno : ∀ a', Http3Engine.Step c (controlSent c n 3) (.peerOpen 0) a' → a' = serverOpened c n := by
    rw [← server_request_eq n server]; exact peer_unique q4 (by rw [server_request_eq n server]; exact qo)
  obtain ⟨so, hso, relo⟩ := take rel4 (ev := .PeerOpen 0#u64) rfl sto uno (fun _ => quiet_bounded qo _)
  have hs0 : (serverOpened c n).streams (0#u64).val = some requestRow := by
    simp [serverOpened, Http3Engine.putStream]
  have readyo : Http3Engine.InputReady c (serverOpened c n)
      (.frame (0#u64).val (.unknown 0x21 unknownPayload) false false false) := by
    simp [Http3Engine.InputReady, qo.restart, server]
  have qu : Quiet (serverUnknown c n) :=
    ⟨qo.closed, qo.restart, qo.lower, qo.upper, qo.deferred, qo.feedback, qo.outstanding, qo.pushes, qo.sentGoaway⟩
  obtain ⟨s6, h6, rel6, st6⟩ := frame_taken relo qo.closed 0#u64 (.Unknown 0x21#u64 7#u64) false
    (x := false) (rp := false) unknown_rel hs0 ⟨rfl, Or.inr (Or.inl rfl)⟩ readyo
    (by rw [u0, server_unknown_eq n room]; exact Or.inl qu.closed)
    (by rw [u0, server_unknown_eq n room]; exact quiet_bounded qu _)
  rw [u0, server_unknown_eq n room] at rel6 st6
  refine ⟨so, s6, takes_append t4 (.cons _ _ _ _ _ hso (.nil _)), relo, h6, rel6, ?_, rfl,
    run_append run4 (.cons _ _ _ _ _ sto (.cons _ _ _ _ _ st6 (.nil _)))⟩
  simp [serverOpened, Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]

/-! ## Concrete engines -/

/-- The example client takes the server's SETTINGS, then GOAWAY. -/
theorem example_client_frames_run : ∃ (s s6 s7 s8 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧
    Http3.handle s6 (.Frame 3#u64 (.Settings exampleSettings) true) = ok (.Ok (), s7) ∧
    Rel Http3Engine.Examples.config s7 (clientSettings Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s7 (.Frame 3#u64 (.Goaway 0#u64) true) = ok (.Ok (), s8) ∧
    Rel Http3Engine.Examples.config s8 (clientGoaway Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s6, s7, s8, t, _, h7, rel7, _, _, _, h8, rel8, _⟩ := client_frames_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl rfl s hs
  exact ⟨s, s6, s7, s8, hs, t, h7, rel7, h8, rel8⟩

/-- The example client closes with H3_MISSING_SETTINGS on a GOAWAY before
SETTINGS. -/
theorem example_client_missing_run : ∃ (s s6 s7 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 2#u64,
      .Drain 2#u64 0#u64, .PeerOpen 3#u64, .Prefix 3#u64 0#u64 false] s6 ∧
    Http3.handle s6 (.Frame 3#u64 (.Goaway 0#u64) true) = ok (.Ok (), s7) ∧
    Rel Http3Engine.Examples.config s7 (clientMissing Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s6, s7, t, _, h7, rel7, _⟩ := client_missing_run exampleConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl s hs
  exact ⟨s, s6, s7, hs, t, h7, rel7⟩

/-- The example server takes the client's SETTINGS, then MAX_PUSH_ID 5. -/
theorem example_server_push_run : ∃ (s s6 s7 s8 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 2#u64, .Prefix 2#u64 0#u64 false] s6 ∧
    Http3.handle s6 (.Frame 2#u64 (.Settings exampleSettings) true) = ok (.Ok (), s7) ∧
    Http3.handle s7 (.Frame 2#u64 (.MaxPushId 5#u64) true) = ok (.Ok (), s8) ∧
    Rel serverConfig s8 (serverPush serverConfig Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s6, s7, s8, t, _, h7, _, _, h8, rel8, _⟩ := server_push_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl s hs
  exact ⟨s, s6, s7, s8, hs, t, h7, h8, rel8⟩

/-- The example server counts an unknown frame on request stream `0`. -/
theorem example_server_unknown_run : ∃ (s s5 s6 : Engine 110#usize 27#usize 16#usize),
    Http3.new 110#usize 27#usize 16#usize exampleServerConfig noSetup = ok (some s) ∧
    Takes s [.SendOpportunity, .Drain 1#u64 0#u64, .Opened ⟨0#u64, 0#u64, .Uni⟩ 3#u64,
      .Drain 2#u64 0#u64, .PeerOpen 0#u64] s5 ∧
    Http3.handle s5 (.Frame 0#u64 (.Unknown 0x21#u64 7#u64) false) = ok (.Ok (), s6) ∧
    Rel serverConfig s6 (serverUnknown serverConfig Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_server_new
  obtain ⟨s5, s6, t, _, h6, rel6, _⟩ := server_unknown_run exampleServerConfig_rel
    Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl
    (by simp [serverConfig, Http3Engine.Examples.config]) s hs
  exact ⟨s, s5, s6, hs, t, h6, rel6⟩

#print axioms client_frames_run
#print axioms client_missing_run
#print axioms server_push_run
#print axioms server_unknown_run
#print axioms example_client_frames_run
#print axioms example_client_missing_run
#print axioms example_server_push_run
#print axioms example_server_unknown_run

end Http3EngineRefines

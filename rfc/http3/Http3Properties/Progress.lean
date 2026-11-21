import Http3Properties.Satisfiable

set_option autoImplicit false

/-!
# HTTP/3: never stuck, and the progress RFC 9114 promises

The machines are the receiver (`step`, one verdict per event on a stream) and
the sender (`SendTransition` from `InitialSendState`).

Never stuck.
* Receiver (`receiver_never_stuck`): every verdict allows some outcome, so in
  every state and on every event the receiver has a permitted reaction:
  carrying on, the required (or a permitted) error, or rejecting the request
  or push it must reject.
* Sender (`startup_possible`): every endpoint in its initial state can open
  its control stream and send SETTINGS carrying exactly its own settings, as
  long as those are representable on the wire (values below 2^62, RFC 9000
  §16): clients, 0-RTT clients, servers, and servers that accepted 0-RTT.

Liveness.
* Startup completes (`startup_completes`): RFC 9114 §6.2.1 and §7.2.4 promise
  the control stream with SETTINGS "at the beginning of the connection"; the
  two actions reach `ConnectionSendOk`, and the endpoint that takes them at its
  first send opportunity meets `SettingsWithoutPeerData`, whatever peer data
  arrives. The premise holds: the default client and server meet it.
-/

namespace Http3Spec.Properties.Progress

open Http3Spec

/-! ## The receiver -/

/-- Every verdict allows some outcome (§8). -/
theorem verdict_has_outcome (v : Verdict) : ∃ o, Allowed v o := by
  by_cases ok : v.must = [] ∧ v.pushMust = [] ∧ v.mustReject = false
  · exact ⟨.ok, ok⟩
  · by_cases hm : v.must = []
    · by_cases hp : v.pushMust = []
      · have hr : v.mustReject = true := by
          cases h : v.mustReject
          · exact absurd ⟨hm, hp, h⟩ ok
          · rfl
        exact ⟨.reject none, hm, hp, Or.inl hr, fun _ h => by cases h⟩
      · obtain ⟨⟨pid, e⟩, he⟩ := List.exists_mem_of_ne_nil _ hp
        exact ⟨.connError e, Or.inr (Or.inr (Or.inl ⟨pid, List.mem_append_left _ he⟩))⟩
    · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hm
      cases e with
      | conn x => exact ⟨.connError x, Or.inl (List.mem_append_left _ he)⟩
      | stream x => exact ⟨.connError x, Or.inr (Or.inl (List.mem_append_left _ he))⟩

/-- §6, §7, §8: in every state, on every event, the receiver has a permitted
reaction. -/
theorem receiver_never_stuck (c : ConnState) (s : StreamState) (ev : Event) :
    ∃ o, Allowed (step c s ev) o :=
  verdict_has_outcome _

/-! ## The sender's startup -/

/-- The SETTINGS parameters that state a settings value exactly: the field
section size limit when there is one, and each QPACK setting when it is not
its default (§7.2.4.1; RFC 9204 §5). -/
def settingsOf (v : SettingsValues) : List Setting :=
  (match v.maxFieldSectionSize with | some n => [⟨SettingId.maxFieldSectionSize, n⟩] | none => []) ++
  (if v.qpackMaxTableCapacity = 0 then [] else [⟨SettingId.qpackMaxTableCapacity, v.qpackMaxTableCapacity⟩]) ++
  (if v.qpackBlockedStreams = 0 then [] else [⟨SettingId.qpackBlockedStreams, v.qpackBlockedStreams⟩])

theorem ofParams_settingsOf (v : SettingsValues) : SettingsValues.ofParams (settingsOf v) = v := by
  obtain ⟨m, q, b⟩ := v
  cases m <;> by_cases hq : q = 0 <;> by_cases hb : b = 0 <;>
    simp [settingsOf, SettingsValues.ofParams, lookupSetting, hq, hb, SettingId.maxFieldSectionSize,
      SettingId.qpackMaxTableCapacity, SettingId.qpackBlockedStreams]

/-- Settings values that fit a variable-length integer (RFC 9000 §16). -/
def Representable (v : SettingsValues) : Prop :=
  (∀ n, v.maxFieldSectionSize = some n → n < 2 ^ 62) ∧ v.qpackMaxTableCapacity < 2 ^ 62 ∧
    v.qpackBlockedStreams < 2 ^ 62

/-- The shortest encoding of a parameter list. -/
def paramBytes (ps : List Setting) : Bytes :=
  ps.flatMap fun s => (Wire.Varint.write s.id : Bytes) ++ (Wire.Varint.write s.value : Bytes)

theorem paramBytes_encoding : ∀ (ps : List Setting), (∀ s ∈ ps, s.id < 2 ^ 62 ∧ s.value < 2 ^ 62) →
    SettingsEncoding ps (paramBytes ps) ∧ (paramBytes ps).length ≤ 16 * ps.length
  | [], _ => ⟨.nil, by simp [paramBytes]⟩
  | s :: ps, h => by
    have hs := h s List.mem_cons_self
    obtain ⟨enc, len⟩ := paramBytes_encoding ps (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have l1 := Wire.Varint.write_length (α := UInt8) s.id
    have l2 := Wire.Varint.write_length (α := UInt8) s.value
    have t1 := Wire.Varint.minTag_lt s.id
    have t2 := Wire.Varint.minTag_lt s.value
    have p1 : 2 ^ Wire.Varint.minTag s.id ≤ 8 := by
      have : Wire.Varint.minTag s.id = 0 ∨ Wire.Varint.minTag s.id = 1 ∨ Wire.Varint.minTag s.id = 2 ∨
        Wire.Varint.minTag s.id = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    have p2 : 2 ^ Wire.Varint.minTag s.value ≤ 8 := by
      have : Wire.Varint.minTag s.value = 0 ∨ Wire.Varint.minTag s.value = 1 ∨
        Wire.Varint.minTag s.value = 2 ∨ Wire.Varint.minTag s.value = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_⟩
    · have := SettingsEncoding.cons (Wire.Varint.write_encodes s.id hs.1)
        (Wire.Varint.write_encodes s.value hs.2) enc
      simpa [paramBytes, List.flatMap_cons, List.append_assoc] using this
    · simp only [paramBytes, List.flatMap_cons, List.length_append, List.length_cons] at len ⊢
      rw [l1, l2]
      omega

/-- Representable settings values have a sendable SETTINGS frame stating them. -/
theorem settingsOf_sendable (v : SettingsValues) (h : Representable v) :
    SendableFrame (.settings (settingsOf v)) := by
  obtain ⟨hm, hq, hb⟩ := h
  have fits : ∀ s ∈ settingsOf v, s.id < 2 ^ 62 ∧ s.value < 2 ^ 62 := by
    intro s hs
    obtain ⟨m, q, b⟩ := v
    simp only at hm hq hb
    cases m <;> by_cases e1 : q = 0 <;> by_cases e2 : b = 0 <;>
      simp [settingsOf, e1, e2, SettingId.maxFieldSectionSize, SettingId.qpackMaxTableCapacity,
        SettingId.qpackBlockedStreams] at hs <;>
      rcases hs with rfl | rfl | rfl <;> simp_all
  obtain ⟨enc, len⟩ := paramBytes_encoding _ fits
  have count : (settingsOf v).length ≤ 3 := by
    obtain ⟨m, q, b⟩ := v
    cases m <;> by_cases e1 : q = 0 <;> by_cases e2 : b = 0 <;> simp [settingsOf, e1, e2]
  refine ⟨⟨_, _, _, paramBytes (settingsOf v), Wire.Varint.write_encodes FrameType.settings (by decide), enc,
    Wire.Varint.write_encodes _ (by omega), rfl⟩, ?_, ?_⟩
  · obtain ⟨m, q, b⟩ := v
    cases m <;> by_cases e1 : q = 0 <;> by_cases e2 : b = 0 <;>
      simp [settingsOf, e1, e2, hasDup, SettingId.maxFieldSectionSize, SettingId.qpackMaxTableCapacity,
        SettingId.qpackBlockedStreams]
  · intro s hs
    obtain ⟨m, q, b⟩ := v
    cases m <;> by_cases e1 : q = 0 <;> by_cases e2 : b = 0 <;>
      simp [settingsOf, e1, e2] at hs <;> rcases hs with rfl | rfl | rfl <;>
      simp [isReservedH2Setting, SettingId.maxFieldSectionSize, SettingId.qpackMaxTableCapacity,
        SettingId.qpackBlockedStreams]

/-- The 0-RTT check of §7.2.4.2 reads a SETTINGS frame only through the
values it states. -/
theorem violation_values {r a b : List Setting} (h : SettingsValues.ofParams a = SettingsValues.ofParams b) :
    zeroRttSettingsViolation r a = zeroRttSettingsViolation r b := by
  have m := congrArg SettingsValues.maxFieldSectionSize h
  have q := congrArg SettingsValues.qpackMaxTableCapacity h
  have k := congrArg SettingsValues.qpackBlockedStreams h
  simp only [SettingsValues.ofParams] at m q k
  simp only [zeroRttSettingsViolation, m, q, k]

theorem zeroRttOk_values {cur : SettingsValues} {rem : Option (List Setting)} {a b : List Setting}
    (h : SettingsValues.ofParams a = SettingsValues.ofParams b) (ok : ZeroRttSettingsOk cur rem a) :
    ZeroRttSettingsOk cur rem b := by
  have m : lookupSetting a SettingId.maxFieldSectionSize = lookupSetting b SettingId.maxFieldSectionSize :=
    congrArg SettingsValues.maxFieldSectionSize h
  obtain ⟨first, second⟩ := ok
  refine ⟨?_, fun v hv => m ▸ second v hv⟩
  cases rem with
  | some r => show zeroRttSettingsViolation r b = false; rw [← violation_values h]; exact first
  | none => show lookupSetting b SettingId.maxFieldSectionSize = none; rw [← m]; exact first

/-- §6.2.1, §7.2.4, §7.2.4.2: every endpoint in its initial state with
representable settings can open its control stream and send SETTINGS stating
its own settings first, reaching `ConnectionSendOk`. A server that accepted
0-RTT sends settings compatible with what the client remembered: its
acceptance (`CanAcceptZeroRtt`, required by `InitialSendState`) guarantees
some SETTINGS frame states its settings compatibly, and the check depends only
on the values stated. -/
theorem startup_possible (s : SendState) (init : InitialSendState s) (h : Representable s.settings) :
    SendTransitions s [.openControl, .control (.settings (settingsOf s.settings))]
      { s with controlOpened := true, controlSent := [.settings (settingsOf s.settings)] } ∧
    ConnectionSendOk { s with controlOpened := true, controlSent := [.settings (settingsOf s.settings)] } := by
  refine ⟨?_, rfl, _, _, rfl⟩
  refine SendTransitions.cons (mid := { s with controlOpened := true }) ⟨init.1, rfl⟩ ?_
  refine SendTransitions.cons ⟨rfl, ⟨rfl, settingsOf_sendable _ h, fun _ => rfl, fun e => absurd init.2.1 e,
    by simp [Frame.type, FrameType.settings, FrameType.data],
    by simp [Frame.type, FrameType.settings, FrameType.headers],
    by simp [Frame.type, FrameType.settings, FrameType.pushPromise],
    ofParams_settingsOf _, ?_⟩, ?_⟩ (SendTransitions.nil _)
  · intro _ rem accepted
    obtain ⟨-, -, ps, hps, ok⟩ := init.2.2.2.2.2.2.2.2.2.2.2.2 rem accepted
    exact zeroRttOk_values (by rw [hps, ofParams_settingsOf]) ok
  · simp [SendState.afterFrame, init.2.1]

/-- Liveness of startup: the endpoint that takes these two actions at its
first send opportunity meets `SettingsWithoutPeerData`, whatever peer data
arrives. -/
theorem startup_completes (s : SendState) (init : InitialSendState s) (h : Representable s.settings) :
    SettingsWithoutPeerData (fun _ trace => ∀ n, trace n =
      ⟨true, true, { s with controlOpened := true, controlSent := [.settings (settingsOf s.settings)] }⟩) :=
  Exchange.settings_at_start _ (startup_possible s init h).2

/-- The premises hold: the default client and the default server. -/
example : InitialSendState ({ role := .client } : SendState) ∧ Representable ({} : SettingsValues) ∧
    InitialSendState ({ role := .server } : SendState) := by
  refine ⟨Exchange.initial _, ⟨fun _ h => (by cases h), by decide, by decide⟩, Exchange.initial _⟩

/-- The premises hold for a server that accepted 0-RTT from a client that
remembered a field section limit of 100, advertising 200 itself. -/
def zeroRttServer : SendState where
  role := .server
  settings := { maxFieldSectionSize := some 200 }
  zeroRttAccepted := some (some [⟨0x06, 100⟩])

example : InitialSendState zeroRttServer ∧
    Representable ({ maxFieldSectionSize := some 200 } : SettingsValues) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => (by cases h), ?_⟩,
    fun n h => (by cases h; decide), by decide, by decide⟩
  intro rem h
  cases h
  refine ⟨rfl, by decide, [⟨0x06, 200⟩], by decide, by decide, ?_⟩
  rintro v ⟨⟩
  decide

end Http3Spec.Properties.Progress

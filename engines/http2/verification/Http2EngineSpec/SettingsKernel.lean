import Http2EngineSpec.HpackMemory
import Http2EngineSpec.Refines
import Http2EngineSpec.Histories

namespace Http2Spec.Interface.SettingsMemory

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open HpackMemory

abbrev Limit : Nat := 2 ^ 32 - 1

/-- The SETTINGS state that may later produce HPACK context instructions. -/
structure Within (c : Connection) : Prop where
  header : c.localSettings.headerTableSize ≤ Limit
  pending : ∀ v ∈ c.unacked, v.headerTableSize ≤ Limit
  instructions : ∀ entries ∈ c.unackedEntries, SettingsWithin Limit entries
  waiting : ∀ v, c.waiting = some v → v.headerTableSize ≤ Limit
  peerFrame : c.peerSettings.maxFrameSize ≤ MaxFrame
  metadata : Histories.SettingsBounded c

def EventWithin : Event → Prop
  | .encoderSettings entries | .decoderSettings entries => SettingsWithin Limit entries
  | _ => True

def MessageWithin : Message → Prop
  | .settings entries => SettingsWithin Limit entries
  | _ => True

def Good (r : Output × Connection) : Prop :=
  Within r.2 ∧ ∀ event ∈ r.1.events, EventWithin event

theorem settings_nil : SettingsWithin Limit [] := by intro entry member; cases member

theorem settings_append (a b : List Http2Spec.Setting)
    (ha : SettingsWithin Limit a) (hb : SettingsWithin Limit b) :
    SettingsWithin Limit (a ++ b) := by
  intro entry member
  rcases List.mem_append.mp member with member | member
  · exact ha entry member
  · exact hb entry member

theorem entries_within (role : Role) (v : Settings) (h : v.headerTableSize ≤ Limit) :
    SettingsWithin Limit (Entries role v) := by
  cases role <;> cases concurrent : v.maxConcurrentStreams <;>
    cases headers : v.maxHeaderListSize <;>
    simp [SettingsWithin, Entries, concurrent, headers, h]

theorem valid_header (v : Settings) (h : v.Valid = true) : v.headerTableSize ≤ Limit := by
  simp only [Settings.Valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have := h.1.1.2
  change v.headerTableSize ≤ 4294967295
  omega

theorem Within.same {c next : Connection} (h : Within c)
    (header : next.localSettings = c.localSettings) (pending : next.unacked = c.unacked)
    (entries : next.unackedEntries = c.unackedEntries) (waiting : next.waiting = c.waiting)
    (times : next.settingsSentAt = c.settingsSentAt := by rfl)
    (limit : next.settingsLimit = c.settingsLimit := by rfl)
    (frame : next.peerSettings.maxFrameSize = c.peerSettings.maxFrameSize := by rfl) :
    Within next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [header] using h.header
  · simpa [pending] using h.pending
  · simpa [entries] using h.instructions
  · simpa [waiting] using h.waiting
  · simpa [frame] using h.peerFrame
  · exact h.metadata.same pending times entries limit waiting

/-- RFC 9113 section 6.5.3: a written frame's timer starting changes only
    the stamps. -/
theorem Within.stamp {c : Connection} (h : Within c) (s : State) :
    Within (stampWritten s c) :=
  ⟨h.header, h.pending, h.instructions, h.waiting, h.peerFrame, h.metadata.stamp s⟩

theorem Within.put {c : Connection} (h : Within c) (id : Nat) (s : Stream) :
    Within (Put c id s) := h.same rfl rfl rfl rfl

theorem Within.establish {c : Connection} (h : Within c) (id : Nat) (s : Stream) :
    Within (Establish c id s) := by
  unfold Establish
  split <;> exact h.same rfl rfl rfl rfl

theorem Within.debit {c : Connection} (h : Within c) (d : Direction) (m : Message) :
    Within (DebitConnection c d m) := by
  cases m <;> simp only [DebitConnection]
  all_goals repeat' split
  all_goals exact h.same rfl rfl rfl rfl

theorem Within.discard {c : Connection} (h : Within c) (m : Message) :
    Within (DiscardData c m) := by
  cases m <;> simp only [DiscardData]
  all_goals exact h.same rfl rfl rfl rfl

theorem good_quiet (c : Connection) (h : Within c) (out : Output) (empty : out.events = []) :
    Good (out, c) := by
  exact ⟨h, by simp [empty]⟩

theorem good_ite {p : Prop} [Decidable p] {a b : Output × Connection}
    (ha : p → Good a) (hb : ¬p → Good b) : Good (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

theorem good_mk (o : Output) (c : Connection) (h : Within c)
    (events : ∀ event ∈ o.events, EventWithin event) : Good (o, c) := ⟨h, events⟩

theorem good_fail (c : Connection) (e : ErrorCode) (h : Within c) : Good (Fail c e) := by
  refine ⟨h.same rfl rfl rfl rfl, ?_⟩
  intro event member
  simp only [Fail, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
    or_false] at member
  rcases member with (rfl | ⟨id, _, rfl⟩) | ⟨id, _, rfl⟩ <;> trivial

theorem good_reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool)
    (h : Within c) : Good (Reset c id e send) := by
  refine ⟨?_, ?_⟩
  · apply Within.establish
    exact h.same rfl rfl rfl rfl
  ·
    intro event member
    simp only [Reset] at member
    repeat' split at member
    all_goals
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member
      rcases member with rfl | rfl <;> trivial

theorem applySetting_within (c next : Connection) (entry : Http2Spec.Setting)
    (h : Within c) (applied : ApplySetting c entry = .ok next) : Within next := by
  cases entry <;> simp only [ApplySetting] at applied
  all_goals repeat' split at applied
  all_goals first
    | cases applied
  all_goals first
    | exact h.same rfl rfl rfl rfl
    | refine ⟨h.header, h.pending, h.instructions, h.waiting, ?_,
        h.metadata.same rfl rfl rfl rfl rfl⟩
  all_goals
    simp_all only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_lt]

theorem applySettings_within (c next : Connection) (entries : List Http2Spec.Setting)
    (h : Within c) (applied : ApplySettings c entries = .ok next) : Within next := by
  induction entries generalizing c with
  | nil => cases applied; exact h
  | cons entry rest ih =>
    simp only [ApplySettings] at applied
    cases first : ApplySetting c entry with
    | error e => simp [first] at applied
    | ok mid =>
      simp only [first] at applied
      exact ih mid (applySetting_within c mid entry h first) applied

theorem good_receiveSettings (c : Connection) (entries : List Http2Spec.Setting)
    (h : Within c) (within : SettingsWithin Limit entries) :
    Good (ReceiveSettings c entries) := by
  unfold ReceiveSettings
  cases applied : ApplySettings c entries with
  | error e => exact good_fail c e h
  | ok next =>
    refine ⟨applySettings_within c next entries h applied, ?_⟩
    intro event member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · trivial
    · exact within

theorem good_receiveAck (c : Connection) (h : Within c) : Good (ReceiveAck c) := by
  unfold ReceiveAck
  cases pending : c.unacked with
  | nil => exact good_quiet c h {} rfl
  | cons v rest =>
    have header := h.pending v (by simp [pending])
    have remaining : ∀ w ∈ rest, w.headerTableSize ≤ Limit :=
      fun w member => h.pending w (by simp [pending, member])
    have entries : ∀ xs ∈ c.unackedEntries.drop 1, SettingsWithin Limit xs :=
      fun xs member => h.instructions xs (List.mem_of_mem_drop member)
    have head : SettingsWithin Limit (c.unackedEntries.headD []) := by
      cases instructions : c.unackedEntries with
      | nil => exact settings_nil
      | cons xs rest => exact h.instructions xs (by simp [instructions])
    cases waiting : c.waiting with
    | none => exact ⟨⟨header, remaining, entries, by simp [LocalWindow, waiting], h.peerFrame,
        by simpa only [ReceiveAck, pending, waiting] using Histories.ack_settings_bounded c h.metadata⟩,
        by intro event member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
           rcases member with rfl | rfl; trivial; exact head⟩
    | some w =>
      rw [h.metadata.waiting] at waiting
      cases waiting

theorem good_receiveGoaway (c : Connection) (last : Nat) (e : ErrorCode) (h : Within c) :
    Good (ReceiveGoaway c last e) := by
  refine ⟨h.same rfl rfl rfl rfl, ?_⟩
  intro event member
  simp only [ReceiveGoaway, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at member
  rcases member with rfl | ⟨id, _, rfl⟩ <;> trivial

macro "settings_split" : tactic => `(tactic| repeat' (apply good_ite <;> intro _))

macro "settings_events" : tactic => `(tactic| (
  intro event member
  repeat' split at member
  all_goals simp_all [EventWithin]
  all_goals done))

set_option maxHeartbeats 2000000 in
theorem good_acceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : Within c) (message : MessageWithin m) : Good (AcceptFrame c d id m) := by
  unfold AcceptFrame
  dsimp only [Id.run, Pure.pure]
  apply good_ite <;> intro zero
  · cases m <;> dsimp only <;> settings_split
    all_goals first
      | exact good_receiveGoaway c _ _ h
      | exact good_receiveSettings c _ h message
      | exact good_receiveAck c h
      | (refine good_mk _ _ h ?_; settings_events)
      | (refine good_mk _ _ (h.same rfl rfl rfl rfl) ?_; settings_events)
      | (refine good_mk _ _ ?_ ?_
         · split <;> exact h.same rfl rfl rfl rfl
         · settings_events)
  · cases m <;> dsimp only <;> settings_split
    all_goals first
      | exact good_reset c id _ (d == .send) h
      | (refine good_mk _ _ h ?_; settings_events)
      | (refine good_mk _ _ (h.put id _) ?_; settings_events)
      | (refine good_mk _ _ (h.establish _ _) ?_; settings_events)
      | (refine good_mk _ _ ((h.debit d _).discard _) ?_; settings_events)
      | (refine good_mk _ _ ((h.debit d _).establish id _) ?_
         settings_events)

theorem Good.put {o : Output} {c : Connection} (h : Good (o, c)) (id : Nat) (s : Stream) :
    Good (o, Put c id s) := ⟨h.1.put id s, h.2⟩

theorem good_closed (ch : Choice) (c : Connection) (id : Nat) (m : Message)
    (h : Within c) (message : MessageWithin m) : Good (Closed ch c id m) := by
  unfold Closed
  generalize choice : (if ClosedPermitted c id m ch.closed then ch.closed else ClosedDefault c id m) = p
  cases p
  · exact good_acceptFrame c .receive id m h message
  · exact good_quiet _ ((h.debit .receive m).discard m |>.put id _) _ rfl
  · exact good_fail c _ h
  · exact good_fail c _ h

theorem good_handleFrame (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : Within c) (message : MessageWithin m) : Good (HandleFrame ch c d id m) := by
  unfold HandleFrame
  dsimp only
  apply good_ite <;> intro _
  · exact good_fail c _ h
  apply good_ite <;> intro _
  · exact good_quiet _ ((h.debit d m).discard m) _ rfl
  cases error : FrameError c d id m with
  | none =>
    apply good_ite <;> intro _
    · exact good_closed ch c id m h message
    · exact good_acceptFrame c d id m h message
  | some fault =>
    cases fault with
    | blocked => exact good_quiet c h {} rfl
    | connection e => exact good_fail c e h
    | stream e =>
      cases m <;> dsimp only <;> settings_split
      all_goals first
        | exact good_fail c _ h
        | exact good_reset _ id _ true ((h.debit d _).discard _)

theorem good_protocolFault (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (h : Within c) : Good (ProtocolFault ch c id last) := by
  unfold ProtocolFault
  dsimp only
  apply good_ite <;> intro _
  · exact good_closed ch c id (.headers last) h trivial
  apply good_ite <;> intro _
  · exact good_fail c .protocolError h
  apply good_ite <;> intro _
  · let opened := Establish c id { Lookup c id with
      state := Finish .opened .receive last
      sendWindow := c.peerSettings.initialWindowSize
      recvWindow := c.localSettings.initialWindowSize
      requested := true }
    have ho : Within opened := h.establish id _
    exact good_reset opened id .protocolError true ho
  · exact good_reset c id .protocolError true h

theorem good_malformedHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (h : Within c) : Good (MalformedHeaders ch c id last) := by
  unfold MalformedHeaders
  apply good_ite <;> intro _
  · exact good_quiet c h _ rfl
  cases error : FrameError c .receive id (.headers last) with
  | none => exact good_protocolFault ch c id last h
  | some fault => exact good_handleFrame ch c .receive id (.headers last) h trivial

theorem good_malformedPromise (ch : Choice) (c : Connection) (id promised : Nat)
    (h : Within c) : Good (MalformedPromise ch c id promised) := by
  unfold MalformedPromise
  dsimp only
  generalize result : HandleFrame ch c .receive id (.pushPromise promised) = r
  obtain ⟨o, next⟩ := r
  have good := good_handleFrame ch c .receive id (.pushPromise promised) h trivial
  rw [result] at good
  dsimp only at good ⊢
  settings_split
  all_goals first
    | exact good
    | exact good_fail next _ good.1
    | exact good_reset next promised _ true good.1

theorem good_informational (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (status : Nat) (h : Within c) : Good (Informational ch c id last status) := by
  unfold Informational
  dsimp only
  apply good_ite <;> intro _
  · exact good_quiet c h _ rfl
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id last h
  · cases error : FrameError c .receive id (.headers false) with
    | some fault => exact good_handleFrame ch c .receive id (.headers false) h trivial
    | none =>
      apply good_ite <;> intro _
      · exact good_closed ch c id (.headers false) h trivial
      · refine ⟨h.put id _, ?_⟩
        simp [EventWithin]

theorem good_sized (ch : Choice) (c : Connection) (id : Nat) (last : Bool) (n : Nat)
    (h : Within c) : Good (Sized ch c id last n) := by
  unfold Sized
  dsimp only
  apply good_ite <;> intro _
  · exact good_handleFrame ch c .receive id (.headers last) h trivial
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id last h
  · generalize result : HandleFrame ch c .receive id (.headers last) = r
    obtain ⟨o, next⟩ := r
    have good := good_handleFrame ch c .receive id (.headers last) h trivial
    rw [result] at good
    dsimp only at good ⊢
    apply good_ite <;> intro _
    · exact good.put id _
    · exact good

theorem settingValue_header (p : Setting) (n : Nat)
    (converted : settingValue p = .headerTableSize n) : n = p.value := by
  unfold settingValue at converted
  split at converted <;> cases converted
  rfl

theorem settingValues_within (entries : List Setting)
    (widths : entries.all (fun p => p.id < 2 ^ 16 && p.value < 2 ^ 32) = true) :
    SettingsWithin Limit (entries.map settingValue) := by
  intro entry member
  obtain ⟨p, inEntries, rfl⟩ := List.mem_map.mp member
  have width := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp widths p inEntries)).2
  cases converted : settingValue p <;> try trivial
  case headerTableSize n =>
    have same := settingValue_header p n converted
    subst n
    change p.value ≤ 4294967295
    simp only [decide_eq_true_eq] at width
    omega

theorem advertised_header (role : Role) (entries : List Http2Spec.Setting)
    (v next : Settings) (base : v.headerTableSize ≤ Limit)
    (within : SettingsWithin Limit entries)
    (advertised : Interface.advertised role v entries = some next) : next.headerTableSize ≤ Limit := by
  induction entries generalizing v with
  | nil => cases advertised; exact base
  | cons entry rest ih =>
    have tail : SettingsWithin Limit rest := fun x member => within x (by simp [member])
    cases entry with
    | headerTableSize n =>
      simp only [Interface.advertised, Option.bind_some] at advertised
      exact ih { v with headerTableSize := n } (within (.headerTableSize n) (by simp)) tail advertised
    | enablePush n =>
      simp only [Interface.advertised] at advertised
      split at advertised
      · cases advertised
      · exact ih { v with enablePush := n == 1 } base tail
          (by simpa only [Option.bind_some] using advertised)
    | initialWindowSize n =>
      simp only [Interface.advertised] at advertised
      split at advertised
      · cases advertised
      · exact ih { v with initialWindowSize := n } base tail
          (by simpa only [Option.bind_some] using advertised)
    | maxFrameSize n =>
      simp only [Interface.advertised] at advertised
      split at advertised
      · cases advertised
      · exact ih { v with maxFrameSize := n } base tail
          (by simpa only [Option.bind_some] using advertised)
    | maxConcurrentStreams n =>
      simp only [Interface.advertised, Option.bind_some] at advertised
      exact ih { v with maxConcurrentStreams := some n } base tail advertised
    | maxHeaderListSize n =>
      simp only [Interface.advertised, Option.bind_some] at advertised
      exact ih { v with maxHeaderListSize := some n } base tail advertised
    | unknown id n =>
      simp only [Interface.advertised, Option.bind_some] at advertised
      exact ih _ base tail advertised

theorem good_sendSettings (c : Connection) (entries : List Setting) (h : Within c) :
    Good (sendSettings c entries) := by
  unfold sendSettings
  dsimp only
  cases result : advertised c.role (c.unacked.getLast?.getD c.localSettings)
      (entries.map settingValue) with
  | none => exact good_quiet c h {} rfl
  | some next =>
    apply good_ite <;> intro condition
    · exact good_quiet c h {} rfl
    · have widths : entries.all (fun p => p.id < 2 ^ 16 && p.value < 2 ^ 32) = true := by
        by_cases widths : entries.all (fun p => p.id < 2 ^ 16 && p.value < 2 ^ 32) = true
        · exact widths
        · have bad := Bool.eq_false_iff.mpr widths
          simp only [bad, Bool.not_false, Bool.or_true, Bool.true_or] at condition
          exact False.elim (condition trivial)
      have within := settingValues_within entries widths
      have previous : (c.unacked.getLast?.getD c.localSettings).headerTableSize ≤ Limit := by
        cases last : c.unacked.getLast? with
        | none => exact h.header
        | some value => exact h.pending value (List.mem_of_getLast? last)
      have nextBound := advertised_header c.role (entries.map settingValue) _ next previous within result
      refine ⟨⟨h.header, ?_, ?_, h.waiting, h.peerFrame, ?_⟩, ?_⟩
      · intro value member
        rcases List.mem_append.mp member with member | member
        · exact h.pending value member
        · simpa using List.mem_singleton.mp member ▸ nextBound
      · intro xs member
        rcases List.mem_append.mp member with member | member
        · exact h.instructions xs member
        · cases List.mem_singleton.mp member
          exact within
      · simpa only [sendSettings, result, condition, ↓reduceIte] using
          Histories.send_settings_bounded c entries h.metadata h.peerFrame
      · simp

theorem good_update {out : Output} {next : Connection} {guard : Bool} {id : Nat} {stream : Stream}
    (good : Good (out, next)) :
    Good (if guard then (out, next) else (out, Put next id stream)) := by
  split
  · exact good
  · exact good.put id stream

theorem good_put_if {out : Output} {next : Connection} {guard : Bool} {id : Nat} {stream : Stream}
    (good : Good (out, next)) :
    Good (if guard then (out, Put next id stream) else (out, next)) := by
  split
  · exact good.put id stream
  · exact good

theorem good_semanticHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool)
    (fields : Fields) (h : Within c) : Good (SemanticHeaders ch c id last fields) := by
  cases fields <;> simp only [SemanticHeaders]
  all_goals first
    | exact good_malformedHeaders ch c id last h
    | skip
  case request head connect length =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last h
    · apply good_update
      cases length with
      | none => exact good_handleFrame ch c .receive id (.headers last) h trivial
      | some n => exact good_sized ch c id last n h
  case response status length =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last h
    apply good_ite <;> intro _
    · exact good_informational ch c id last status h
    apply good_update
    apply good_ite <;> intro _
    · exact good_handleFrame ch c .receive id (.headers last) h trivial
    · cases length with
      | none => exact good_handleFrame ch c .receive id (.headers last) h trivial
      | some n => exact good_sized ch c id last n h
  case trailers pseudo =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last h
    · exact good_handleFrame ch c .receive id (.headers last) h trivial

theorem good_sendHeaders (c : Connection) (id : Nat) (last : Bool) (fields : Fields)
    (h : Within c) : Good (SendHeaders c id last fields) := by
  have sendGood (length : Option Nat) (empty tunnel : Bool) :
      Good (if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
        let (out, next) := HandleFrame {} c .send id (.headers last)
        if out.wire.isEmpty then (out, next) else
          (out, Put next id { Lookup next id with
            sendDeclared := if empty || tunnel then none else length.map capLength
            sendNoContent := empty, tunnel := tunnel })) := by
    apply good_ite <;> intro _
    · exact good_quiet c h {} rfl
    · have good := good_handleFrame {} c .send id (.headers last) h trivial
      cases result : HandleFrame {} c .send id (.headers last) with
      | mk out next =>
        rw [result] at good
        exact good_update good
  cases fields <;> simp only [SendHeaders]
  all_goals first | exact good_quiet c h {} rfl | skip
  case request head connect length =>
    apply good_ite <;> intro _
    · exact good_quiet c h {} rfl
    · apply good_update
      exact sendGood length false false
  case response status length =>
    apply good_ite <;> intro _
    · exact good_quiet c h {} rfl
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact good_quiet c h {} rfl
      · exact good_handleFrame {} c .send id (.interim status) h trivial
    apply good_ite <;> intro _
    · exact good_quiet c h {} rfl
    · exact sendGood length
        (!( (Lookup c id).connectRequested && status < 300) &&
          ((Lookup c id).headRequested || status == 204 || status == 304))
        ((Lookup c id).connectRequested && status < 300)
  case trailers pseudo =>
    apply good_ite <;> intro _
    · exact good_quiet c h {} rfl
    · exact good_handleFrame {} c .send id (.headers last) h trivial

theorem good_complete (ch : Choice) (c : Connection) (id : Nat) (block : Block)
    (fields : Fields) (h : Within c) : Good (Complete ch c id block fields) := by
  cases block <;> cases fields <;> simp only [Complete]
  all_goals first
    | exact good_quiet c h {} rfl
    | exact good_handleFrame ch c .receive id _ h trivial
    | exact good_sized ch c id _ _ h
    | exact good_informational ch c id _ _ h
    | exact good_malformedHeaders ch c id _ h
    | exact good_malformedPromise ch c id _ h
    | exact good_semanticHeaders ch c id _ _ h
    | skip
  apply good_ite <;> intro _
  · exact good_malformedPromise ch c id _ h
  · apply good_put_if
    exact good_handleFrame ch c .receive id _ h trivial

theorem good_assemble (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : Within c) (message : MessageWithin m) : Good (Assemble ch c d id m) := by
  unfold Assemble
  apply good_ite <;> intro _
  · exact good_handleFrame {} c d id m h message
  · cases block : c.block <;> cases m <;> dsimp only
    all_goals repeat' first
      | exact good_fail c _ h
      | exact good_quiet c h {} rfl
      | exact good_reset c id .protocolError true h
      | (apply good_informational; exact h)
      | (apply good_handleFrame; exact h; exact message)
      | (apply good_complete; exact h.same rfl rfl rfl rfl)
      | (refine good_mk _ _ (h.same rfl rfl rfl rfl) ?_; settings_events)
      | (apply good_ite <;> intro _)
      | split

theorem good_sizeError (ch : Choice) (c : Connection) (id : Nat) (fault : SizeFault)
    (h : Within c) : Good (SizeError ch c id fault) := by
  unfold SizeError
  dsimp only
  all_goals repeat' first
    | exact good_fail c _ h
    | exact good_reset _ id _ true ((h.debit .receive _).discard _)
    | exact good_quiet _ (((h.debit .receive _).discard _).put id _) _ rfl
    | exact good_quiet _ ((h.debit .receive _).discard _) _ rfl
    | (apply good_ite <;> intro _)

theorem good_shutdown (c : Connection) (last : Nat) (h : Within c) :
    Good (Shutdown c last) := by
  refine ⟨h.same rfl rfl rfl rfl, ?_⟩
  intro event member
  obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
  trivial

theorem good_transportLost (c : Connection) (h : Within c) : Good (TransportLost c) := by
  refine ⟨h.same rfl rfl rfl rfl, ?_⟩
  intro event member
  simp only [TransportLost, List.mem_append, List.mem_cons, List.not_mem_nil,
    List.mem_map, or_false] at member
  rcases member with rfl | ⟨id, _, rfl⟩ <;> trivial

/-- The typed adapter sends its actual entries through sendSettings rather
    than the legacy snapshot-only settings constructor. -/
def KernelWithin : Http2Spec.Input → Prop
  | .frame _ _ message => MessageWithin message
  | .settings _ => False
  | _ => True

set_option maxHeartbeats 2000000 in
theorem good_advance (ch : Choice) (c : Connection) (input : Http2Spec.Input)
    (h : Within c) (within : KernelWithin input) : Good (Advance ch c input) := by
  classical
  unfold Advance
  apply good_ite <;> intro _
  · exact good_quiet c h {} rfl
  · cases input <;> dsimp only
    all_goals repeat' first
      | contradiction
      | (apply good_assemble; exact h.same rfl rfl rfl rfl; exact within)
      | exact good_fail c _ h
      | exact good_sizeError ch c _ _ h
      | exact good_quiet c h {} rfl
      | exact good_shutdown c _ h
      | exact good_transportLost c h
      | (apply good_sendHeaders; exact h)
      | exact good_mk _ _ (h.same rfl rfl rfl rfl) (good_transportLost c h).2
      | (refine good_mk _ _ (h.same rfl rfl rfl rfl) ?_; settings_events)
      | exact good_reset c _ _ true h
      | (apply good_ite <;> intro _)
      | split

def FrameWithin : Frame → Prop
  | .settings _ entries => SettingsWithin Limit (entries.map settingValue)
  | _ => True

theorem canonical_frame_within (f : Frame)
    (canonical : Http2.decodeFrame f.header f.payload = some f) : FrameWithin f := by
  cases f <;> try trivial
  case settings ack entries =>
    apply settingValues_within
    rw [List.all_eq_true]
    intro entry member
    have width := Refines.canonical_settings_widths ack entries canonical entry member
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact width

theorem good_receive_post (before : Connection) {out : Output} {next : Connection}
    (good : Good (out, next)) :
    Good (if next.failure.isSome || reservedCount next ≤ before.reservedLimit then (out, next) else
      match (next.streams.keys next.remoteHigh).filter
        (fun id => (next.streams id).state == .reservedRemote &&
          (before.streams id).state != .reservedRemote) with
      | [] => (out, next)
      | id :: _ =>
        let (r, final) := Reset next id .enhanceYourCalm true
        ({ wire := out.wire ++ r.wire,
           events := out.events.filter (fun e => match e with
             | .promised child _ => child != id | _ => true) ++ r.events,
           processFields := out.processFields }, final)) := by
  apply good_ite <;> intro _
  · exact good
  · split
    · exact good
    · rename_i id rest found
      have reset := good_reset next id .enhanceYourCalm true good.1
      refine ⟨reset.1, ?_⟩
      intro event member
      rcases List.mem_append.mp member with old | fresh
      · exact good.2 event (List.mem_of_mem_filter old)
      · exact reset.2 event fresh

theorem good_receive (ch : Choice) (s : State) (f : Frame) (decoded : Option (List Field))
    (h : Within s.engine) (within : FrameWithin f) : Good (receive ch s f decoded) := by
  unfold receive
  dsimp only
  apply good_receive_post s.engine
  apply good_ite <;> intro _
  · exact good_fail s.engine .compressionError h
  · apply good_advance
    · exact h
    · cases f with
      | settings ack entries =>
        cases ack <;> dsimp only [received, KernelWithin, MessageWithin]
        · exact within
        · trivial
      | continuation id complete bytes =>
        cases block : s.engine.block with
        | none => simp [received, block, KernelWithin, MessageWithin]
        | some b => cases b <;> simp [received, block, KernelWithin, MessageWithin]
      | data id last padding data => trivial
      | headers id last complete padding priority bytes => trivial
      | priority id priority => trivial
      | rstStream id code => trivial
      | pushPromise id complete padding promised bytes => trivial
      | ping ack bytes => cases ack <;> trivial
      | goaway last code bytes => trivial
      | windowUpdate id more => trivial
      | unknown type flags id bytes => trivial

theorem good_receiveChecked (ch : Choice) (s : State) (f : Frame)
    (decoded : Option (List Field)) (h : Within s.engine) :
    Good (receiveChecked ch s f decoded) := by
  unfold receiveChecked
  dsimp only
  apply good_ite <;> intro checked
  · have canonical : Http2.decodeFrame f.header f.payload = some f := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
      exact checked.2
    exact good_receive ch s f decoded h (canonical_frame_within f canonical)
  · repeat' split
    all_goals apply good_advance <;> first | exact h | trivial

/-- The kernel result inside baseAdvance, extracted only for projection
    proofs. The following equalities check it against the actual transition. -/
noncomputable def kernelResult (ch : Choice) (s : State) (input : Input) : Output × Connection :=
  let c := s.engine
  match input with
  | .receive f decoded => receiveChecked ch s f decoded
  | .sendHeaders id last fs => Advance {} c (.sendHeaders id last (classify c true id false fs))
  | .sendData id last padding data =>
    if padding.all (fun p => p.length < 256 && p.all (· == 0)) then
      Advance {} c (.frame .send id (.data data.length (paddingSize padding) last)) else ({}, c)
  | .pushPromise id p fs =>
    if classify c true id true fs == .malformed || !validPromise s fs then ({}, c) else
    let (o, next) := Advance {} c (.frame .send id (.pushPromise p))
    if o.wire.contains (.frame id (.pushPromise p)) then
      (o, Put next p { next.streams p with headRequested := one fs ":method" == some (ascii "HEAD") })
    else (o, next)
  | .priority id p => if p.dependency ≤ MaxWindow && p.weight < 256 then
      Advance {} c (.frame .send id (.priority p.dependency)) else ({}, c)
  | .windowUpdate id n => Advance {} c (.frame .send id (.windowUpdate n))
  | .reset id e => if codeValid e then Advance {} c (.frame .send id (.reset e)) else ({}, c)
  | .ping bytes => if bytes.length == 8 then Advance {} c (.frame .send 0 (.ping (pingKey bytes))) else ({}, c)
  | .extension .. => ({}, c)
  | .settings entries => sendSettings c entries
  | .deliver id n => Advance {} c (.deliver id n)
  | .endStream id => Advance {} c (.endStream id)
  | .closed id => Advance {} c (.closed id)
  | .tick ms => Advance {} c (.tick ms)
  | .rttEstimate ms => ({}, { c with rtt := ms })
  | .settingsTimeout => Advance {} c .settingsTimeout
  | .shutdown last => Advance {} c (.shutdown last)
  | .finish => Advance {} c .finish
  | .terminate => Advance {} c .terminate
  | .transportLost => Advance {} c .transportLost
  | .tunnelConnected id => Advance {} c (.tunnelConnected id)
  | .tunnelFailed id => Advance {} c (.tunnelFailed id)
  | .frameSizeError id fault => Advance ch c (.sizeError id fault)
  | .decoderError e => Advance {} c (.connectionError (if codeValid e then e else .internalError))
  | .compressionFailure => Advance {} c (.connectionError .compressionError)
  | .drainWire => ({}, stampWritten s c)
  | .drainEvent | .drainFields => ({}, c)

theorem kernelResult_engine (ch : Choice) (s : State) (input : Input) :
    (baseAdvance ch s input).engine = (kernelResult ch s input).2 := rfl

theorem good_kernelResult (ch : Choice) (s : State) (input : Input) (h : Within s.engine) :
    Good (kernelResult ch s input) := by
  cases input <;> dsimp only [kernelResult]
  all_goals repeat' first
    | exact good_quiet _ h {} rfl
    | exact good_quiet _ (h.same rfl rfl rfl rfl) {} rfl
    | exact good_quiet _ (h.stamp s) {} rfl
    | (refine good_mk _ _ ?_ (by simp); exact h.same rfl rfl rfl rfl)
    | (apply good_sendSettings; exact h)
    | (apply good_receiveChecked; exact h)
    | (apply good_advance; exact h; trivial)
    | (apply good_put_if; apply good_advance; exact h; trivial)
    | (apply good_ite <;> intro _)

theorem notice_event (s : State) (input : Input) (event : Event) :
    (notice s input event).event = event := by cases event <;> rfl

def StateWithin (s : State) : Prop :=
  Within s.engine ∧ ∀ note ∈ s.events, NoticeWithin Limit note

theorem baseAdvance_event_parts (ch : Choice) (s : State) (input : Input) :
    ∃ trailers : List Notice,
      (baseAdvance ch s input).events =
        (if input == .drainEvent then s.events.drop 1 else s.events) ++
        (kernelResult ch s input).1.events.map (notice s input) ++ trailers ∧
      ∀ note ∈ trailers, (match note.event with | .trailers _ => True | _ => False) := by
  refine ⟨(match input with
    | .receive (.headers id true true _ _ _) (some fs) |
      .receive (.continuation id true _) (some fs) =>
      if (Lookup s.engine id).recvPhase == .body &&
          (Lookup (kernelResult ch s input).2 id).recvPhase == .ended &&
          !(Lookup (kernelResult ch s input).2 id).failed &&
          (kernelResult ch s input).2.failure.isNone &&
          classify s.engine false id false fs == .trailers false then
        [Notice.mk (.trailers id) (some (applicationFields fs)) []] else []
    | _ => []), rfl, ?_⟩
  cases input <;> (try dsimp only)
  all_goals repeat' first
    | trivial
    | contradiction
    | (intro note member; cases member; done)
    | (intro note member; simp only [List.mem_singleton] at member; subst note; trivial)
    | split

theorem baseAdvance_within (ch : Choice) (s : State) (input : Input) (h : StateWithin s) :
    StateWithin (baseAdvance ch s input) := by
  have kernel := good_kernelResult ch s input h.1
  refine ⟨kernelResult_engine ch s input ▸ kernel.1, ?_⟩
  obtain ⟨trailers, parts, onlyTrailers⟩ := baseAdvance_event_parts ch s input
  intro note member
  rw [parts] at member
  rcases List.mem_append.mp member with member | member
  · rcases List.mem_append.mp member with old | fresh
    · split at old
      · exact h.2 note (List.mem_of_mem_drop old)
      · exact h.2 note old
    · obtain ⟨event, inKernel, rfl⟩ := List.mem_map.mp fresh
      have within := kernel.2 event inKernel
      unfold NoticeWithin
      rw [notice_event]
      cases event <;> exact within
  · have trailer := onlyTrailers note member
    cases event : note.event <;> simp_all [NoticeWithin]

#print axioms good_advance
#print axioms good_sendSettings
#print axioms good_receiveChecked
#print axioms baseAdvance_within

end Http2Spec.Interface.SettingsMemory


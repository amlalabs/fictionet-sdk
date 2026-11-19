import Http2EngineSpec.Histories
import Http2EngineSpec.SettingsMemory
import Http2EngineSpec.SettingsPending

namespace Http2Spec.Interface.PingMemory

variable {budget : Nat}

/-- Native PING metadata, including the association between each outstanding
    opaque value and its closed-stream snapshot. The constructor's outstanding
    SETTINGS budget is preserved alongside the histories. -/
structure Within (limit : Nat) (c : Connection) : Prop where
  bounded : Histories.PingsBounded c limit
  aligned : c.pingClosed.map (·.1) = c.pings
  configured : c.settingsLimit = budget

local notation "Within" => Http2Spec.Interface.PingMemory.Within (budget := budget)

def Good (limit : Nat) (r : Output × Connection) : Prop := Within limit r.2

local notation "Good" => Http2Spec.Interface.PingMemory.Good (budget := budget)

/-- Only sending a PING takes a new snapshot. Other frame helpers may create
    stream records before admission, but cannot enlarge PING metadata. -/
def Needs (limit : Nat) (c : Connection) : Message → Prop
  | .ping _ => stored c ≤ limit
  | _ => True

theorem Within.same {limit : Nat} {c next : Connection} (h : Within limit c)
    (pings : next.pings = c.pings) (snapshots : next.pingClosed = c.pingClosed)
    (configured : next.settingsLimit = c.settingsLimit := by rfl) :
    Within limit next :=
  ⟨h.bounded.same pings snapshots, by simpa [pings, snapshots] using h.aligned,
    configured.trans h.configured⟩

theorem Within.put {limit : Nat} {c : Connection} (h : Within limit c)
    (id : Nat) (stream : Stream) : Within limit (Put c id stream) := h.same rfl rfl

theorem Within.establish {limit : Nat} {c : Connection} (h : Within limit c)
    (id : Nat) (stream : Stream) : Within limit (Establish c id stream) := by
  unfold Establish
  split <;> exact h.same rfl rfl

theorem Within.debit {limit : Nat} {c : Connection} (h : Within limit c)
    (d : Direction) (m : Message) : Within limit (DebitConnection c d m) := by
  cases m <;> simp only [DebitConnection]
  all_goals repeat' split
  all_goals exact h.same rfl rfl

theorem Within.discard {limit : Nat} {c : Connection} (h : Within limit c)
    (m : Message) : Within limit (DiscardData c m) := by
  cases m <;> simp only [DiscardData]
  all_goals exact h.same rfl rfl

theorem good_ite {limit : Nat} {p : Prop} [Decidable p] {a b : Output × Connection}
    (ha : p → Good limit a) (hb : ¬p → Good limit b) : Good limit (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

theorem good_fail (limit : Nat) (c : Connection) (code : ErrorCode) (h : Within limit c) :
    Good limit (Fail c code) := h.same rfl rfl

theorem good_reset (limit : Nat) (c : Connection) (id : Nat) (code : ErrorCode)
    (send : Bool) (h : Within limit c) : Good limit (Reset c id code send) := by
  apply Within.establish
  exact h.same rfl rfl

theorem applySetting_within (limit : Nat) (c next : Connection) (entry : Http2Spec.Setting)
    (h : Within limit c) (applied : ApplySetting c entry = .ok next) : Within limit next := by
  cases entry <;> simp only [ApplySetting] at applied
  all_goals repeat' split at applied
  all_goals cases applied
  all_goals exact h.same rfl rfl

theorem applySettings_within (limit : Nat) (c next : Connection)
    (entries : List Http2Spec.Setting) (h : Within limit c)
    (applied : ApplySettings c entries = .ok next) : Within limit next := by
  induction entries generalizing c with
  | nil => cases applied; exact h
  | cons entry rest ih =>
    simp only [ApplySettings] at applied
    cases first : ApplySetting c entry with
    | error code => simp [first] at applied
    | ok mid =>
      simp only [first] at applied
      exact ih mid (applySetting_within limit c mid entry h first) applied

theorem good_receiveSettings (limit : Nat) (c : Connection)
    (entries : List Http2Spec.Setting) (h : Within limit c) :
    Good limit (ReceiveSettings c entries) := by
  unfold ReceiveSettings
  cases applied : ApplySettings c entries with
  | error code => exact good_fail limit c code h
  | ok next => exact applySettings_within limit c next entries h applied

theorem good_receiveAck (limit : Nat) (c : Connection) (h : Within limit c) :
    Good limit (ReceiveAck c) := by
  unfold ReceiveAck
  cases pending : c.unacked with
  | nil => exact h
  | cons value rest => cases waiting : c.waiting <;> exact h.same rfl rfl

theorem good_sendSettings (limit : Nat) (c : Connection) (entries : List Setting)
    (h : Within limit c) : Good limit (sendSettings c entries) := by
  unfold sendSettings
  dsimp only
  split
  · exact h
  · split <;> exact h.same rfl rfl

theorem sent_within (limit : Nat) (c : Connection) (opaqueData : Nat)
    (h : Within limit c) (streams : stored c ≤ limit) :
    Within limit { c with
      pings := Recent (c.pings ++ [opaqueData])
      pingClosed := (c.pingClosed ++ [(opaqueData, Histories.ClosedSnapshot c)]).drop
        ((c.pingClosed ++ [(opaqueData, Histories.ClosedSnapshot c)]).length - PingLimit) } := by
  refine ⟨?_, ?_, h.configured⟩
  · simpa [HandleFrame, control_not_ignored, FrameError, AcceptFrame, MaxWindow,
      Histories.ClosedSnapshot] using Histories.ping_sent_bounded c opaqueData limit h.bounded streams
  · have lengths : c.pingClosed.length = c.pings.length := by
      simpa using congrArg List.length h.aligned
    simp [Recent, Admission.keepRecent, List.map_drop, h.aligned, lengths]

theorem acknowledged_within (limit : Nat) (c : Connection) (opaqueData : Nat)
    (rows : Records Stream) (h : Within limit c) (present : opaqueData ∈ c.pings) :
    Within limit { c with
      pings := c.pings.erase opaqueData
      pingClosed := c.pingClosed.eraseP (fun p => p.1 == opaqueData)
      streams := rows } := by
  have bounded := Histories.ping_ack_bounded c opaqueData limit h.bounded
  rw [(ping_ack_matches (ch := {}) c opaqueData).1 present] at bounded
  refine ⟨bounded.same rfl rfl, ?_, h.configured⟩
  change (c.pingClosed.eraseP (fun p => p.1 == opaqueData)).map (·.1) = c.pings.erase opaqueData
  rw [List.erase_eq_eraseP', ← h.aligned, List.eraseP_map]
  rfl

macro "ping_split" : tactic => `(tactic| repeat' (apply good_ite <;> intro _))

set_option maxHeartbeats 2000000 in
theorem good_acceptFrame (limit : Nat) (c : Connection) (d : Direction) (id : Nat)
    (m : Message) (h : Within limit c) (needs : Needs limit c m) :
    Good limit (AcceptFrame c d id m) := by
  unfold AcceptFrame
  dsimp only [Id.run, Pure.pure]
  apply good_ite <;> intro zero
  · cases m <;> dsimp only
    case ping value =>
      cases d with
      | receive => exact h
      | send => exact sent_within limit c value h needs
    case pingAck value =>
      apply good_ite <;> intro present
      · exact acknowledged_within limit c value _ h present
      · exact h
    case windowUpdate more =>
      cases d <;> exact h.same rfl rfl
    all_goals first
      | exact good_receiveSettings limit c _ h
      | exact good_receiveAck limit c h
      | exact h.same rfl rfl
  · cases m <;> dsimp only <;> ping_split
    all_goals first
      | exact good_reset limit c id _ (d == .send) h
      | exact h
      | exact h.put id _
      | exact h.establish _ _
      | exact (h.debit d _).establish _ _
      | (cases d <;> exact h.same rfl rfl)

theorem good_closed (limit : Nat) (ch : Choice) (c : Connection) (id : Nat) (m : Message)
    (h : Within limit c) (needs : Needs limit c m) : Good limit (Closed ch c id m) := by
  unfold Closed
  generalize choice :
    (if ClosedPermitted c id m ch.closed then ch.closed else ClosedDefault c id m) = policy
  cases policy
  · exact good_acceptFrame limit c .receive id m h needs
  · exact ((h.debit .receive m).discard m).put id _
  · exact good_fail limit c _ h
  · exact good_fail limit c _ h

theorem good_handleFrame (limit : Nat) (ch : Choice) (c : Connection) (d : Direction)
    (id : Nat) (m : Message) (h : Within limit c) (needs : Needs limit c m) :
    Good limit (HandleFrame ch c d id m) := by
  unfold HandleFrame
  dsimp only
  apply good_ite <;> intro _
  · exact good_fail limit c _ h
  apply good_ite <;> intro _
  · exact (h.debit d m).discard m
  cases error : FrameError c d id m with
  | none =>
    apply good_ite <;> intro _
    · exact good_closed limit ch c id m h needs
    · exact good_acceptFrame limit c d id m h needs
  | some fault =>
    cases fault with
    | blocked => exact h
    | connection code => exact good_fail limit c code h
    | stream code =>
      cases m <;> dsimp only <;> ping_split
      all_goals first
        | exact good_fail limit c _ h
        | exact good_reset limit _ id _ true ((h.debit d _).discard _)

theorem Good.put {limit : Nat} {out : Output} {c : Connection}
    (h : Good limit (out, c)) (id : Nat) (stream : Stream) :
    Good limit (out, Put c id stream) := Within.put h id stream

theorem good_protocolFault (limit : Nat) (ch : Choice) (c : Connection)
    (id : Nat) (last : Bool) (h : Within limit c) :
    Good limit (ProtocolFault ch c id last) := by
  unfold ProtocolFault
  dsimp only
  apply good_ite <;> intro _
  · exact good_closed limit ch c id (.headers last) h trivial
  apply good_ite <;> intro _
  · exact good_fail limit c .protocolError h
  apply good_ite <;> intro _
  · apply good_reset
    exact h.establish id _
  · exact good_reset limit c id .protocolError true h

theorem good_malformedHeaders (limit : Nat) (ch : Choice) (c : Connection)
    (id : Nat) (last : Bool) (h : Within limit c) :
    Good limit (MalformedHeaders ch c id last) := by
  unfold MalformedHeaders
  apply good_ite <;> intro _
  · exact h
  cases error : FrameError c .receive id (.headers last) with
  | none => exact good_protocolFault limit ch c id last h
  | some fault => exact good_handleFrame limit ch c .receive id (.headers last) h trivial

theorem good_malformedPromise (limit : Nat) (ch : Choice) (c : Connection)
    (id promised : Nat) (h : Within limit c) :
    Good limit (MalformedPromise ch c id promised) := by
  unfold MalformedPromise
  dsimp only
  generalize result : HandleFrame ch c .receive id (.pushPromise promised) = r
  obtain ⟨out, next⟩ := r
  have good := good_handleFrame limit ch c .receive id (.pushPromise promised) h trivial
  rw [result] at good
  dsimp only at good ⊢
  ping_split
  all_goals first
    | exact good
    | exact good_fail limit next _ good
    | exact good_reset limit next promised _ true good

theorem good_informational (limit : Nat) (ch : Choice) (c : Connection)
    (id : Nat) (last : Bool) (status : Nat) (h : Within limit c) :
    Good limit (Informational ch c id last status) := by
  unfold Informational
  dsimp only
  apply good_ite <;> intro _
  · exact h
  apply good_ite <;> intro _
  · exact good_malformedHeaders limit ch c id last h
  · cases error : FrameError c .receive id (.headers false) with
    | some fault => exact good_handleFrame limit ch c .receive id (.headers false) h trivial
    | none =>
      apply good_ite <;> intro _
      · exact good_closed limit ch c id (.headers false) h trivial
      · exact h.put id _

theorem good_sized (limit : Nat) (ch : Choice) (c : Connection)
    (id : Nat) (last : Bool) (size : Nat) (h : Within limit c) :
    Good limit (Sized ch c id last size) := by
  unfold Sized
  dsimp only
  apply good_ite <;> intro _
  · exact good_handleFrame limit ch c .receive id (.headers last) h trivial
  apply good_ite <;> intro _
  · exact good_malformedHeaders limit ch c id last h
  · generalize result : HandleFrame ch c .receive id (.headers last) = r
    obtain ⟨out, next⟩ := r
    have good := good_handleFrame limit ch c .receive id (.headers last) h trivial
    rw [result] at good
    dsimp only at good ⊢
    apply good_ite <;> intro _
    · exact good.put id _
    · exact good

theorem good_update {limit : Nat} {out : Output} {next : Connection}
    {guard : Bool} {id : Nat} {stream : Stream} (good : Good limit (out, next)) :
    Good limit (if guard then (out, next) else (out, Put next id stream)) := by
  split
  · exact good
  · exact good.put id stream

theorem good_put_if {limit : Nat} {out : Output} {next : Connection}
    {guard : Bool} {id : Nat} {stream : Stream} (good : Good limit (out, next)) :
    Good limit (if guard then (out, Put next id stream) else (out, next)) := by
  split
  · exact good.put id stream
  · exact good

theorem good_semanticHeaders (limit : Nat) (ch : Choice) (c : Connection)
    (id : Nat) (last : Bool) (fields : Fields) (h : Within limit c) :
    Good limit (SemanticHeaders ch c id last fields) := by
  cases fields <;> simp only [SemanticHeaders]
  all_goals try exact good_malformedHeaders limit ch c id last h
  case request head connect length =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders limit ch c id last h
    · apply good_update
      cases length with
      | none => exact good_handleFrame limit ch c .receive id (.headers last) h trivial
      | some size => exact good_sized limit ch c id last size h
  case response status length =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders limit ch c id last h
    apply good_ite <;> intro _
    · exact good_informational limit ch c id last status h
    apply good_update
    apply good_ite <;> intro _
    · exact good_handleFrame limit ch c .receive id (.headers last) h trivial
    · cases length with
      | none => exact good_handleFrame limit ch c .receive id (.headers last) h trivial
      | some size => exact good_sized limit ch c id last size h
  case trailers pseudo =>
    apply good_ite <;> intro _
    · exact good_malformedHeaders limit ch c id last h
    · exact good_handleFrame limit ch c .receive id (.headers last) h trivial

theorem good_sendHeaders (limit : Nat) (c : Connection) (id : Nat) (last : Bool)
    (fields : Fields) (h : Within limit c) : Good limit (SendHeaders c id last fields) := by
  have sendGood (length : Option Nat) (empty tunnel : Bool) :
      Good limit (if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
        let (out, next) := HandleFrame {} c .send id (.headers last)
        if out.wire.isEmpty then (out, next) else
          (out, Put next id { Lookup next id with
            sendDeclared := if empty || tunnel then none else length.map capLength
            sendNoContent := empty, tunnel := tunnel })) := by
    apply good_ite <;> intro _
    · exact h
    · have good := good_handleFrame limit {} c .send id (.headers last) h trivial
      cases result : HandleFrame {} c .send id (.headers last) with
      | mk out next =>
        rw [result] at good
        exact good_update good
  cases fields <;> simp only [SendHeaders]
  all_goals try exact h
  case request head connect length =>
    apply good_ite <;> intro _
    · exact h
    · apply good_update
      exact sendGood length false false
  case response status length =>
    apply good_ite <;> intro _
    · exact h
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact h
      · exact good_handleFrame limit {} c .send id (.interim status) h trivial
    apply good_ite <;> intro _
    · exact h
    · exact sendGood length
        (!((Lookup c id).connectRequested && status < 300) &&
          ((Lookup c id).headRequested || status == 204 || status == 304))
        ((Lookup c id).connectRequested && status < 300)
  case trailers pseudo =>
    apply good_ite <;> intro _
    · exact h
    · exact good_handleFrame limit {} c .send id (.headers last) h trivial

theorem good_complete (limit : Nat) (ch : Choice) (c : Connection) (id : Nat)
    (block : Block) (fields : Fields) (h : Within limit c) :
    Good limit (Complete ch c id block fields) := by
  cases block <;> cases fields <;> simp only [Complete]
  all_goals try first
    | exact h
    | exact good_handleFrame limit ch c .receive id _ h trivial
    | exact good_sized limit ch c id _ _ h
    | exact good_informational limit ch c id _ _ h
    | exact good_malformedHeaders limit ch c id _ h
    | exact good_malformedPromise limit ch c id _ h
    | exact good_semanticHeaders limit ch c id _ _ h
  apply good_ite <;> intro _
  · exact good_malformedPromise limit ch c id _ h
  · apply good_put_if
    exact good_handleFrame limit ch c .receive id _ h trivial

theorem good_assemble (limit : Nat) (ch : Choice) (c : Connection) (d : Direction)
    (id : Nat) (m : Message) (h : Within limit c) (needs : Needs limit c m) :
    Good limit (Assemble ch c d id m) := by
  unfold Assemble
  apply good_ite <;> intro _
  · exact good_handleFrame limit {} c d id m h needs
  · cases block : c.block <;> cases m <;> dsimp only
    all_goals repeat' first
      | exact good_fail limit c _ h
      | exact h
      | exact h.same rfl rfl
      | exact good_reset limit c id .protocolError true h
      | (apply good_informational; exact h)
      | (apply good_handleFrame; exact h; exact needs)
      | (apply good_complete; exact h.same rfl rfl)
      | (apply good_ite <;> intro _)
      | split

theorem good_sizeError (limit : Nat) (ch : Choice) (c : Connection) (id : Nat)
    (fault : SizeFault) (h : Within limit c) : Good limit (SizeError ch c id fault) := by
  unfold SizeError
  dsimp only
  all_goals repeat' first
    | exact good_fail limit c _ h
    | exact good_reset limit _ id _ true ((h.debit .receive _).discard _)
    | exact (((h.debit .receive _).discard _).put id _)
    | (apply good_ite <;> intro _)

def InputNeeds (limit : Nat) (c : Connection) : Http2Spec.Input → Prop
  | .frame _ _ message => Needs limit c message
  | _ => True

set_option maxHeartbeats 2000000 in
theorem good_advance (limit : Nat) (ch : Choice) (c : Connection)
    (input : Http2Spec.Input) (h : Within limit c) (needs : InputNeeds limit c input) :
    Good limit (Advance ch c input) := by
  classical
  unfold Advance
  apply good_ite <;> intro _
  · exact h
  · cases input <;> dsimp only
    all_goals repeat' first
      | (apply good_assemble; exact h.same rfl rfl; exact needs)
      | exact good_fail limit c _ h
      | exact good_sizeError limit ch c _ _ h
      | exact h
      | exact h.same rfl rfl
      | (apply good_sendHeaders; exact h)
      | exact good_reset limit c _ _ true h
      | (apply good_ite <;> intro _)
      | split

#print axioms good_advance

theorem good_receive_post (limit : Nat) (before : Connection)
    {out : Output} {next : Connection} (good : Good limit (out, next)) :
    Good limit (if next.failure.isSome || reservedCount next ≤ before.reservedLimit then
      (out, next) else
      match (next.streams.keys next.remoteHigh).filter
          (fun id => (next.streams id).state == .reservedRemote &&
            (before.streams id).state != .reservedRemote) with
      | [] => (out, next)
      | id :: _ =>
        let (reset, final) := Reset next id .enhanceYourCalm true
        ({ wire := out.wire ++ reset.wire,
           events := out.events.filter (fun event => match event with
             | .promised child _ => child != id | _ => true) ++ reset.events,
           processFields := out.processFields }, final)) := by
  apply good_ite <;> intro _
  · exact good
  · split
    · exact good
    · exact good_reset limit next _ .enhanceYourCalm true good

theorem good_receive (limit : Nat) (ch : Choice) (s : State) (frame : Frame)
    (decoded : Option (List Field)) (h : Within limit s.engine)
    (streams : stored s.engine ≤ limit) : Good limit (receive ch s frame decoded) := by
  unfold receive
  dsimp only
  apply good_receive_post limit s.engine
  apply good_ite <;> intro _
  · exact good_fail limit s.engine .compressionError h
  · apply good_advance
    · exact h
    · cases frame with
      | settings ack entries => cases ack <;> trivial
      | continuation id complete bytes =>
        cases block : s.engine.block with
        | none => trivial
        | some value => cases value <;> trivial
      | ping ack bytes => cases ack <;> first | exact streams | trivial
      | data id last padding bytes => trivial
      | headers id last complete padding priority bytes => trivial
      | priority id priority => trivial
      | rstStream id code => trivial
      | pushPromise id complete padding promised bytes => trivial
      | goaway last code bytes => trivial
      | windowUpdate id more => trivial
      | unknown type flags id bytes => trivial

theorem good_receiveChecked (limit : Nat) (ch : Choice) (s : State) (frame : Frame)
    (decoded : Option (List Field)) (h : Within limit s.engine)
    (streams : stored s.engine ≤ limit) : Good limit (receiveChecked ch s frame decoded) := by
  unfold receiveChecked
  dsimp only
  apply good_ite <;> intro _
  · exact good_receive limit ch s frame decoded h streams
  · repeat' split
    all_goals apply good_advance <;> first | exact h | trivial

theorem good_kernelResult (limit : Nat) (ch : Choice) (s : State) (input : Input)
    (h : Within limit s.engine) (streams : stored s.engine ≤ limit) :
    Good limit (SettingsMemory.kernelResult ch s input) := by
  cases input <;> dsimp only [SettingsMemory.kernelResult]
  all_goals repeat' first
    | exact h
    | exact h.same rfl rfl
    | (apply good_sendSettings; exact h)
    | (apply good_receiveChecked; exact h; exact streams)
    | (apply good_advance; exact h; first | exact streams | trivial)
    | (apply good_put_if; apply good_advance; exact h; trivial)
    | (apply good_ite <;> intro _)

theorem baseAdvance_within (limit : Nat) (ch : Choice) (s : State) (input : Input)
    (h : Within limit s.engine) (streams : stored s.engine ≤ limit) :
    Within limit (baseAdvance ch s input).engine := by
  rw [SettingsMemory.kernelResult_engine]
  exact good_kernelResult limit ch s input h streams

theorem state_ite {limit : Nat} {p : Prop} [Decidable p] {a b : State}
    (ha : p → Within limit a.engine) (hb : ¬p → Within limit b.engine) :
    Within limit (if p then a else b).engine := by
  split <;> first | apply ha; assumption | apply hb; assumption

theorem attempted_within (limit : Nat) (options : Options) (s : State) (input : Input)
    (h : Within limit s.engine) (streams : stored s.engine ≤ limit) :
    Within limit (attempted options s input).engine := by
  classical
  unfold attempted
  split
  all_goals try exact baseAdvance_within limit options.receiver s _ h streams
  try dsimp only
  apply state_ite <;> intro _
  · exact h
  · let safeBatch : State :=
      if (SettingsMemory.paddingErrorFor options input || SettingsMemory.overloadedFor s input) &&
          s.engine.failure.isNone && !s.engine.transportClosed then
        { s with
          engine := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).2
          wire := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.wire.map (transmission input)
          events := (Fail s.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.events.map (fun event => Notice.mk event none [])
          processFields := [] }
      else baseAdvance options.receiver { s with wire := [], events := [], processFields := [] } input
    have safe : Within limit safeBatch.engine := by
      dsimp only [safeBatch]
      apply state_ite <;> intro _
      · exact good_fail limit s.engine _ h
      · exact baseAdvance_within limit options.receiver
          { s with wire := [], events := [], processFields := [] } input h streams
    exact safe.same rfl rfl

theorem overflowed_within (limit : Nat) (s : State) (h : Within limit s.engine) :
    Within limit (overflowed s).engine := h.same rfl rfl

theorem proposed_within (limit : Nat) (options : Options) (s : State) (input : Input)
    (h : Within limit s.engine) (streams : stored s.engine ≤ limit) :
    Within limit (proposed options s input).engine := by
  unfold proposed
  repeat' apply state_ite <;> intro _
  all_goals first
    | exact overflowed_within limit s h
    | exact h
    | exact attempted_within limit options s input h streams

theorem advance_within (limit : Nat) (options : Options) (s : State) (input : Input)
    (h : Within limit s.engine) (streams : stored s.engine ≤ limit) :
    Within limit (advance options s input).engine := by
  unfold advance
  split
  · exact (proposed_within limit options s input h streams).same rfl rfl
  · exact h

theorem start_within (cfg : Config) (s : State) (started : cfg.start = some s) :
    Http2Spec.Interface.PingMemory.Within (budget := cfg.outstandingSettingsLimit)
      cfg.storedStreamLimit s.engine := by
  refine ⟨Histories.start_pings_bounded cfg s started, ?_, ?_⟩
  all_goals
    unfold Config.start initial at started
    split at started
    · cases started
      rfl
    · cases started

/-- Every typed transition preserves native PING allocation and association.
    The stream snapshot bound is derived from the reachable memory theorem,
    rather than assumed as an engine obligation or a final theorem premise. -/
theorem reachable_pings_within {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    Http2Spec.Interface.PingMemory.Within (budget := cfg.outstandingSettingsLimit)
      cfg.storedStreamLimit (engine.view state).engine := by
  induction reachable with
  | start state started =>
    have view := obligations.start cfg
    rw [started] at view
    exact start_within cfg (engine.view state) view.symm
  | step state input reachable before =>
    obtain ⟨options, _, advanced⟩ := obligations.step cfg state input reachable
    rw [← advanced]
    exact advance_within cfg.storedStreamLimit options (engine.view state) input before
      (Memory.memory_bound engine obligations cfg state reachable).1

/-- Native outstanding values, snapshot descriptors, each snapshot's stored
    identifiers and their association all obey their actual configured bounds. -/
theorem reachable_ping_counts {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.pings.length ≤ PingLimit ∧
    (engine.view state).engine.pingClosed.length ≤ PingLimit ∧
    (∀ snapshot ∈ (engine.view state).engine.pingClosed,
      snapshot.2.length ≤ cfg.storedStreamLimit) ∧
    (engine.view state).engine.pingClosed.map (·.1) = (engine.view state).engine.pings := by
  have native := reachable_pings_within engine obligations cfg state reachable
  exact ⟨native.bounded.pings, native.bounded.snapshots, native.bounded.streams, native.aligned⟩

/-- The native SETTINGS budget used by its metadata bound is exactly the
    constructor's trusted configuration, after every typed transition. -/
theorem reachable_settings_limit {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.settingsLimit = cfg.outstandingSettingsLimit :=
  (reachable_pings_within engine obligations cfg state reachable).configured

/-- Project the native SETTINGS theorem into configuration terms while
    retaining timestamp and original-entry-list alignment. RFC 9113 section
    6.5.3: there is at most one timer per unacknowledged frame, and on an
    open connection every unacknowledged frame without one is still queued
    for the transport (`SettingsPending.reachable_timed`). -/
theorem reachable_settings_counts {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.unacked.length ≤ cfg.outstandingSettingsLimit ∧
    (engine.view state).engine.settingsSentAt.length ≤ (engine.view state).engine.unacked.length ∧
    ((engine.view state).engine.failure = none →
      (engine.view state).engine.transportClosed = false →
      (engine.view state).engine.unacked.length - (engine.view state).engine.settingsSentAt.length ≤
        ((engine.view state).wire.filter SettingsPending.ownSettings).length) ∧
    (engine.view state).engine.unackedEntries.length = (engine.view state).engine.unacked.length ∧
    (∀ entries ∈ (engine.view state).engine.unackedEntries, 6 * entries.length ≤ MaxFrame) := by
  obtain ⟨frames, times, entries, sizes⟩ :=
    SettingsMemory.reachable_settings_counts engine obligations cfg state reachable
  rw [reachable_settings_limit engine obligations cfg state reachable] at frames
  exact ⟨frames, times, SettingsPending.reachable_timed engine obligations cfg state reachable,
    entries, sizes⟩

theorem snapshot_sum_le (limit : Nat) (snapshots : List (Nat × List Nat))
    (bound : ∀ snapshot ∈ snapshots, snapshot.2.length ≤ limit) :
    (snapshots.map (fun snapshot => snapshot.2.length)).sum ≤ snapshots.length * limit := by
  induction snapshots with
  | nil => simp
  | cons snapshot rest ih =>
    have head := bound snapshot (by simp)
    have tail := ih (fun next member => bound next (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Traversing all native PING values, snapshot descriptors and stored
    snapshot identifiers is bounded by configuration, independent of how
    many PINGs the connection has sent or how long the peer withholds ACKs. -/
theorem reachable_ping_work {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.pings.length + (engine.view state).engine.pingClosed.length +
      ((engine.view state).engine.pingClosed.map (fun snapshot => snapshot.2.length)).sum ≤
        PingLimit * (cfg.storedStreamLimit + 2) := by
  have native := (reachable_pings_within engine obligations cfg state reachable).bounded
  have snapshots := snapshot_sum_le cfg.storedStreamLimit _ native.streams
  have payload := snapshots.trans (Nat.mul_le_mul_right cfg.storedStreamLimit native.snapshots)
  have values := native.pings
  have descriptors := native.snapshots
  simp only [PingLimit] at values descriptors payload ⊢
  omega

#print axioms advance_within
#print axioms reachable_pings_within
#print axioms reachable_ping_counts
#print axioms reachable_settings_limit
#print axioms reachable_settings_counts
#print axioms reachable_ping_work

end Http2Spec.Interface.PingMemory

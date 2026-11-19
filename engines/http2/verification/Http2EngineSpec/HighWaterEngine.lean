import Http2EngineSpec.HighWater
import Http2EngineSpec.SettingsMemory

namespace Http2Spec.HighWater

theorem update {before next : Connection} {out : Output} {guard : Bool}
    {id : Nat} {stream : Stream} (mono : Mono before next) :
    Mono before (if guard then (out, next) else (out, Put next id stream)).2 := by
  split
  · exact mono
  · exact mono.put id stream

theorem put_if {before next : Connection} {out : Output} {guard : Bool}
    {id : Nat} {stream : Stream} (mono : Mono before next) :
    Mono before (if guard then (out, Put next id stream) else (out, next)).2 := by
  split
  · exact mono.put id stream
  · exact mono

theorem semanticHeaders (choice : Choice) (c : Connection) (id : Nat) (last : Bool)
    (fields : Fields) : Mono c (SemanticHeaders choice c id last fields).2 := by
  cases fields <;> simp only [SemanticHeaders]
  all_goals try exact malformedHeaders choice c id last
  case request head connect length =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    · apply update
      cases length with
      | none => exact handleFrame choice c .receive id (.headers last)
      | some size => exact sized choice c id last size
  case response status length =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    apply branch <;> intro _
    · exact informational choice c id last status
    apply update
    apply branch <;> intro _
    · exact handleFrame choice c .receive id (.headers last)
    · cases length with
      | none => exact handleFrame choice c .receive id (.headers last)
      | some size => exact sized choice c id last size
  case trailers pseudo =>
    apply branch <;> intro _
    · exact malformedHeaders choice c id last
    · exact handleFrame choice c .receive id (.headers last)

theorem sendHeaders (c : Connection) (id : Nat) (last : Bool) (fields : Fields) :
    Mono c (SendHeaders c id last fields).2 := by
  have send (length : Option Nat) (empty tunnel : Bool) :
      Mono c (if (last && !empty && !tunnel && length.any (· != 0)) then ({}, c) else
        let (out, next) := HandleFrame {} c .send id (.headers last)
        if out.wire.isEmpty then (out, next) else
          (out, Put next id { Lookup next id with
            sendDeclared := if empty || tunnel then none else length.map capLength
            sendNoContent := empty, tunnel := tunnel })).2 := by
    apply branch <;> intro _
    · exact Mono.refl c
    · have mono := handleFrame {} c .send id (.headers last)
      cases result : HandleFrame {} c .send id (.headers last) with
      | mk out next =>
        rw [result] at mono
        exact update mono
  cases fields <;> simp only [SendHeaders]
  all_goals try exact Mono.refl c
  case request head connect length =>
    apply branch <;> intro _
    · exact Mono.refl c
    · apply update
      exact send length false false
  case response status length =>
    apply branch <;> intro _
    · exact Mono.refl c
    apply branch <;> intro _
    · apply branch <;> intro _
      · exact Mono.refl c
      · exact handleFrame {} c .send id (.interim status)
    apply branch <;> intro _
    · exact Mono.refl c
    · exact send length
        (!((Lookup c id).connectRequested && status < 300) &&
          ((Lookup c id).headRequested || status == 204 || status == 304))
        ((Lookup c id).connectRequested && status < 300)
  case trailers pseudo =>
    apply branch <;> intro _
    · exact Mono.refl c
    · exact handleFrame {} c .send id (.headers last)

theorem complete (choice : Choice) (c : Connection) (id : Nat) (block : Block)
    (fields : Fields) : Mono c (Complete choice c id block fields).2 := by
  cases block <;> cases fields <;> simp only [Complete]
  all_goals try first
    | exact Mono.refl c
    | exact handleFrame choice c .receive id _
    | exact sized choice c id _ _
    | exact informational choice c id _ _
    | exact malformedHeaders choice c id _
    | exact malformedPromise choice c id _
    | exact semanticHeaders choice c id _ _
  apply branch <;> intro _
  · exact malformedPromise choice c id _
  · apply put_if
    exact handleFrame choice c .receive id _

theorem complete_clears_block (choice : Choice) (c : Connection) (id : Nat)
    (block : Block) (fields : Fields) :
    Mono c (Complete choice { c with block := none } id block fields).2 :=
  complete choice { c with block := none } id block fields

theorem assemble (choice : Choice) (c : Connection) (direction : Direction)
    (id : Nat) (message : Message) : Mono c (Assemble choice c direction id message).2 := by
  have mono := Mono.refl c
  unfold Assemble
  apply branch <;> intro _
  · exact handleFrame {} c direction id message
  · cases block : c.block <;> cases message <;> dsimp only
    all_goals repeat' first
      | exact mono
      | exact mono.reset _ _ _
      | exact informational choice c id _ _
      | exact handleFrame choice c .receive id _
      | exact complete choice c id _ _
      | exact complete_clears_block choice c id _ _
      | (apply branch <;> intro _)
      | split

theorem sizeError (choice : Choice) (c : Connection) (id : Nat) (fault : SizeFault) :
    Mono c (SizeError choice c id fault).2 := by
  have mono := Mono.refl c
  unfold SizeError
  dsimp only
  all_goals repeat' first
    | exact mono.fail _
    | exact ((mono.debit .receive _).discard _).reset _ _ _
    | exact ((mono.debit .receive _).discard _).put id _
    | (apply branch <;> intro _)

set_option maxHeartbeats 2000000 in
/-- Every normalized kernel input preserves each initiator's high-water
    mark, including errors, discarded frames and stream retirement races. -/
theorem advance (choice : Choice) (c : Connection) (input : Http2Spec.Input) :
    Mono c (Advance choice c input).2 := by
  classical
  have mono := Mono.refl c
  unfold Advance
  apply branch <;> intro _
  · exact mono
  · cases input <;> dsimp only
    all_goals repeat' first
      | exact mono
      | exact mono.reset _ _ _
      | exact assemble choice c _ _ _
      | exact assemble choice { c with prefaceReceived := true } _ _ _
      | exact sizeError choice c _ _
      | exact sendHeaders c _ _ _
      | (apply branch <;> intro _)
      | split

#print axioms semanticHeaders
#print axioms complete
#print axioms assemble
#print axioms advance

theorem receive_post (before : Connection) {out : Output} {next : Connection}
    (mono : Mono before next) :
    Mono before (if next.failure.isSome || Interface.reservedCount next ≤ before.reservedLimit then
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
           processFields := out.processFields }, final)).2 := by
  apply branch <;> intro _
  · exact mono
  · split
    · exact mono
    · exact mono.reset _ .enhanceYourCalm true

theorem receive (choice : Choice) (s : Interface.State) (frame : Interface.Frame)
    (decoded : Option (List Interface.Field)) :
    Mono s.engine (Interface.receive choice s frame decoded).2 := by
  unfold Interface.receive
  dsimp only
  apply receive_post s.engine
  apply branch <;> intro _
  · exact (Mono.refl s.engine).fail .compressionError
  · exact advance choice s.engine _

theorem receiveChecked (choice : Choice) (s : Interface.State) (frame : Interface.Frame)
    (decoded : Option (List Interface.Field)) :
    Mono s.engine (Interface.receiveChecked choice s frame decoded).2 := by
  unfold Interface.receiveChecked
  dsimp only
  apply branch <;> intro _
  · exact receive choice s frame decoded
  · repeat' split
    all_goals exact advance choice s.engine _

theorem sendSettings (c : Connection) (entries : List Interface.Setting) :
    Mono c (Interface.sendSettings c entries).2 := by
  unfold Interface.sendSettings
  dsimp only
  split
  · exact Mono.refl c
  · split <;> exact Mono.refl c

theorem kernelResult (choice : Choice) (s : Interface.State) (input : Interface.Input) :
    Mono s.engine (Interface.SettingsMemory.kernelResult choice s input).2 := by
  cases input <;> dsimp only [Interface.SettingsMemory.kernelResult]
  all_goals repeat' first
    | exact Mono.refl s.engine
    | exact sendSettings s.engine _
    | exact receiveChecked choice s _ _
    | exact advance _ s.engine _
    | (apply put_if; exact advance _ s.engine _)
    | (apply branch <;> intro _)

/-- The actual typed transition can only keep or raise each initiator's
    established identifier. No bound or validity premise is needed. -/
theorem baseAdvance (choice : Choice) (s : Interface.State) (input : Interface.Input) :
    Mono s.engine (Interface.baseAdvance choice s input).engine := by
  rw [Interface.SettingsMemory.kernelResult_engine]
  exact kernelResult choice s input

theorem state_branch {condition : Prop} [Decidable condition] {before : Connection}
    {left right : Interface.State}
    (yes : condition → Mono before left.engine) (no : ¬condition → Mono before right.engine) :
    Mono before (if condition then left else right).engine := by
  split <;> first | apply yes; assumption | apply no; assumption

theorem attempted (options : Interface.Options) (s : Interface.State) (input : Interface.Input) :
    Mono s.engine (Interface.attempted options s input).engine := by
  classical
  unfold Interface.attempted
  split
  all_goals try exact baseAdvance options.receiver s _
  try dsimp only
  apply state_branch <;> intro _
  · exact Mono.refl s.engine
  · let safeBatch : Interface.State :=
      if (Interface.SettingsMemory.paddingErrorFor options input ||
          Interface.SettingsMemory.overloadedFor s input) &&
          s.engine.failure.isNone && !s.engine.transportClosed then
        { s with
          engine := (Fail s.engine (if Interface.SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).2
          wire := (Fail s.engine (if Interface.SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.wire.map (Interface.transmission input)
          events := (Fail s.engine (if Interface.SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.events.map (fun event => Interface.Notice.mk event none [])
          processFields := [] }
      else Interface.baseAdvance options.receiver
        { s with wire := [], events := [], processFields := [] } input
    have safe : Mono s.engine safeBatch.engine := by
      dsimp only [safeBatch]
      apply state_branch <;> intro _
      · exact (Mono.refl s.engine).fail _
      · exact baseAdvance options.receiver { s with wire := [], events := [], processFields := [] } input
    exact safe.same rfl rfl

theorem overflowed (s : Interface.State) : Mono s.engine (Interface.overflowed s).engine :=
  Mono.refl s.engine

theorem proposed (options : Interface.Options) (s : Interface.State) (input : Interface.Input) :
    Mono s.engine (Interface.proposed options s input).engine := by
  unfold Interface.proposed
  repeat' apply state_branch <;> intro _
  all_goals first
    | exact overflowed s
    | exact attempted options s input

theorem sweep (s : Interface.State) : Mono s.engine (Interface.sweep s).engine :=
  Mono.refl s.engine

/-- Admission refusal and automatic reclamation preserve the same identifier
    order as the accepted protocol transition. -/
theorem advanceEngine (options : Interface.Options) (s : Interface.State) (input : Interface.Input) :
    Mono s.engine (Interface.advance options s input).engine := by
  unfold Interface.advance
  split
  · exact (proposed options s input).same rfl rfl
  · exact Mono.refl s.engine

theorem submission {before after : Interface.State} {input : Interface.Input} {accepted : Bool}
    (submitted : Interface.Submission before input accepted after) : Mono before.engine after.engine := by
  obtain ⟨options, _, advanced⟩ := submitted
  rw [← advanced]
  exact advanceEngine options before input

theorem step {before after : Interface.State} {input : Interface.Input}
    (stepped : Interface.Step before input after) : Mono before.engine after.engine := by
  obtain ⟨options, advanced⟩ := stepped
  rw [← advanced]
  exact advanceEngine options before input

/-- Every real engine step satisfying the existing obligations preserves
    both high-water marks, including a busy local call. -/
theorem engine_step {σ : Type} (engine : Interface.Engine σ)
    (obligations : Interface.Obligations engine) (cfg : Interface.Config) (state : σ)
    (input : Interface.Input) (reachable : engine.Reachable cfg state) :
    Mono (engine.view state).engine (engine.view (engine.step state input).2).engine :=
  submission (obligations.step cfg state input reachable)

theorem engine_run {σ : Type} (engine : Interface.Engine σ)
    (obligations : Interface.Obligations engine) (cfg : Interface.Config) (state : σ)
    (inputs : List Interface.Input) (reachable : engine.Reachable cfg state) :
    Mono (engine.view state).engine (engine.view (engine.run state inputs)).engine := by
  induction inputs generalizing state with
  | nil => exact Mono.refl _
  | cons input inputs ih =>
    have first := engine_step engine obligations cfg state input reachable
    have rest := ih (engine.step state input).2 (.step state input reachable)
    exact first.trans rest

/-- RFC 9113 section 5.1.1: across any run of a conforming engine, an identifier
    already at or below an initiator's mark never becomes fresh again. -/
theorem engine_run_not_fresh {σ : Type} (engine : Interface.Engine σ)
    (obligations : Interface.Obligations engine) (cfg : Interface.Config) (state : σ)
    (inputs : List Interface.Input) (reachable : engine.Reachable cfg state)
    (d : Direction) {id : Nat}
    (used : id ≤ (if d = .send then (engine.view state).engine.localHigh
      else (engine.view state).engine.remoteHigh)) :
    Fresh (engine.view (engine.run state inputs)).engine d id = false :=
  (engine_run engine obligations cfg state inputs reachable).not_fresh d used

/-- The existing protocol-width proof bounds the actual reachable markers;
    monotonicity never relies on capping or enumerating their numeric range. -/
theorem reachable_high_bounds {σ : Type} (engine : Interface.Engine σ)
    (obligations : Interface.Obligations engine) (cfg : Interface.Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.localHigh ≤ MaxWindow ∧
    (engine.view state).engine.remoteHigh ≤ MaxWindow ∧
    max (engine.view state).engine.localHigh (engine.view state).engine.remoteHigh ≤ MaxWindow := by
  obtain ⟨_, _, localHigh, remoteHigh⟩ :=
    Interface.Refines.reachable_protocol_widths obligations cfg state reachable
  exact ⟨localHigh, remoteHigh, Nat.max_le.mpr ⟨localHigh, remoteHigh⟩⟩

#print axioms baseAdvance
#print axioms advanceEngine
#print axioms step
#print axioms engine_step
#print axioms engine_run
#print axioms reachable_high_bounds

end Http2Spec.HighWater

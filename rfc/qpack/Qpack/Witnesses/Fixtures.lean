import Qpack.Facts.Satisfiable

section

set_option autoImplicit false
namespace Qpack.Properties.Exchange
open Qpack
def pathIndex : FieldLine := ⟨ascii ":path", ascii "/index.html", false⟩
def pathSample : FieldLine := ⟨ascii ":path", ascii "/sample/path", false⟩
def pathRoot : FieldLine := ⟨ascii ":path", ascii "/", false⟩
def custom : FieldLine := ⟨ascii "custom-key", ascii "custom-value", false⟩

/-- The encoder instructions, in the order they are sent (Appendix B.2 to
B.5). The first insert's value is Huffman coded. -/
def iCap : EncoderInstr := .setCapacity 220
def iAuthority : EncoderInstr := .insertNameRef (.static 0) (ascii "www.example.com")
def iPath : EncoderInstr := .insertNameRef (.static 1) (ascii "/sample/path")
def iCustom : EncoderInstr := .insertLiteral (ascii "custom-key") (ascii "custom-value")
def iDuplicate : EncoderInstr := .duplicate 2
def iCustom2 : EncoderInstr := .insertNameRef (.dynamic 1) (ascii "custom-value2")

def bCap : Bytes := iCap.encode false false
def bAuthority : Bytes := iAuthority.encode true false
def bPath : Bytes := iPath.encode false false
def bCustom : Bytes := iCustom.encode false false
def bDuplicate : Bytes := iDuplicate.encode false false
def bCustom2 : Bytes := iCustom2.encode false false

def reps0 : List Rep := [.literalRef false (.static 1) (ascii "/index.html")]
def reps4 : List Rep := [.indexed (.postBase 0), .indexed (.postBase 1)]
def reps8 : List Rep := [.indexed (.relative 0), .indexed (.static 1), .indexed (.relative 1)]

def s0 : Bytes := sectionBytes 220 0 0 reps0
def s4 : Bytes := sectionBytes 220 2 0 reps4
def s8 : Bytes := sectionBytes 220 4 4 reps8

/-- The decoder instructions, in the order they are sent. -/
def fAck4 : DecoderInstr := .sectionAck 4
def fIncrement : DecoderInstr := .insertCountIncrement 1
def fCancel8 : DecoderInstr := .streamCancel 8
def fAck8 : DecoderInstr := .sectionAck 8

def encoderEvents : List EncoderEvent :=
  [ .settings (some 220) 1
  , .section 0 [pathIndex] s0
  , .instruction iCap bCap
  , .instruction iAuthority bAuthority
  , .insertField pathSample iPath bPath
  , .section 4 [authority, pathSample] s4
  , .feedback fAck4.encode
  , .insertField custom iCustom bCustom
  , .feedback fIncrement.encode
  , .instruction iDuplicate bDuplicate
  , .section 8 [authority, pathRoot, custom] s8
  , .feedback fCancel8.encode
  , .feedback fAck8.encode
  , .instruction iCustom2 bCustom2 ]

def held4 : BlockedSection := ⟨4, 2, 0, [0x10, 0x11]⟩

def decoderEvents : List DecoderEvent :=
  [ .section 0 s0 (.decoded 0 [pathIndex])
  , .instruction bCap
  , .section 4 s4 (.blocked held4)
  , .instruction bAuthority
  , .instruction bPath
  , .resume 4 (.decoded 2 [authority, pathSample])
  , .feedback fAck4 fAck4.encode
  , .instruction bCustom
  , .feedback fIncrement fIncrement.encode
  , .instruction bDuplicate
  , .section 8 s8 (.decoded 4 [authority, pathRoot, custom])
  , .abandon 8
  , .feedback fCancel8 fCancel8.encode
  , .feedback fAck8 fAck8.encode
  , .instruction bCustom2 ]

/-! ## The two sides seen as one connection -/

/-- The encoder stream octets an encoder history sends, in order. -/
def encoderStreamSent : List EncoderEvent → List Bytes
  | [] => []
  | .instruction _ b :: es => b :: encoderStreamSent es
  | .insertField _ _ b :: es => b :: encoderStreamSent es
  | _ :: es => encoderStreamSent es

/-- The field sections an encoder history sends: stream, input lines, octets. -/
def sectionsSent : List EncoderEvent → List (Nat × List FieldLine × Bytes)
  | [] => []
  | .section sid lines b :: es => (sid, lines, b) :: sectionsSent es
  | _ :: es => sectionsSent es

/-- The decoder stream octets an encoder history receives. -/
def feedbackReceived : List EncoderEvent → List Bytes
  | [] => []
  | .feedback b :: es => b :: feedbackReceived es
  | _ :: es => feedbackReceived es

/-- The encoder stream octets a decoder history receives. -/
def encoderStreamReceived : List DecoderEvent → List Bytes
  | [] => []
  | .instruction b :: es => b :: encoderStreamReceived es
  | _ :: es => encoderStreamReceived es

/-- The field sections a decoder history receives: stream and octets. -/
def sectionsReceived : List DecoderEvent → List (Nat × Bytes)
  | [] => []
  | .section sid b _ :: es => (sid, b) :: sectionsReceived es
  | _ :: es => sectionsReceived es

/-- The field lines a decoder history emits, per stream, in order. -/
def linesEmitted : List DecoderEvent → List (Nat × List FieldLine)
  | [] => []
  | .section sid _ (.decoded _ lines) :: es => (sid, lines) :: linesEmitted es
  | .resume sid (.decoded _ lines) :: es => (sid, lines) :: linesEmitted es
  | _ :: es => linesEmitted es

/-- The decoder stream octets a decoder history sends. -/
def feedbackSent : List DecoderEvent → List Bytes
  | [] => []
  | .feedback _ b :: es => b :: feedbackSent es
  | _ :: es => feedbackSent es

def tOne : DynTable := ⟨220, 1, [⟨ascii ":authority", ascii "www.example.com"⟩]⟩

def e3 : EncoderState := { e1 with table := tOne }
def e4 : EncoderState := { e1 with table := b2Table }
def e5 : EncoderState := { e4 with outstanding := [⟨4, 2, [0, 1], false⟩] }
def e6 : EncoderState := { e4 with knownReceived := 2 }
def e7 : EncoderState := { e6 with table := b3Table }
def e8 : EncoderState := { e7 with knownReceived := 3 }
def e9 : EncoderState := { e8 with table := b4Table }
def e10 : EncoderState := { e9 with outstanding := [⟨8, 4, [3, 2], false⟩] }
def e11 : EncoderState := { e9 with outstanding := [⟨8, 4, [], true⟩] }
def e12 : EncoderState := { e9 with knownReceived := 4 }
def e13 : EncoderState := { e12 with table := b5Table }

theorem allEvictable {st : EncoderState} {l : List Nat} (h : l = []) : ∀ a ∈ l, st.evictable a := by
  subst h; simp

theorem encoder_run :
    EncoderRun floorLimits (EncoderState.initial (initialMaxTableCapacity none) (initialBlockedStreams none)) encoderEvents e13 := by
  unfold encoderEvents
  -- RFC 9114 SETTINGS: the peer decoder allows 220 octets and one blocked stream.
  refine EncoderRun.step (next := e1) (EncoderStep.settings (Or.inl rfl)) (by decide +kernel) ?_
  -- Appendix B.1: a literal with a static name reference; no dynamic state.
  refine EncoderRun.step (next := e1) (EncoderStep.section (refs := [])
    (encoded (st := e1) (sid := 0) (lines := [pathIndex]) (base := 0) (reps := reps0) rfl ?_
      (by unfold EncoderState.blockingOk; decide +kernel))) (by decide +kernel) ?_
  · intro p hp
    simp only [reps0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨fun h => absurd h (by decide), rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl⟩
  -- Appendix B.2: Set Dynamic Table Capacity 220.
  refine EncoderRun.step (next := e2) (EncoderStep.instruction
    ⟨by decide, by decide, allEvictable (by decide +kernel)⟩ (encoderInstrOctets_encode _ _ _))
    (by decide +kernel) ?_
  -- Insert `:authority` with a static name reference, value Huffman coded.
  refine EncoderRun.step (next := e3) (EncoderStep.instruction
    ⟨by decide, ⟨ascii ":authority", ascii "www.example.com"⟩, by decide +kernel, by decide +kernel,
      allEvictable (by decide +kernel)⟩ (encoderInstrOctets_encode _ _ _)) (by decide +kernel) ?_
  -- Insert `:path=/sample/path` on behalf of the input line it indexes.
  refine EncoderRun.step (next := e4) (EncoderStep.insertField
    ⟨rfl, by decide +kernel, by decide, ⟨ascii ":path", ascii "/sample/path"⟩, by decide +kernel,
      by decide +kernel, allEvictable (by decide +kernel)⟩ (encoderInstrOctets_encode _ _ _))
    (by decide +kernel) ?_
  -- Stream 4: two post-Base references to entries not yet acknowledged.
  refine EncoderRun.step (next := e5) (EncoderStep.section (refs := [0, 1])
    (encoded (st := e4) (sid := 4) (lines := [authority, pathSample]) (base := 0) (reps := reps4) rfl ?_
      (by unfold EncoderState.blockingOk; decide +kernel))) (by decide +kernel) ?_
  · intro p hp
    simp only [reps4, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨rfl, ⟨ascii ":authority", ascii "www.example.com"⟩, some 0, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii ":path", ascii "/sample/path"⟩, some 1, by decide +kernel, rfl, rfl⟩
  -- Section Acknowledgment for stream 4.
  refine EncoderRun.step (next := e6) (EncoderStep.feedback (i := fAck4) (next := e6)
    (by decide +kernel) (by decide +kernel)) rfl ?_
  -- Appendix B.3: insert `custom-key=custom-value` with a literal name.
  refine EncoderRun.step (next := e7) (EncoderStep.insertField
    ⟨rfl, by decide +kernel, by decide, ⟨ascii "custom-key", ascii "custom-value"⟩, by decide +kernel,
      by decide +kernel, allEvictable (by decide +kernel)⟩ (encoderInstrOctets_encode _ _ _))
    (by decide +kernel) ?_
  -- Insert Count Increment of one.
  refine EncoderRun.step (next := e8) (EncoderStep.feedback (i := fIncrement) (next := e8)
    (by decide +kernel) (by decide +kernel)) rfl ?_
  -- Appendix B.4: duplicate relative index 2, absolute 0.
  refine EncoderRun.step (next := e9) (EncoderStep.instruction
    ⟨by decide, ⟨ascii ":authority", ascii "www.example.com"⟩, by decide +kernel, by decide +kernel,
      allEvictable (by decide +kernel)⟩ (encoderInstrOctets_encode _ _ _)) (by decide +kernel) ?_
  -- Stream 8: Base 4, relative references to absolute 3 and 2, and static 1.
  refine EncoderRun.step (next := e10) (EncoderStep.section (refs := [3, 2])
    (encoded (st := e9) (sid := 8) (lines := [authority, pathRoot, custom]) (base := 4) (reps := reps8)
      rfl ?_ (by unfold EncoderState.blockingOk; decide +kernel))) (by decide +kernel) ?_
  · intro p hp
    simp only [reps8, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, ⟨ascii ":authority", ascii "www.example.com"⟩, some 3, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii "custom-key", ascii "custom-value"⟩, some 2, by decide +kernel, rfl, rfl⟩
  -- Stream Cancellation for stream 8, then the acknowledgment of its section.
  refine EncoderRun.step (next := e11) (EncoderStep.feedback (i := fCancel8) (next := e11)
    (by decide +kernel) (by decide +kernel)) rfl ?_
  refine EncoderRun.step (next := e12) (EncoderStep.feedback (i := fAck8) (next := e12)
    (by decide +kernel) (by decide +kernel)) rfl ?_
  -- Appendix B.5: insert with a dynamic name reference; it evicts absolute 0,
  -- which is acknowledged and no longer referenced.
  refine EncoderRun.step (next := e13) (EncoderStep.instruction
    ⟨by decide, ⟨ascii "custom-key", ascii "custom-value2"⟩, by decide +kernel, by decide +kernel, ?_⟩
    (encoderInstrOctets_encode _ _ _)) (by decide +kernel) EncoderRun.nil
  intro a ha
  have : a = 0 := by
    have e : e12.table.evictedFor (e12.table.capacity - Entry.size ⟨ascii "custom-key", ascii "custom-value2"⟩)
      = [0] := by decide +kernel
    rw [e] at ha
    simpa using ha
  subst this
  exact ⟨by decide, by simp [e12, e9, e8, e7, e6, e4, e1]⟩

def d2 : DecoderState := { d0 with table := tCap }
def d3 : DecoderState := { d2 with blocked := [held4] }
def d4 : DecoderState := { d3 with table := tOne }
def d5 : DecoderState := { d3 with table := b2Table }
def d6 : DecoderState := { d0 with table := b2Table, toAck := [(4, 2)] }
def d7 : DecoderState := { d0 with table := b2Table, knownReceived := 2 }
def d8 : DecoderState := { d7 with table := b3Table }
def d9 : DecoderState := { d8 with knownReceived := 3 }
def d10 : DecoderState := { d9 with table := b4Table }
def d11 : DecoderState := { d10 with toAck := [(8, 4)] }
def d12 : DecoderState := { d11 with abandoned := [8] }
def d13 : DecoderState := { d11 with abandoned := [] }
def d14 : DecoderState := { d10 with knownReceived := 4 }
def d15 : DecoderState := { d14 with table := b5Table }

theorem decoder_run :
    DecoderRun floorLimits strictPolicy (DecoderState.initial 220 1) decoderEvents d15 := by
  unfold decoderEvents
  -- Appendix B.1 decodes at once: it references no dynamic entry.
  refine DecoderRun.step (next := d0) (DecoderStep.section (by decide +kernel) (by intro e h; cases h))
    (by decide +kernel) ?_
  refine DecoderRun.step (next := d2) (DecoderStep.instruction (i := iCap) (table := tCap)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) ?_
  -- Stream 4 arrives before its inserts: it is held (Section 2.2.1).
  refine DecoderRun.step (next := d3) (DecoderStep.section (by decide +kernel) (by intro e h; cases h))
    (by decide +kernel) ?_
  refine DecoderRun.step (next := d4) (DecoderStep.instruction (i := iAuthority) (table := tOne)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d5) (DecoderStep.instruction (i := iPath) (table := b2Table)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) ?_
  -- Both inserts have arrived: stream 4 resumes and its section is owed an
  -- acknowledgment.
  refine DecoderRun.step (next := d6) (DecoderStep.resume (by decide +kernel) (by intro e h; cases h))
    (by decide +kernel) ?_
  refine DecoderRun.step (next := d7) (DecoderStep.feedback ⟨2, by decide⟩
    (decoderInstrOctets_encode _)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d8) (DecoderStep.instruction (i := iCustom) (table := b3Table)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d9) (DecoderStep.feedback (i := fIncrement)
    (by simp only [DecoderMaySend, fIncrement]; decide +kernel)
    (decoderInstrOctets_encode _)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d10) (DecoderStep.instruction (i := iDuplicate) (table := b4Table)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d11) (DecoderStep.section (by decide +kernel) (by intro e h; cases h))
    (by decide +kernel) ?_
  -- Stream 8 is reset: a Stream Cancellation is owed, and so is the
  -- acknowledgment of the section already decoded.
  refine DecoderRun.step (next := d12) DecoderStep.abandon (by decide +kernel) ?_
  refine DecoderRun.step (next := d13) (DecoderStep.feedback (i := fCancel8)
    (by simp only [DecoderMaySend, fCancel8]; decide +kernel)
    (decoderInstrOctets_encode _)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d14) (DecoderStep.feedback ⟨4, by decide⟩
    (decoderInstrOctets_encode _)) (by decide +kernel) ?_
  refine DecoderRun.step (next := d15) (DecoderStep.instruction (i := iCustom2) (table := b5Table)
    (by decide +kernel) (by decide +kernel)) (by decide +kernel) DecoderRun.nil

/-! ## Every rule at once -/

/-- RFC 9204 Sections 2 to 5 and Appendix B: one connection meets every rule
of the QPACK spec at once, doing real work on both sides. -/
theorem exchange_satisfies :
    EncoderTrace floorLimits none encoderEvents e13 ∧
    DecoderTraceComplete floorLimits strictPolicy 220 1 decoderEvents d15 ∧
    EndpointStreamActionsOk [.open .encoder, .open .decoder] ∧
    onCriticalStreamOpened false = none ∧
    -- The decoder receives what the encoder sent, in order.
    encoderStreamReceived decoderEvents = encoderStreamSent encoderEvents ∧
    sectionsReceived decoderEvents = (sectionsSent encoderEvents).map (fun s => (s.1, s.2.2)) ∧
    -- It emits the encoder's input lines, per stream, in order.
    linesEmitted decoderEvents = (sectionsSent encoderEvents).map (fun s => (s.1, s.2.1)) ∧
    -- The encoder receives what the decoder sent, in order.
    feedbackReceived encoderEvents = feedbackSent decoderEvents ∧
    -- The decoder's reader takes the whole encoder stream to the same table.
    processEncoderStream floorLimits 220 {} (encoderStreamSent encoderEvents).flatten =
      .ok d15.table [iCap, iAuthority, iPath, iCustom, iDuplicate, iCustom2] [] ∧
    -- Real work: three sections, six instructions, four decoder instructions.
    (sectionsSent encoderEvents).length = 3 ∧ (encoderStreamSent encoderEvents).length = 6 ∧
    (feedbackSent decoderEvents).length = 4 := by
  refine ⟨⟨by decide, encoder_run⟩, ⟨decoder_run, by decide +kernel, ?_⟩, ?_, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, Or.inr (by decide +kernel)⟩
  · refine ⟨?_, ?_, ?_⟩ <;> intro k <;> cases k <;> decide

end Qpack.Properties.Exchange
namespace Qpack.Properties.DoNothing
open Qpack
/-- An event that is not a Section Acknowledgment the decoder sends. -/
def NotAck (e : DecoderEvent) : Prop := ∀ sid b, e ≠ .feedback (.sectionAck sid) b

/-- An event that is not a Stream Cancellation the decoder sends. -/
def NotCancel (e : DecoderEvent) : Prop := ∀ sid b, e ≠ .feedback (.streamCancel sid) b

/-- An event that does not touch stream `sid`'s field sections. -/
def Untouched (sid : Nat) (e : DecoderEvent) : Prop :=
  (∀ b r, e ≠ .section sid b r) ∧ (∀ r, e ≠ .resume sid r) ∧ e ≠ .abandon sid

theorem afterSection_toAck (st : DecoderState) (sid : Nat) (r : SectionOutcome) (p : Nat × Nat)
    (h : p ∈ st.toAck) : p ∈ (st.afterSection sid r).toAck := by
  cases r with
  | blocked b => exact h
  | decoded ric lines =>
    simp only [DecoderState.afterSection]
    split <;> simp [h]
  | error e => exact h

theorem step_toAck {lim : Limits} {pol : DecoderPolicy} {st st' : DecoderState} {e : DecoderEvent}
    (step : DecoderStep lim pol st e st') (quiet : NotAck e) (p : Nat × Nat) (h : p ∈ st.toAck) :
    p ∈ st'.toAck := by
  cases step with
  | instruction => exact h
  | «section» => exact afterSection_toAck _ _ _ _ h
  | resume => exact afterSection_toAck _ _ _ _ h
  | abandon => exact h
  | feedback may octets =>
    rename_i i b
    cases i with
    | sectionAck sid => exact absurd rfl (quiet sid b)
    | streamCancel sid => exact h
    | insertCountIncrement k => exact h

theorem run_toAck {lim : Limits} {pol : DecoderPolicy} :
    ∀ {st fin : DecoderState} {events : List DecoderEvent}, DecoderRun lim pol st events fin →
      (∀ e ∈ events, NotAck e) → ∀ p ∈ st.toAck, p ∈ fin.toAck
  | _, _, _, .nil, _, _, h => h
  | _, _, _, .cons step rest, quiet, p, h =>
    run_toAck rest (fun e he => quiet e (List.mem_cons_of_mem _ he)) p
      (step_toAck step (quiet _ List.mem_cons_self) p h)

/-- Section 2.2.2.1: "After the decoder finishes decoding a field section
encoded using representations containing dynamic table references, it MUST
emit a Section Acknowledgment instruction." A decoder history in which a
section with a non-zero Required Insert Count is decoded and no Section
Acknowledgment is sent afterwards is not complete, whatever else happens. -/
theorem no_ack_incomplete {lim : Limits} {pol : DecoderPolicy} {cap blk sid ric : Nat}
    {pre post : List DecoderEvent} {bytes : Bytes} {lines : List FieldLine} {final : DecoderState}
    (hric : ric ≠ 0) (quiet : ∀ e ∈ post, NotAck e) :
    ¬ DecoderTraceComplete lim pol cap blk
      (pre ++ .section sid bytes (.decoded ric lines) :: post) final := by
  rintro ⟨run, -, settled, -⟩
  obtain ⟨mid, -, rest⟩ := DecoderRun.split pre _ run
  cases rest with
  | cons step tail =>
    cases step
    have owed : (sid, ric) ∈ (mid.afterSection sid (.decoded ric lines)).toAck := by
      simp [DecoderState.afterSection, hric]
    have := run_toAck tail quiet _ owed
    rw [settled] at this
    cases this

/-- The same for a held section decoded when its stream is resumed. -/
theorem no_ack_after_resume_incomplete {lim : Limits} {pol : DecoderPolicy} {cap blk sid ric : Nat}
    {pre post : List DecoderEvent} {lines : List FieldLine} {final : DecoderState}
    (hric : ric ≠ 0) (quiet : ∀ e ∈ post, NotAck e) :
    ¬ DecoderTraceComplete lim pol cap blk
      (pre ++ .resume sid (.decoded ric lines) :: post) final := by
  rintro ⟨run, -, settled, -⟩
  obtain ⟨mid, -, rest⟩ := DecoderRun.split pre _ run
  cases rest with
  | cons step tail =>
    cases step
    have owed : (sid, ric) ∈ (mid.afterSection sid (.decoded ric lines)).toAck := by
      simp [DecoderState.afterSection, hric]
    have := run_toAck tail quiet _ owed
    rw [settled] at this
    cases this

theorem step_capacity {lim : Limits} {pol : DecoderPolicy} {st st' : DecoderState} {e : DecoderEvent}
    (step : DecoderStep lim pol st e st') : st'.maxTableCapacity = st.maxTableCapacity := by
  cases step with
  | instruction => rfl
  | «section» => rename_i r _ _; cases r <;> simp [DecoderState.afterSection] <;> split <;> rfl
  | resume => rename_i r _ _; cases r <;> simp [DecoderState.afterSection] <;> split <;> rfl
  | abandon => rfl
  | feedback => rename_i i _ _ _; cases i <;> simp [DecoderState.afterSend] <;> split <;> rfl

theorem step_abandoned {lim : Limits} {pol : DecoderPolicy} {st st' : DecoderState} {e : DecoderEvent}
    (step : DecoderStep lim pol st e st') (quiet : NotCancel e) (s : Nat) (h : s ∈ st.abandoned) :
    s ∈ st'.abandoned := by
  cases step with
  | instruction => exact h
  | «section» => rename_i r _ _; cases r <;> simp [DecoderState.afterSection] <;> (try split) <;> simpa
  | resume => rename_i r _ _; cases r <;> simp [DecoderState.afterSection] <;> (try split) <;> simpa
  | abandon => simp only [DecoderState.onAbandon]; split <;> simp [h]
  | feedback may octets =>
    rename_i i b
    cases i with
    | sectionAck sid => simp only [DecoderState.afterSend]; split <;> simpa
    | streamCancel sid => exact absurd rfl (quiet sid b)
    | insertCountIncrement k => exact h

theorem run_capacity {lim : Limits} {pol : DecoderPolicy} :
    ∀ {st fin : DecoderState} {events : List DecoderEvent}, DecoderRun lim pol st events fin →
      fin.maxTableCapacity = st.maxTableCapacity
  | _, _, _, .nil => rfl
  | _, _, _, .cons step rest => (run_capacity rest).trans (step_capacity step)

theorem run_abandoned {lim : Limits} {pol : DecoderPolicy} :
    ∀ {st fin : DecoderState} {events : List DecoderEvent}, DecoderRun lim pol st events fin →
      (∀ e ∈ events, NotCancel e) → ∀ s ∈ st.abandoned, s ∈ fin.abandoned
  | _, _, _, .nil, _, _, h => h
  | _, _, _, .cons step rest, quiet, s, h =>
    run_abandoned rest (fun e he => quiet e (List.mem_cons_of_mem _ he)) s
      (step_abandoned step (quiet _ List.mem_cons_self) s h)

/-- Sections 2.2.2.2 and 4.4.2: a decoder told that stream `sid` was reset
"generates a Stream Cancellation instruction"; only a decoder with maximum
capacity zero "MAY omit sending Stream Cancellations". A decoder with a
non-zero maximum that sends no cancellation after the reset has no complete
history. -/
theorem no_cancel_incomplete {lim : Limits} {pol : DecoderPolicy} {cap blk sid : Nat}
    {pre post : List DecoderEvent} {final : DecoderState}
    (hcap : cap ≠ 0) (quiet : ∀ e ∈ post, NotCancel e) :
    ¬ DecoderTraceComplete lim pol cap blk (pre ++ .abandon sid :: post) final := by
  rintro ⟨run, -, -, settled⟩
  obtain ⟨mid, front, rest⟩ := DecoderRun.split pre _ run
  cases rest with
  | cons step tail =>
    cases step
    have owed : sid ∈ (mid.onAbandon sid).abandoned := by
      simp only [DecoderState.onAbandon]; split <;> simp_all
    have kept := run_abandoned tail quiet sid owed
    have c1 := run_capacity tail
    have c2 := run_capacity front
    simp only [DecoderState.onAbandon] at c1
    rcases settled with h | h
    · exact hcap (by rw [← h, c1, c2]; rfl)
    · rw [h] at kept; cases kept

theorem afterSection_blocked (st : DecoderState) (sid' : Nat) (r : SectionOutcome) (b : BlockedSection)
    (hb : b ∈ st.blocked) (ne : b.streamId ≠ sid') : b ∈ (st.afterSection sid' r).blocked := by
  cases r with
  | blocked b' => simp [DecoderState.afterSection, hb]
  | decoded ric lines =>
    have : b ∈ st.blocked.eraseP (·.streamId == sid') :=
      (List.mem_eraseP_of_neg (by simpa using ne)).mpr hb
    simp only [DecoderState.afterSection]
    split <;> exact this
  | error e => exact hb

theorem step_blocked {lim : Limits} {pol : DecoderPolicy} {st st' : DecoderState} {e : DecoderEvent}
    {sid : Nat} (step : DecoderStep lim pol st e st') (quiet : Untouched sid e) (b : BlockedSection)
    (hb : b ∈ st.blocked) (hs : b.streamId = sid) : b ∈ st'.blocked := by
  cases step with
  | instruction => exact hb
  | «section» =>
    rename_i sid' bytes r _ _
    exact afterSection_blocked _ _ _ _ hb (fun h => quiet.1 bytes r (by rw [← hs, h]))
  | resume =>
    rename_i sid' r _ _
    exact afterSection_blocked _ _ _ _ hb (fun h => quiet.2.1 r (by rw [← hs, h]))
  | abandon =>
    rename_i sid'
    have ne : b.streamId ≠ sid' := fun h => quiet.2.2 (by rw [← hs, h])
    simp [DecoderState.onAbandon, hb, ne]
  | feedback may octets =>
    rename_i i b'
    cases i with
    | sectionAck s => simp only [DecoderState.afterSend]; split <;> exact hb
    | streamCancel s => exact hb
    | insertCountIncrement k => exact hb

theorem run_blocked {lim : Limits} {pol : DecoderPolicy} {sid : Nat} :
    ∀ {st fin : DecoderState} {events : List DecoderEvent}, DecoderRun lim pol st events fin →
      (∀ e ∈ events, Untouched sid e) → ∀ b ∈ st.blocked, b.streamId = sid → b ∈ fin.blocked
  | _, _, _, .nil, _, _, h, _ => h
  | _, _, _, .cons step rest, quiet, b, h, hs =>
    run_blocked rest (fun e he => quiet e (List.mem_cons_of_mem _ he)) b
      (step_blocked step (quiet _ List.mem_cons_self) b h hs) hs

theorem decodeBody_not_blocked (lim : Limits) (pol : DecoderPolicy) (t : DynTable) (ric base : Nat)
    (bytes : Bytes) (req : Bool) (b : BlockedSection) :
    decodeBody lim pol t ric base bytes req ≠ .blocked b := by
  unfold decodeBody
  split
  · intro h; cases h
  · split <;> intro h <;> cases h

/-- A section is held under the stream it arrived on. -/
theorem decodeSection_blocked {lim : Limits} {pol : DecoderPolicy} {st : DecoderState} {sid : Nat}
    {bytes : Bytes} {b : BlockedSection} (h : decodeSection lim pol st sid bytes = .blocked b) :
    b.streamId = sid := by
  unfold decodeSection at h
  repeat' (first | (split at h) | (simp only at h; split at h))
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | exact absurd h (decodeBody_not_blocked _ _ _ _ _ _ _ _)

/-- Section 2.2.1: a decoder that holds a section of a blocked stream and
afterwards never resumes that stream (and is not told it was reset) has no
complete history: the section is never decoded. -/
theorem held_incomplete {lim : Limits} {pol : DecoderPolicy} {cap blk sid : Nat}
    {pre post : List DecoderEvent} {bytes : Bytes} {held : BlockedSection} {final : DecoderState}
    (quiet : ∀ e ∈ post, Untouched sid e) :
    ¬ DecoderTraceComplete lim pol cap blk (pre ++ .section sid bytes (.blocked held) :: post) final := by
  rintro ⟨run, empty, -⟩
  obtain ⟨mid, -, rest⟩ := DecoderRun.split pre _ run
  cases rest with
  | cons step tail =>
    cases step with
    | «section» decoded _ =>
    have hs : held.streamId = sid := decodeSection_blocked decoded
    have kept := run_blocked tail quiet held (by simp [DecoderState.afterSection]) hs
    rw [empty] at kept
    cases kept

/-- Section 2.2: a decoder reports the outcome its representations give;
in particular it cannot report a section as decoded to no lines, or to other
lines. -/
theorem section_result_forced {lim : Limits} {pol : DecoderPolicy} {st st' : DecoderState}
    {sid : Nat} {bytes : Bytes} {r : SectionOutcome}
    (step : DecoderStep lim pol st (.section sid bytes r) st') : r = decodeSection lim pol st sid bytes := by
  cases step with
  | «section» h _ => exact h.symm

/-- Section 2.1: an encoder cannot send empty octets as a field section: the
prefix is always there. -/
theorem section_not_empty {st : EncoderState} {sid : Nat} {lines : List FieldLine} {refs : List Nat} :
    ¬ EncodedSection st sid lines [] refs := by
  rintro ⟨base, reps, chunks, prefixBytes, -, -, -, -, -, -, ⟨lim, b0, r0, -, -, -, -, -, he, -⟩, hb⟩
  rw [he] at hb
  cases hb

end Qpack.Properties.DoNothing

end

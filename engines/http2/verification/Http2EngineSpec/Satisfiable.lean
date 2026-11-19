import Http2EngineSpec
import Http2EngineSpec.HpackEncoding
import Http2EngineSpec.HpackSenderSatisfiable

/-!
# The HTTP/2 engine obligations can all hold at once

`Http2Spec.Interface.Obligations` is what an HTTP/2 engine implementation
proves. This file gives one engine, as a plain Lean model, that meets every
field of it at every reachable state, for every configuration. It imports no
translation of Rust code.

The model:
* keeps the spec state itself as its state (`view` is the identity), and
  steps it with the spec's own transition, `advance` with the default
  receiver choices. So `step` is a `Submission` by definition;
* reads frames with the frame codec rules (`Http2.splitFrame`,
  `Http2.decodeFrame`), choosing the violation the scope rule requires;
* decodes a completed field block to a strict decoding (`Hpack.Decodes ...
  true`) when one exists, and reports the decoding error otherwise. Where a
  short parser of indexed and raw literal representations finds a strict
  decoding it is the one taken; otherwise one is chosen with
  `Classical.choose`. (`Hpack.DecoderAllowed` notes that a block has at most
  one parse; nothing here depends on that.);
* writes every field section as literals without indexing with new names and
  raw strings, starting with a size update when a reduction is pending, and
  splits the block into HEADERS or PUSH_PROMISE and CONTINUATION frames of
  at most 16,380 fragment octets.

Two facts about the spec's transition make `poll` possible at every
reachable state, and are proved here: the peer's SETTINGS_MAX_FRAME_SIZE never
drops below 16,384 (RFC 9113 §4.2, §6.5.2), and every queued HEADERS or
PUSH_PROMISE names a stream identifier of at most 2^31-1 (§5.1.1).
-/

namespace Http2Spec.Interface.Satisfiable

open Hpack (Ctx Limits Rep LitKind NameSrc)

/-! ## Splitting a field block into frames -/

/-- The largest fragment the writer puts in one frame: 16,384 less the four
octets of a PUSH_PROMISE's promised stream identifier, so every frame fits
the smallest SETTINGS_MAX_FRAME_SIZE a peer can set (RFC 9113 §4.2, §6.5.2). -/
def chunkSize : Nat := 16380

def chunks : Bytes → List Bytes
  | [] => []
  | b :: rest => (b :: rest).take chunkSize :: chunks ((b :: rest).drop chunkSize)
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons, chunkSize]; omega

theorem chunks_flatten (bs : Bytes) : (chunks bs).flatten = bs := by
  induction bs using chunks.induct with
  | case1 => simp [chunks]
  | case2 b rest ih => rw [chunks]; simp only [List.flatten_cons, ih, List.take_append_drop]

theorem chunks_short (bs : Bytes) : ∀ y ∈ chunks bs, y.length ≤ chunkSize := by
  induction bs using chunks.induct with
  | case1 => simp [chunks]
  | case2 b rest ih =>
    rw [chunks]
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · exact ih y hy

theorem chunks_nonempty (bs : Bytes) : ∀ y ∈ chunks bs, y ≠ [] := by
  induction bs using chunks.induct with
  | case1 => simp [chunks]
  | case2 b rest ih =>
    rw [chunks]
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp [chunkSize]
    · exact ih y hy

/-- RFC 9113 §4.1, §4.2: a frame header the writer may send to a peer whose
SETTINGS_MAX_FRAME_SIZE is `m`, for a frame of type `t` with flags `fl`. -/
theorem sendValid_of (m len t fl id defined : Nat) (hm : len ≤ m) (hlen : len < 2 ^ 24)
    (ht : t < 256) (hfl : fl < 256) (hid : id ≤ Http2.maxStreamId)
    (hdef : (Http2.FrameType.ofNat t).definedFlags = some defined)
    (hland : Nat.land fl (255 - defined) = 0) :
    Http2.FrameHeader.sendValid m ⟨len, t, fl, false, id⟩ = true := by
  simp only [Http2.FrameHeader.sendValid, Http2.FrameHeader.inRange, hdef, hland,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, beq_self_eq_true, and_true]
  exact ⟨⟨⟨⟨hlen, ht⟩, hfl⟩, hid⟩, hm⟩

theorem continuation_valid (id : Nat) (eh : Bool) (x : Bytes) (hx : x.length ≤ chunkSize)
    (hid : id ≤ Http2.maxStreamId) (m : Nat) (hm : Http2.minMaxFrameSize ≤ m) :
    (Http2.Frame.continuation id eh x).header.sendValid m = true := by
  simp only [Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
    Http2.Frame.flagBits, Http2.Frame.streamId, Http2.FrameType.toNat]
  unfold chunkSize at hx
  unfold Http2.minMaxFrameSize at hm
  apply sendValid_of m _ 9 _ id 4 (by omega) (by omega) (by decide) (by cases eh <;> decide) hid rfl
  cases eh <;> decide

theorem headers_valid (id : Nat) (es eh : Bool) (x : Bytes) (hx : x.length ≤ chunkSize)
    (hid : id ≤ Http2.maxStreamId) (m : Nat) (hm : Http2.minMaxFrameSize ≤ m) :
    (Http2.Frame.headers id es eh none none x).header.sendValid m = true := by
  simp only [Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
    Http2.Frame.flagBits, Http2.Frame.streamId, Http2.FrameType.toNat, Http2.padPrefix,
    Http2.padSuffix, List.nil_append, List.append_nil]
  unfold chunkSize at hx
  unfold Http2.minMaxFrameSize at hm
  apply sendValid_of m _ 1 _ id 0x2d (by omega) (by omega) (by decide)
    (by cases es <;> cases eh <;> decide) hid rfl
  cases es <;> cases eh <;> decide

theorem pushPromise_valid (id p : Nat) (eh : Bool) (x : Bytes) (hx : x.length ≤ chunkSize)
    (hid : id ≤ Http2.maxStreamId) (m : Nat) (hm : Http2.minMaxFrameSize ≤ m) :
    (Http2.Frame.pushPromise id eh none p x).header.sendValid m = true := by
  simp only [Http2.Frame.header, Http2.Frame.payload, Http2.Frame.frameType,
    Http2.Frame.flagBits, Http2.Frame.streamId, Http2.FrameType.toNat, Http2.padPrefix,
    Http2.padSuffix, List.nil_append, List.append_nil, List.length_append, Http2.beBytes,
    List.length_map, Wire.length_beBytes]
  unfold chunkSize at hx
  unfold Http2.minMaxFrameSize at hm
  apply sendValid_of m _ 5 _ id 12 (by omega) (by omega) (by decide)
    (by cases eh <;> decide) hid rfl
  cases eh <;> decide

theorem continuations_valid (id : Nat) (xs : List Bytes) (hxs : ∀ y ∈ xs, y.length ≤ chunkSize)
    (hid : id ≤ Http2.maxStreamId) (m : Nat) (hm : Http2.minMaxFrameSize ≤ m) :
    ∀ f ∈ continuations id xs, f.header.sendValid m = true := by
  intro f hf
  induction xs with
  | nil => simp [continuations] at hf
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [continuations, List.mem_singleton] at hf
      subst hf
      exact continuation_valid id true x (hxs x (by simp)) hid m hm
    | cons y rest' =>
      simp only [continuations, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact continuation_valid id false x (hxs x (by simp)) hid m hm
      · exact ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) (by simpa [continuations] using hf)


/-! ## Two facts about the spec transition the writer needs

The peer's SETTINGS_MAX_FRAME_SIZE stays at least 16,384, and every queued HEADERS
or PUSH_PROMISE names a stream identifier of at most 2^31-1. Each function of
the transition is shown to keep the first and to queue field sections only on
valid identifiers (`Good`). -/

/-- Messages that a queued field section carries. -/
def Opens : Message → Bool
  | .headers _ | .interim _ | .pushPromise _ => true
  | _ => false

/-- RFC 9113 §5.1.1: a queued frame that carries a field section names a valid
stream identifier. -/
def WireOK : Wire → Prop
  | .frame id m => Opens m = true → id ≤ MaxWindow
  | _ => True

/-- The peer's SETTINGS_MAX_FRAME_SIZE is at least 16,384. -/
def PeerOK (c : Connection) : Prop := Http2.minMaxFrameSize ≤ c.peerSettings.maxFrameSize

/-- What each function of the transition keeps: the connection it returns has
`PeerOK`, and every frame it queues has `WireOK`. -/
def Good (r : Output × Connection) : Prop := PeerOK r.2 ∧ ∀ w ∈ r.1.wire, WireOK w

@[simp] theorem put_peer (c : Connection) (id : Nat) (s : Stream) :
    (Put c id s).peerSettings = c.peerSettings := rfl
@[simp] theorem establish_peer (c : Connection) (id : Nat) (s : Stream) :
    (Establish c id s).peerSettings = c.peerSettings := by
  unfold Establish; split <;> rfl
@[simp] theorem debit_peer (c : Connection) (d : Direction) (m : Message) :
    (DebitConnection c d m).peerSettings = c.peerSettings := by
  unfold DebitConnection; split <;> (try split) <;> rfl
@[simp] theorem discard_peer (c : Connection) (m : Message) :
    (DiscardData c m).peerSettings = c.peerSettings := by
  unfold DiscardData; split <;> rfl
@[simp] theorem localWindow_peer (c : Connection) (d : Int) :
    (LocalWindow c d).peerSettings = c.peerSettings := rfl

theorem good_fail (c : Connection) (e : ErrorCode) (hc : PeerOK c) : Good (Fail c e) := by
  refine ⟨hc, ?_⟩
  intro w hw
  simp only [Fail, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> trivial

theorem good_reset (c : Connection) (id : Nat) (e : ErrorCode) (send : Bool) (hc : PeerOK c) :
    Good (Reset c id e send) := by
  refine ⟨by simpa [Reset, PeerOK] using hc, ?_⟩
  intro w hw
  simp only [Reset] at hw
  split at hw
  · simp only [List.mem_singleton] at hw; subst hw; intro h; cases h
  · cases hw

theorem good_receiveGoaway (c : Connection) (l : Nat) (e : ErrorCode) (hc : PeerOK c) :
    Good (ReceiveGoaway c l e) := ⟨hc, by simp [ReceiveGoaway]⟩

theorem applySetting_peer (c c' : Connection) (x : Http2Spec.Setting) (hc : PeerOK c)
    (h : ApplySetting c x = .ok c') : PeerOK c' := by
  cases x <;> simp only [ApplySetting] at h <;> (try split at h) <;> (try cases h) <;>
    first
    | exact hc
    | (rename_i hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1)

theorem applySettings_peer (c c' : Connection) (xs : List Http2Spec.Setting) (hc : PeerOK c)
    (h : ApplySettings c xs = .ok c') : PeerOK c' := by
  induction xs generalizing c with
  | nil => injection h with h; subst h; exact hc
  | cons x xs ih =>
    unfold ApplySettings at h
    split at h
    · rename_i c₁ h₁
      exact ih c₁ (applySetting_peer c c₁ x hc h₁) h
    · cases h

theorem good_receiveSettings (c : Connection) (xs : List Http2Spec.Setting) (hc : PeerOK c) :
    Good (ReceiveSettings c xs) := by
  unfold ReceiveSettings
  split
  · rename_i c' h
    refine ⟨applySettings_peer c c' xs hc h, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw; intro h; cases h
  · exact good_fail c _ hc

theorem good_receiveAck (c : Connection) (hc : PeerOK c) : Good (ReceiveAck c) := by
  unfold ReceiveAck
  split
  · exact ⟨hc, by simp⟩
  · split
    · exact ⟨hc, by simp⟩
    · refine ⟨hc, ?_⟩
      intro w hw
      simp only [List.mem_singleton] at hw; subst hw; intro h; cases h

theorem good_ite {p : Prop} {_ : Decidable p} {x y : Output × Connection} (hx : p → Good x)
    (hy : ¬ p → Good y) : Good (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem peer_ite {p : Prop} {_ : Decidable p} {x y : Connection} (hx : PeerOK x) (hy : PeerOK y) :
    PeerOK (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx
  · simp only [h, ↓reduceIte]; exact hy

theorem good_mk (o : Output) (c : Connection) (hc : PeerOK c) (ho : ∀ w ∈ o.wire, WireOK w) :
    Good (pure (o, c) : Id (Output × Connection)) := ⟨hc, ho⟩

macro "good_split" : tactic =>
  `(tactic| repeat' (first | (apply good_ite <;> intro) | dsimp only [Id.pure_eq]))

set_option maxHeartbeats 4000000 in
theorem good_acceptFrame (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : PeerOK c) (hid : d = .send → Opens m = true → id ≤ MaxWindow) :
    Good (AcceptFrame c d id m) := by
  have out : ∀ w ∈ (if d == .send then [Wire.frame id m] else []), WireOK w := by
    intro w hw
    split at hw
    · rename_i hd
      simp only [List.mem_singleton] at hw; subst hw
      exact hid (by simpa using hd)
    · cases hw
  unfold AcceptFrame
  simp only [Id.run]
  apply good_ite <;> intro h0 <;> cases m <;> dsimp only <;> good_split
  all_goals first
    | exact good_receiveGoaway c _ _ hc
    | exact good_receiveSettings c _ hc
    | exact good_receiveAck c hc
    | exact good_mk _ _ hc out
    | exact good_mk _ _ hc (by simp [WireOK, Opens])
    | exact good_mk _ _ (by simpa [PeerOK] using hc) out
    | exact good_mk _ _ (peer_ite hc hc) out


theorem frameError_high (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : MaxWindow < id) : FrameError c d id m = some (Scope d true .protocolError) := by
  unfold FrameError
  simp only [Id.run]
  have h' : (id > MaxWindow) = True := eq_true h
  simp only [h', ↓reduceIte]
  rfl

theorem frameError_none_bound (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (h : FrameError c d id m = none) : id ≤ MaxWindow := by
  by_cases hb : MaxWindow < id
  · rw [frameError_high c d id m hb] at h; cases h
  · omega

theorem good_put (o : Output) (c c' : Connection) (g : Good (o, c))
    (hp : c'.peerSettings = c.peerSettings) : Good (o, c') :=
  ⟨by simpa [PeerOK, hp] using g.1, g.2⟩

theorem good_closed (ch : Choice) (c : Connection) (id : Nat) (m : Message) (hc : PeerOK c) :
    Good (Closed ch c id m) := by
  unfold Closed
  generalize (if ClosedPermitted c id m ch.closed = true then ch.closed else ClosedDefault c id m) = p
  cases p
  · exact good_acceptFrame c .receive id m hc (fun h => nomatch h)
  · refine ⟨by simpa [PeerOK] using hc, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw; intro h; cases h
  · exact good_fail c _ hc
  · exact good_fail c _ hc

theorem good_handleFrame (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : PeerOK c) : Good (HandleFrame ch c d id m) := by
  unfold HandleFrame
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · exact ⟨by simpa [PeerOK] using hc, by simp⟩
  generalize hfe : FrameError c d id m = fe
  cases fe with
  | none =>
    apply good_ite <;> intro _
    · exact good_closed ch c id m hc
    · exact good_acceptFrame c d id m hc (fun _ _ => frameError_none_bound c d id m hfe)
  | some f =>
    cases f with
    | blocked => exact ⟨hc, by simp⟩
    | connection e => exact good_fail c e hc
    | stream e =>
      dsimp only
      split
      · exact good_fail c _ hc
      · apply good_ite <;> intro _
        · exact good_fail c _ hc
        · have g := good_reset (DiscardData (DebitConnection c d m) m) id (StreamCode ch e) true
            (by simpa [PeerOK] using hc)
          exact ⟨g.1, g.2⟩

theorem good_protocolFault (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (hc : PeerOK c) :
    Good (ProtocolFault ch c id e) := by
  unfold ProtocolFault
  dsimp only
  apply good_ite <;> intro _
  · exact good_closed ch c id _ hc
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · have g := good_reset (Establish c id
      { Lookup c id with
        state := Finish .opened .receive e
        sendWindow := c.peerSettings.initialWindowSize
        recvWindow := c.localSettings.initialWindowSize
        requested := true }) id .protocolError true (by simpa [PeerOK] using hc)
    exact ⟨g.1, g.2⟩
  · have g := good_reset c id .protocolError true hc
    exact ⟨g.1, g.2⟩

theorem good_malformedHeaders (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (hc : PeerOK c) :
    Good (MalformedHeaders ch c id e) := by
  unfold MalformedHeaders
  apply good_ite <;> intro _
  · exact ⟨hc, by simp⟩
  split
  · exact good_handleFrame ch c _ id _ hc
  · exact good_protocolFault ch c id e hc

theorem good_malformedPromise (ch : Choice) (c : Connection) (id p : Nat) (hc : PeerOK c) :
    Good (MalformedPromise ch c id p) := by
  unfold MalformedPromise
  have g := good_handleFrame ch c .receive id (.pushPromise p) hc
  dsimp only
  apply good_ite <;> intro _
  · apply good_ite <;> intro _
    · have g' := good_fail (HandleFrame ch c .receive id (.pushPromise p)).2 .protocolError g.1
      exact ⟨g'.1, g'.2⟩
    · have g' := good_reset (HandleFrame ch c .receive id (.pushPromise p)).2 p .protocolError true g.1
      refine ⟨g'.1, ?_⟩
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with hw | hw
      · exact g.2 w hw
      · exact g'.2 w hw
  · exact g

theorem good_informational (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (st : Nat)
    (hc : PeerOK c) : Good (Informational ch c id e st) := by
  unfold Informational
  dsimp only
  apply good_ite <;> intro _
  · exact ⟨hc, by simp⟩
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id e hc
  split
  · exact good_handleFrame ch c _ id _ hc
  · apply good_ite <;> intro _
    · exact good_closed ch c id _ hc
    · exact ⟨by simpa [PeerOK] using hc, by simp⟩

theorem good_sized (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (n : Nat) (hc : PeerOK c) :
    Good (Sized ch c id e n) := by
  unfold Sized
  dsimp only
  apply good_ite <;> intro _
  · exact good_handleFrame ch c _ id _ hc
  apply good_ite <;> intro _
  · exact good_malformedHeaders ch c id e hc
  have g := good_handleFrame ch c .receive id (.headers e) hc
  apply good_ite <;> intro _
  · exact good_put _ _ _ g rfl
  · exact g


theorem good_semanticHeaders (ch : Choice) (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (hc : PeerOK c) : Good (SemanticHeaders ch c id last f) := by
  unfold SemanticHeaders
  dsimp only
  split
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    · rename_i length _
      have g : Good (match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
        cases length
        · exact good_handleFrame ch c _ id _ hc
        · exact good_sized ch c id last _ hc
      apply good_ite <;> intro _
      · exact g
      · exact good_put _ _ _ g rfl
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    apply good_ite <;> intro _
    · exact good_informational ch c id last _ hc
    rename_i length _ _
    have g : ∀ b : Bool, Good (if b then HandleFrame ch c .receive id (.headers last)
        else match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
      intro b
      apply good_ite <;> intro _
      · exact good_handleFrame ch c _ id _ hc
      · cases length
        · exact good_handleFrame ch c _ id _ hc
        · exact good_sized ch c id last _ hc
    apply good_ite <;> intro _
    · exact g _
    · exact good_put _ _ _ (g _) rfl
  · apply good_ite <;> intro _
    · exact good_malformedHeaders ch c id last hc
    · exact good_handleFrame ch c _ id _ hc
  · exact good_malformedHeaders ch c id last hc

theorem good_sendHeaders (c : Connection) (id : Nat) (last : Bool) (f : Fields) (hc : PeerOK c) :
    Good (SendHeaders c id last f) := by
  have send : ∀ (length : Option Nat) (empty tunnel : Bool),
      Good (if (last && !empty && !tunnel && length.any (· != 0)) = true then (({} : Output), c) else
        if (HandleFrame {} c .send id (.headers last)).1.wire.isEmpty = true then
          HandleFrame {} c .send id (.headers last)
        else ((HandleFrame {} c .send id (.headers last)).1,
          Put (HandleFrame {} c .send id (.headers last)).2 id
            { Lookup (HandleFrame {} c .send id (.headers last)).2 id with
              sendDeclared := if empty || tunnel then none else length.map capLength
              sendNoContent := empty
              tunnel := tunnel })) := by
    intro length empty tunnel
    have g := good_handleFrame {} c .send id (.headers last) hc
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    apply good_ite <;> intro _
    · exact g
    · exact good_put _ _ _ g rfl
  unfold SendHeaders
  dsimp only
  split
  · apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · rename_i length _
      have g := send length false false
      apply good_ite <;> intro _
      · exact g
      · exact good_put _ _ _ g rfl
  · apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact ⟨hc, by simp⟩
      · exact good_handleFrame {} c _ id _ hc
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact send _ _ _
  · apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact good_handleFrame {} c _ id _ hc
  · exact ⟨hc, by simp⟩

theorem good_complete (ch : Choice) (c : Connection) (id : Nat) (b : Block) (f : Fields)
    (hc : PeerOK c) : Good (Complete ch c id b f) := by
  unfold Complete
  split
  · exact ⟨hc, by simp⟩
  · exact good_handleFrame ch c _ id _ hc
  · exact good_sized ch c id _ _ hc
  · exact good_handleFrame ch c _ id _ hc
  · exact good_informational ch c id _ _ hc
  · exact good_malformedHeaders ch c id _ hc
  · exact good_handleFrame ch c _ id _ hc
  · exact good_malformedPromise ch c id _ hc
  · exact good_malformedPromise ch c id _ hc
  · exact good_semanticHeaders ch c id _ _ hc
  · exact good_semanticHeaders ch c id _ _ hc
  · exact good_semanticHeaders ch c id _ _ hc
  · apply good_ite <;> intro _
    · exact good_malformedPromise ch c id _ hc
    · rename_i p _ _ _ _
      have g := good_handleFrame ch c .receive id (.pushPromise p) hc
      dsimp only
      apply good_ite <;> intro _
      · exact good_put _ _ _ g rfl
      · exact g
  · exact good_malformedPromise ch c id _ hc
  · exact good_malformedPromise ch c id _ hc

theorem good_assemble (ch : Choice) (c : Connection) (d : Direction) (id : Nat) (m : Message)
    (hc : PeerOK c) : Good (Assemble ch c d id m) := by
  unfold Assemble
  apply good_ite <;> intro _
  · exact good_handleFrame {} c d id m hc
  split
  · apply good_ite <;> intro _
    · split
      · exact ⟨hc, by simp⟩
      · exact good_complete ch _ id _ _ hc
    · exact good_fail c _ hc
  · exact good_fail c _ hc
  · exact good_fail c _ hc
  · apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact good_fail c _ hc
      · exact good_reset c id _ true hc
    · exact ⟨hc, by simp⟩
  · exact good_informational ch c id _ _ hc
  · split
    · apply good_ite <;> intro _
      · exact good_fail c _ hc
      · exact ⟨hc, by simp⟩
    · exact good_complete ch c id _ _ hc
  · split
    · apply good_ite <;> intro _
      · exact good_fail c _ hc
      · exact ⟨hc, by simp⟩
    · exact good_complete ch c id _ _ hc
  · exact good_handleFrame ch c _ id _ hc

theorem good_sizeError (ch : Choice) (c : Connection) (id : Nat) (f : SizeFault) (hc : PeerOK c) :
    Good (SizeError ch c id f) := by
  unfold SizeError
  dsimp only
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · exact good_fail c _ hc
  apply good_ite <;> intro _
  · refine ⟨by simpa [PeerOK] using hc, ?_⟩
    intro w hw
    simp only [List.mem_singleton] at hw; subst hw; intro h; cases h
  · exact good_reset _ id _ true (by simpa [PeerOK] using hc)

theorem good_shutdown (c : Connection) (last : Nat) (hc : PeerOK c) : Good (Shutdown c last) := by
  refine ⟨hc, ?_⟩
  intro w hw
  simp only [Shutdown, List.mem_singleton] at hw; subst hw; trivial

theorem good_transportLost (c : Connection) (hc : PeerOK c) : Good (TransportLost c) :=
  ⟨hc, by simp [TransportLost]⟩

theorem good_advance (ch : Choice) (c : Connection) (input : Http2Spec.Input) (hc : PeerOK c) :
    Good (Advance ch c input) := by
  unfold Advance
  apply good_ite <;> intro _
  · exact ⟨hc, by simp⟩
  cases input with
  | frame d id m =>
    dsimp only
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · exact ⟨hc, by simp⟩
      · exact good_assemble ch c d id m hc
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    apply good_ite <;> intro _
    · exact good_assemble ch c d id m hc
    split
    · exact good_assemble ch _ d id _ hc
    · exact good_fail c _ hc
  | sizeError id f =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    apply good_ite <;> intro _
    · exact good_fail c _ hc
    · exact good_sizeError ch c id f hc
  | settings v =>
    dsimp only
    apply good_ite <;> intro _
    · apply good_ite <;> intro _
      · refine ⟨hc, ?_⟩
        intro w hw
        simp only [List.mem_singleton] at hw; subst hw; intro h; cases h
      · exact ⟨hc, by simp⟩
    · exact ⟨hc, by simp⟩
  | deliver id bytes =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact ⟨hc, by simp⟩
  | endStream id =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact ⟨hc, by simp⟩
  | closed id =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact ⟨hc, by simp⟩
  | connectionError e => exact good_fail c e hc
  | shutdown last =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_shutdown c last hc
    · exact ⟨hc, by simp⟩
  | finish =>
    dsimp only
    apply good_ite <;> intro _
    · split
      · refine ⟨hc, ?_⟩
        intro w hw
        simp only [List.mem_singleton] at hw; subst hw; trivial
      · refine ⟨hc, ?_⟩
        intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> trivial
    · exact ⟨hc, by simp⟩
  | pause => exact ⟨hc, by simp⟩
  | sendHeaders id last f =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact good_sendHeaders c id last f hc
  | tick ms => exact ⟨hc, by simp⟩
  | settingsTimeout =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_fail c _ hc
    · exact ⟨hc, by simp⟩
  | transportLost =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact good_transportLost c hc
  | terminate =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · refine ⟨hc, ?_⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> trivial
  | tunnelConnected id =>
    dsimp only
    apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · exact ⟨hc, by simp⟩
  | tunnelFailed id =>
    dsimp only
    apply good_ite <;> intro _
    · exact good_reset c id _ true hc
    · exact ⟨hc, by simp⟩


/-- RFC 9113 §5.1.1: the stream a queued field section goes on is a valid
identifier. -/
def Sendable : Transmission → Prop
  | .headers id _ _ | .pushPromise id _ _ => id ≤ MaxWindow
  | _ => True

/-- What every reachable spec state satisfies for the writer: the peer's
SETTINGS_MAX_FRAME_SIZE is at least 16,384 (RFC 9113 §4.2, §6.5.2), and every
queued field section names a valid stream. -/
def Writable (s : State) : Prop :=
  Http2.minMaxFrameSize ≤ s.engine.peerSettings.maxFrameSize ∧ ∀ t ∈ s.wire, Sendable t

theorem good_receive (ch : Choice) (s : State) (f : Frame) (decoded : Option (List Field))
    (hc : PeerOK s.engine) : Good (receive ch s f decoded) := by
  unfold receive
  dsimp only
  have g : ∀ (b : Bool) (a : Http2Spec.Input),
      Good (if b = true then Fail s.engine .compressionError else Advance ch s.engine a) := by
    intro b a
    apply good_ite <;> intro _
    · exact good_fail _ _ hc
    · exact good_advance ch _ a hc
  apply good_ite <;> intro _
  · exact g _ _
  split
  · exact g _ _
  · rename_i j _ _
    refine ⟨(good_reset _ j .enhanceYourCalm true (g _ _).1).1, ?_⟩
    intro w hw
    simp only [List.mem_append] at hw
    rcases hw with hw | hw
    · exact (g _ _).2 w hw
    · exact (good_reset _ j .enhanceYourCalm true (g _ _).1).2 w hw

theorem good_sendSettings (c : Connection) (entries : List Setting) (hc : PeerOK c) :
    Good (sendSettings c entries) := by
  unfold sendSettings
  dsimp only
  split
  · exact ⟨hc, by simp⟩
  · apply good_ite <;> intro _
    · exact ⟨hc, by simp⟩
    · refine ⟨hc, ?_⟩
      intro w hw
      simp only [List.mem_singleton] at hw; subst hw; intro h; cases h

theorem good_receiveChecked (ch : Choice) (s : State) (frame : Frame)
    (decoded : Option (List Field)) (hc : PeerOK s.engine) :
    Good (receiveChecked ch s frame decoded) := by
  unfold receiveChecked
  dsimp only
  split
  · exact good_receive ch s frame decoded hc
  · repeat' first | exact good_advance _ _ _ hc | split

theorem transmission_sendable (input : Input) (w : Wire) (hw : WireOK w) :
    Sendable (transmission input w) := by
  cases w with
  | frame id m =>
    cases m <;> simp only [transmission] <;> (try split) <;> first | trivial | exact hw rfl
  | goaway => trivial
  | closeTransport => trivial

theorem enqueue_mem (s : State) (input : Input) (c' : Connection) (new : List Transmission)
    (t : Transmission) (ht : t ∈ enqueue s input c' new) : t ∈ s.wire ∨ t ∈ new := by
  unfold enqueue at ht
  simp only [List.mem_append] at ht
  rcases ht with ht | ht
  · left
    repeat' split at ht
    all_goals first
      | exact ht
      | exact List.mem_of_mem_drop ht
      | exact List.mem_of_mem_take ht
      | exact List.mem_of_mem_drop (List.mem_of_mem_take ht)
      | cases ht
  · exact Or.inr ht

theorem writable_mk (st s : State) (input : Input) (r : Output × Connection) (g : Good r)
    (hs : ∀ t ∈ s.wire, Sendable t) (ext : List Transmission) (hext : ∀ t ∈ ext, Sendable t)
    (he : st.engine = r.2)
    (hw : st.wire = enqueue s input r.2 (r.1.wire.map (transmission input) ++ ext)) :
    Writable st := by
  refine ⟨he ▸ g.1, ?_⟩
  intro t ht
  rw [hw] at ht
  rcases enqueue_mem _ _ _ _ t ht with ht | ht
  · exact hs t ht
  · simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ⟨w, hw, rfl⟩ | ht
    · exact transmission_sendable input w (g.2 w hw)
    · exact hext t ht

set_option maxHeartbeats 2000000 in
theorem baseAdvance_writable (ch : Choice) (s : State) (input : Input) (hs : Writable s) :
    Writable (baseAdvance ch s input) := by
  have hc : PeerOK s.engine := hs.1
  unfold baseAdvance
  cases input
  case rttEstimate ms =>
    dsimp only
    exact writable_mk _ s _ (({} : Output), { s.engine with rtt := ms }) ⟨hc, by simp⟩ hs.2 []
      (by simp) rfl rfl
  case drainWire =>
    dsimp only
    exact writable_mk _ s _ (({} : Output), stampWritten s s.engine) ⟨hc, by simp⟩ hs.2 []
      (by simp) rfl rfl
  all_goals dsimp only
  all_goals first
    | refine writable_mk _ s _ _ ?_ hs.2 _ ?_ rfl rfl
    | refine writable_mk _ s _ (({} : Output), s.engine) ⟨hc, by simp⟩ hs.2 _ ?_ rfl rfl
  all_goals first
    | exact good_receiveChecked ch s _ _ hc
    | exact good_advance _ _ _ hc
    | exact good_sendSettings _ _ hc
    | (intro t ht; split at ht <;> simp only [List.mem_singleton, List.not_mem_nil] at ht; subst ht; trivial)
    | (intro t ht; cases ht)
    | (apply good_ite <;> intro _ <;> first | exact good_advance _ _ _ hc | exact ⟨hc, by simp⟩)
    | (apply good_ite <;> intro _
       · exact ⟨hc, by simp⟩
       · apply good_ite <;> intro _
         · exact good_put _ _ _ (good_advance _ _ _ hc) rfl
         · exact good_advance _ _ _ hc)


/-! ### A field block on an invalid stream identifier sends no RST_STREAM

`proposed` answers a malformed request with a 400 response on its stream only
when a RST_STREAM on that stream was queued. For a stream identifier above
2^31-1 the transition fails the connection or ignores the frame, and queues no
RST_STREAM; so the response never names an invalid stream. -/

def NoReset (o : Output) : Prop := ∀ w ∈ o.wire, ∀ j e, w ≠ .frame j (.reset e)

def Calm (c : Connection) (r : Output × Connection) : Prop :=
  NoReset r.1 ∧ (r.2.failure.isSome = true ∨
    ∀ j, (r.2.streams j).state = .reservedRemote → (c.streams j).state = .reservedRemote)

theorem calm_ite {c : Connection} {p : Prop} {_ : Decidable p} {x y : Output × Connection}
    (hx : p → Calm c x) (hy : ¬ p → Calm c y) : Calm c (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem calm_fail (c c' : Connection) (e : ErrorCode) : Calm c (Fail c' e) := by
  refine ⟨?_, Or.inl rfl⟩
  intro w hw j e' h
  simp only [Fail, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> cases h

theorem calm_streams (c c' : Connection) (o : Output) (ho : o.wire = [])
    (hs : c'.streams = c.streams) : Calm c (o, c') := by
  refine ⟨by simp [NoReset, ho], Or.inr ?_⟩
  intro j hj
  simpa [hs] using hj

@[simp] theorem debit_streams (c : Connection) (d : Direction) (m : Message) :
    (DebitConnection c d m).streams = c.streams := by
  unfold DebitConnection; split <;> (try split) <;> rfl
@[simp] theorem discard_streams (c : Connection) (m : Message) :
    (DiscardData c m).streams = c.streams := by
  unfold DiscardData; split <;> rfl

theorem lookup_reserved (c : Connection) (id : Nat)
    (h : (Lookup c id).state = .reservedRemote) : (c.streams id).state = .reservedRemote := by
  unfold Lookup at h
  dsimp only at h
  by_cases hi : (c.streams id).state = .idle
  · rw [hi] at h ⊢
    split at h <;> split at h <;> simp_all
  · have hb : ((c.streams id).state == .idle) = false := by simpa using hi
    simpa [hb] using h

theorem calm_put_lookup (c c' : Connection) (o : Output) (id : Nat) (s : Stream)
    (h : Calm c (o, c')) (hst : s.state = (Lookup c' id).state) : Calm c (o, Put c' id s) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hf | hr
  · exact Or.inl hf
  · refine Or.inr ?_
    intro j hj
    simp only [Put, Records.get_put] at hj
    split at hj
    · rename_i hji
      subst hji
      exact hr j (lookup_reserved c' j (hst ▸ hj))
    · exact hr j hj

theorem calm_of_streams {c c₁ : Connection} {r : Output × Connection} (hs : c₁.streams = c.streams)
    (h : Calm c₁ r) : Calm c r := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hf | hr
  · exact Or.inl hf
  · exact Or.inr (fun j hj => hs ▸ hr j hj)

theorem calm_handle (ch : Choice) (c : Connection) (id : Nat) (m : Message) (hid : MaxWindow < id) :
    Calm c (HandleFrame ch c .receive id m) := by
  unfold HandleFrame
  apply calm_ite <;> intro _
  · exact calm_fail c c _
  apply calm_ite <;> intro _
  · exact calm_streams c _ _ rfl (by simp)
  rw [frameError_high c .receive id m hid]
  exact calm_fail c c _

theorem calm_malformed (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (hid : MaxWindow < id) :
    Calm c (MalformedHeaders ch c id e) := by
  unfold MalformedHeaders
  apply calm_ite <;> intro _
  · exact calm_streams c c _ rfl rfl
  rw [frameError_high c .receive id _ hid]
  exact calm_handle ch c id _ hid

theorem calm_informational (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (st : Nat)
    (hid : MaxWindow < id) : Calm c (Informational ch c id e st) := by
  unfold Informational
  dsimp only
  apply calm_ite <;> intro _
  · exact calm_streams c c _ rfl rfl
  apply calm_ite <;> intro _
  · exact calm_malformed ch c id e hid
  rw [frameError_high c .receive id _ hid]
  exact calm_handle ch c id _ hid

theorem calm_sized (ch : Choice) (c : Connection) (id : Nat) (e : Bool) (n : Nat)
    (hid : MaxWindow < id) : Calm c (Sized ch c id e n) := by
  unfold Sized
  dsimp only
  apply calm_ite <;> intro _
  · exact calm_handle ch c id _ hid
  apply calm_ite <;> intro _
  · exact calm_malformed ch c id e hid
  apply calm_ite <;> intro _
  · exact calm_put_lookup c _ _ id _ (calm_handle ch c id _ hid) rfl
  · exact calm_handle ch c id _ hid

theorem calm_semantic (ch : Choice) (c : Connection) (id : Nat) (last : Bool) (f : Fields)
    (hid : MaxWindow < id) : Calm c (SemanticHeaders ch c id last f) := by
  unfold SemanticHeaders
  dsimp only
  split
  · apply calm_ite <;> intro _
    · exact calm_malformed ch c id last hid
    · rename_i length _
      have g : Calm c (match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
        cases length
        · exact calm_handle ch c id _ hid
        · exact calm_sized ch c id last _ hid
      apply calm_ite <;> intro _
      · exact g
      · exact calm_put_lookup c _ _ id _ g rfl
  · apply calm_ite <;> intro _
    · exact calm_malformed ch c id last hid
    apply calm_ite <;> intro _
    · exact calm_informational ch c id last _ hid
    rename_i length _ _
    have g : ∀ b : Bool, Calm c (if b then HandleFrame ch c .receive id (.headers last)
        else match length with
          | none => HandleFrame ch c .receive id (.headers last)
          | some n => Sized ch c id last n) := by
      intro b
      apply calm_ite <;> intro _
      · exact calm_handle ch c id _ hid
      · cases length
        · exact calm_handle ch c id _ hid
        · exact calm_sized ch c id last _ hid
    apply calm_ite <;> intro _
    · exact g _
    · exact calm_put_lookup c _ _ id _ (g _) rfl
  · apply calm_ite <;> intro _
    · exact calm_malformed ch c id last hid
    · exact calm_handle ch c id _ hid
  · exact calm_malformed ch c id last hid

theorem calm_complete (ch : Choice) (c : Connection) (id j : Nat) (e : Bool) (f : Fields)
    (hid : MaxWindow < id) : Calm c (Complete ch c id (.headers j e) f) := by
  unfold Complete
  cases f
  · exact calm_streams c c _ rfl rfl
  · exact calm_handle ch c id _ hid
  · exact calm_informational ch c id _ _ hid
  · exact calm_malformed ch c id _ hid
  · exact calm_sized ch c id _ _ hid
  · exact calm_semantic ch c id _ _ hid
  · exact calm_semantic ch c id _ _ hid
  · exact calm_semantic ch c id _ _ hid

theorem calm_assemble (ch : Choice) (c : Connection) (id : Nat) (m : Message) (hid : MaxWindow < id)
    (hm : (∃ e dep f, m = .headersFrame e dep f) ∨
      ((∃ f, m = .continuation f) ∧ ∀ j p, c.block ≠ some (.promise j p))) :
    Calm c (Assemble ch c .receive id m) := by
  unfold Assemble
  apply calm_ite <;> intro hd
  · cases hd
  rcases hm with ⟨e, dep, f, rfl⟩ | ⟨⟨f, rfl⟩, hb⟩
  · rcases hblock : c.block with _ | b
    · dsimp only
      cases f
      all_goals first
        | (dsimp only; apply calm_ite <;> intro _
           · exact calm_fail c c _
           · exact calm_streams c _ _ rfl rfl)
        | exact calm_complete ch c id id e _ hid
    · exact calm_fail c c _
  · rcases hblock : c.block with _ | b
    · exact calm_fail c c _
    · dsimp only
      apply calm_ite <;> intro _
      · cases f
        · exact calm_streams c c _ rfl rfl
        all_goals first
          | (cases b with
             | headers j e => exact calm_of_streams rfl (calm_complete ch _ id j e _ hid)
             | promise j p => exact absurd hblock (hb j p))
      · exact calm_fail c c _

theorem calm_advance (ch : Choice) (c : Connection) (id : Nat) (m : Message) (hid : MaxWindow < id)
    (hm : (∃ e dep f, m = .headersFrame e dep f) ∨
      ((∃ f, m = .continuation f) ∧ ∀ j p, c.block ≠ some (.promise j p))) :
    Calm c (Advance ch c (.frame .receive id m)) := by
  unfold Advance
  apply calm_ite <;> intro _
  · exact calm_streams c c _ rfl rfl
  dsimp only
  apply calm_ite <;> intro hd
  · cases hd
  apply calm_ite <;> intro _
  · exact calm_streams c c _ rfl rfl
  apply calm_ite <;> intro _
  · exact calm_assemble ch c id m hid hm
  split
  · exact calm_of_streams rfl (calm_assemble ch _ id _ hid (by
      rcases hm with ⟨e, dep, f, h⟩ | ⟨⟨f, h⟩, _⟩ <;> cases h))
  · exact calm_fail c c _


theorem receive_tail (c : Connection) (r : Output × Connection) (h : Calm c r) (P : Bool)
    (X : Nat → Output × Connection) :
    NoReset (if (r.2.failure.isSome || P) = true then (r.1, r.2) else
      match (r.2.streams.keys r.2.remoteHigh).filter (fun id =>
          (r.2.streams id).state == .reservedRemote && (c.streams id).state != .reservedRemote) with
      | [] => (r.1, r.2)
      | j :: _ => X j).1 := by
  by_cases hp : (r.2.failure.isSome || P) = true
  · simp only [hp, ↓reduceIte]; exact h.1
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hf : r.2.failure.isSome = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hp; exact hp.1
    have hnil : (r.2.streams.keys r.2.remoteHigh).filter (fun id =>
        (r.2.streams id).state == .reservedRemote && (c.streams id).state != .reservedRemote) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j _ hj
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hj
      rcases h.2 with hf' | hr
      · rw [hf] at hf'; cases hf'
      · exact hj.2 (hr j hj.1)
    rw [hnil]
    exact h.1

theorem receive_noReset (ch : Choice) (s : State) (f : Frame) (fs : List Field) (id : Nat)
    (hid : MaxWindow < id)
    (hf : (∃ es pad pri bytes, f = .headers id es true pad pri bytes) ∨
      ((∃ bytes, f = .continuation id true bytes) ∧ ∃ j e, s.engine.block = some (.headers j e))) :
    NoReset (receive ch s f (some fs)).1 := by
  unfold receive
  rcases hf with ⟨es, pad, pri, bytes, rfl⟩ | ⟨⟨bytes, rfl⟩, j, e, hb⟩
  · simp only [received, Option.isNone_some, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Bool.not_true]
    exact receive_tail _ _ (calm_advance ch s.engine id _ hid (Or.inl ⟨_, _, _, rfl⟩)) _ _
  · simp only [received, hb, Option.isNone_some, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    exact receive_tail _ _ (calm_advance ch s.engine id _ hid
      (Or.inr ⟨⟨_, rfl⟩, fun j' p h => by rw [hb] at h; cases h⟩)) _ _

theorem connectionError_noReset (ch : Choice) (c : Connection) (error : ErrorCode) :
    NoReset (Advance ch c (.connectionError error)).1 := by
  by_cases failed : c.failure.isSome = true <;> simp [Advance, failed, NoReset, Fail]

theorem receiveChecked_noReset (ch : Choice) (s : State) (f : Frame) (fs : List Field)
    (id : Nat) (hid : MaxWindow < id)
    (hf : (∃ es pad pri bytes, f = .headers id es true pad pri bytes) ∨
      ((∃ bytes, f = .continuation id true bytes) ∧ ∃ j e, s.engine.block = some (.headers j e))) :
    NoReset (receiveChecked ch s f (some fs)).1 := by
  have old := receive_noReset ch s f fs id hid hf
  rcases hf with ⟨es, pad, pri, bytes, rfl⟩ | ⟨⟨bytes, rfl⟩, _, _, _⟩
  all_goals
    unfold receiveChecked
    dsimp only
    split
    · exact old
    · simp only [Http2.Frame.header, Http2.Frame.frameType, Http2.FrameType.toNat, Http2.FrameType.ofNat]
      repeat' first | contradiction | exact connectionError_noReset _ _ _ | split


theorem transmission_rst (input : Input) (w : Wire) (j : Nat) (e : ErrorCode)
    (h : transmission input w = .frame (.rstStream j e)) : w = .frame j (.reset e) := by
  cases w with
  | frame id m =>
    cases m <;> simp only [transmission] at h <;> (try split at h) <;>
      first | (injection h with h; injection h with h1 h2; subst h1 h2; rfl) | cases h
  | goaway => cases h
  | closeTransport => cases h

theorem base_noRst (ch : Choice) (s : State) (f : Frame) (fs : List Field) (id : Nat)
    (hid : MaxWindow < id)
    (hf : (∃ es pad pri bytes, f = .headers id es true pad pri bytes) ∨
      ((∃ bytes, f = .continuation id true bytes) ∧ ∃ j e, s.engine.block = some (.headers j e))) :
    ∀ t ∈ (baseAdvance ch { s with wire := [], events := [], processFields := [] }
      (.receive f (some fs))).wire, ∀ e, t ≠ .frame (.rstStream id e) := by
  have hn := receiveChecked_noReset ch { s with wire := [], events := [], processFields := [] } f fs id hid hf
  intro t ht e he
  subst he
  unfold baseAdvance at ht
  dsimp only at ht
  rcases enqueue_mem _ _ _ _ _ ht with ht | ht
  · cases ht
  · simp only [List.append_nil, List.mem_map] at ht
    obtain ⟨w, hw, hwt⟩ := ht
    exact hn w hw id e (transmission_rst _ w id e hwt)

theorem writable_final (st s b : State) (input : Input) (E : Connection) (W resp : List Transmission)
    (f : Transmission → Transmission) (he : st.engine = E)
    (hw : st.wire = enqueue s input E W) (hsub : ∀ t ∈ W, t ∈ resp ++ b.wire.map f)
    (hE : E.peerSettings = b.engine.peerSettings)
    (hs : ∀ t ∈ s.wire, Sendable t) (hb : Writable b)
    (hf : ∀ t, Sendable t → Sendable (f t)) (hresp : ∀ t ∈ resp, Sendable t) : Writable st := by
  refine ⟨by rw [he, hE]; exact hb.1, ?_⟩
  intro t ht
  rw [hw] at ht
  rcases enqueue_mem _ _ _ _ t ht with ht | ht
  · exact hs t ht
  · have := hsub t ht
    simp only [List.mem_append, List.mem_map] at this
    rcases this with ht | ⟨t', ht', rfl⟩
    · exact hresp t ht
    · exact hf t' (hb.2 t' ht')

theorem mem_ite_filter {p : Prop} {_ : Decidable p} {l : List Transmission} {k : Transmission → Bool}
    {t : Transmission} (h : t ∈ (if p then l.filter k else l)) : t ∈ l := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact List.mem_of_mem_filter h
  · simpa only [hp, ↓reduceIte] using h

theorem replaceError_sendable (sel : Option ErrorCode) (dbg : Bytes) (t : Transmission)
    (h : Sendable t) : Sendable (replaceError sel dbg t) := by
  unfold replaceError
  split <;> trivial

theorem response_ok (R : Option Nat) (A : Nat → Bool) (W : List Transmission)
    (L : Nat → List Transmission) (hL : ∀ id, id ≤ MaxWindow → ∀ t ∈ L id, Sendable t)
    (hW : ∀ id, MaxWindow < id → R = some id → ∀ t ∈ W, ∀ e, t ≠ .frame (.rstStream id e)) :
    ∀ t ∈ (match R with
      | none => []
      | some id => if (A id && W.any (fun f => match f with
          | .frame (.rstStream sid _) => sid == id
          | _ => false)) = true then L id else []), Sendable t := by
  intro t ht
  cases hR : R with
  | none => simp only [hR] at ht; cases ht
  | some id =>
    simp only [hR] at ht
    by_cases hid : id ≤ MaxWindow
    · split at ht
      · exact hL id hid t ht
      · cases ht
    · split at ht
      · rename_i hc
        simp only [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨-, t', ht', hp⟩ := hc
        split at hp
        · rename_i sid e
          simp only [beq_iff_eq] at hp
          subst hp
          exact absurd rfl (hW sid (by omega) hR _ ht' e)
        · cases hp
      · cases ht

theorem writable_ite' {p : Prop} {_ : Decidable p} {x y : State} (hx : p → Writable x)
    (hy : ¬ p → Writable y) : Writable (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h


theorem writable_failed (s x : State) (input : Input) (e : ErrorCode) (hc : PeerOK s.engine)
    (he : x.engine = (Fail s.engine e).2)
    (hw : x.wire = List.map (transmission input) (Fail s.engine e).1.wire) : Writable x := by
  refine ⟨he ▸ (good_fail s.engine e hc).1, ?_⟩
  intro t ht
  rw [hw] at ht
  simp only [List.mem_map] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  exact transmission_sendable input w ((good_fail s.engine e hc).2 w hw)

theorem mem_ite_wire {p : Prop} {_ : Decidable p} {x y : State} {t : Transmission}
    (h : t ∈ (if p then x else y).wire) : t ∈ x.wire ∨ t ∈ y.wire := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact Or.inl h
  · simp only [hp, ↓reduceIte] at h; exact Or.inr h

theorem attempted_writable (options : Options) (s : State) (input : Input) (hs : Writable s) :
    Writable (attempted options s input) := by
  have hs0 : Writable { s with wire := [], events := [], processFields := [] } :=
    ⟨hs.1, by simp⟩
  unfold attempted
  cases input
  all_goals dsimp only
  case drainWire => exact baseAdvance_writable _ _ _ hs
  case drainEvent => exact baseAdvance_writable _ _ _ hs
  case drainFields => exact baseAdvance_writable _ _ _ hs
  all_goals apply writable_ite' <;> intro _
  all_goals try exact hs
  all_goals apply writable_final _ s _ _ _ _ _ _ rfl rfl
  all_goals try first
    | (intro t ht; exact mem_ite_filter ht)
    | exact replaceError_sendable _ _
    | exact hs.2
    | rfl
  case receive.hy.hresp =>
    rename_i frame decoded _
    refine response_ok _ _ _ _ ?_ ?_
    · intro id hid t ht
      repeat' split at ht
      all_goals first | (simp only [List.mem_singleton] at ht; subst ht; exact hid) | cases ht
    · intro id hid hR t ht e he
      subst he
      rcases mem_ite_wire ht with ht | ht
      · dsimp only at ht
        simp only [List.mem_map] at ht
        obtain ⟨w, hw, hwt⟩ := ht
        have := transmission_rst _ w id e hwt
        subst this
        simp [Fail] at hw
      · split at hR
        · cases hR
        cases decoded with
        | none => cases frame <;> simp at hR
        | some fs =>
          cases frame with
          | headers id' es eh pad pri bytes =>
            cases eh
            · simp at hR
            · have : id' = id := by dsimp only at hR; split at hR <;> simp_all
              subst this
              exact base_noRst _ _ _ fs id' hid (Or.inl ⟨_, _, _, _, rfl⟩) _ ht _ rfl
          | continuation id' eh bytes =>
            cases eh
            · simp at hR
            · dsimp only at hR
              split at hR
              · rename_i j e' hb
                have : id' = id := by split at hR <;> simp_all
                subst this
                exact base_noRst _ _ _ fs id' hid (Or.inr ⟨⟨_, rfl⟩, j, e', hb⟩) _ ht _ rfl
              · simp at hR
          | _ => simp at hR
  all_goals first
    | (intro t ht; cases ht)
    | (apply writable_ite' <;> intro _
       · exact writable_failed s _ _ _ hs.1 rfl rfl
       · exact baseAdvance_writable _ _ _ hs0)


/-- The connection error for a peer input that does not fit queues GOAWAY and
the transport close after at most the first old transmission. -/
theorem overflowed_writable (s : State) (hs : Writable s) : Writable (overflowed s) := by
  refine ⟨hs.1, ?_⟩
  intro t ht
  simp only [overflowed, Fail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with ht | rfl | rfl
  · split at ht
    · cases ht
    · exact hs.2 t (List.mem_of_mem_take ht)
  · trivial
  · trivial

theorem proposed_writable (options : Options) (s : State) (input : Input) (hs : Writable s) :
    Writable (proposed options s input) := by
  simp only [proposed]
  split
  · split
    · exact overflowed_writable s hs
    · exact hs
  · exact attempted_writable _ _ _ hs

theorem writable_step (s : State) (input : Input) (hs : Writable s) :
    Writable (advance {} s input) := by
  unfold advance
  split
  · have h := proposed_writable {} s input hs
    exact ⟨h.1, h.2⟩
  · exact hs


/-! ## Writing a queued transmission -/

def sectionFields : Transmission → List Field
  | .headers _ _ fs | .pushPromise _ _ fs => fs
  | _ => []

/-- RFC 9113 §4.3, §6.2, §6.6, §6.10: the frames of a field block: the first
fragment in HEADERS or PUSH_PROMISE, the rest in CONTINUATION frames,
END_HEADERS on the last, no padding and no priority fields. -/
def sectionFrames (t : Transmission) (block : Bytes) : List Frame :=
  match t with
  | .headers id last _ =>
    .headers id last (chunks (block.drop chunkSize)).isEmpty none none (block.take chunkSize) ::
      continuations id (chunks (block.drop chunkSize))
  | .pushPromise id p _ =>
    .pushPromise id (chunks (block.drop chunkSize)).isEmpty none p (block.take chunkSize) ::
      continuations id (chunks (block.drop chunkSize))
  | _ => []

/-- The octets written for a transmission in encoding context `enc`. -/
def octetsOf (enc : Ctx) (t : Transmission) : Bytes :=
  match t with
  | .frame f => Http2.encode f
  | .headers .. | .pushPromise .. =>
    (sectionFrames t (blockBytesOf enc (sectionFields t))).flatMap Http2.encode
  | .closeTransport => []

/-- The encoding context after writing a transmission. -/
def ctxAfter (enc : Ctx) (t : Transmission) : Ctx :=
  match t with
  | .headers .. | .pushPromise .. => blockCtxOf enc (sectionFields t)
  | _ => enc

theorem headers_octets (s : State) (enc : Ctx) (id : Nat) (last : Bool) (fs : List Field)
    (hs : id ≤ MaxWindow) (hm : Http2.minMaxFrameSize ≤ s.engine.peerSettings.maxFrameSize) :
    TransmissionOctets s enc (.headers id last fs) (octetsOf enc (.headers id last fs))
      (ctxAfter enc (.headers id last fs)) := by
  have hflat := chunks_flatten ((blockBytesOf enc fs).drop chunkSize)
  have hshort := chunks_short ((blockBytesOf enc fs).drop chunkSize)
  have hfirst : ((blockBytesOf enc fs).take chunkSize).length ≤ chunkSize := by simp
  refine ⟨inputsOf fs, blockBytesOf enc fs, sectionFrames (.headers id last fs) (blockBytesOf enc fs),
    ⟨by simp [inputsOf, Function.comp_def], blockReps_sender enc fs⟩, ?_, ?_, rfl⟩
  · refine ⟨_, _, none, none, ?_, rfl, by simp, chunks_nonempty _, rfl⟩
    rw [hflat, List.take_append_drop]
  · intro f hf
    simp only [sectionFrames, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact headers_valid id last _ _ hfirst hs _ hm
    · exact continuations_valid id _ hshort hs _ hm f hf

theorem push_octets (s : State) (enc : Ctx) (id p : Nat) (fs : List Field)
    (hs : id ≤ MaxWindow) (hm : Http2.minMaxFrameSize ≤ s.engine.peerSettings.maxFrameSize) :
    TransmissionOctets s enc (.pushPromise id p fs) (octetsOf enc (.pushPromise id p fs))
      (ctxAfter enc (.pushPromise id p fs)) := by
  have hflat := chunks_flatten ((blockBytesOf enc fs).drop chunkSize)
  have hshort := chunks_short ((blockBytesOf enc fs).drop chunkSize)
  have hfirst : ((blockBytesOf enc fs).take chunkSize).length ≤ chunkSize := by simp
  refine ⟨inputsOf fs, blockBytesOf enc fs, sectionFrames (.pushPromise id p fs) (blockBytesOf enc fs),
    ⟨by simp [inputsOf, Function.comp_def], blockReps_sender enc fs⟩, ?_, ?_, rfl⟩
  · refine ⟨_, _, none, ?_, rfl, chunks_nonempty _, rfl⟩
    rw [hflat, List.take_append_drop]
  · intro f hf
    simp only [sectionFrames, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact pushPromise_valid id p _ _ hfirst hs _ hm
    · exact continuations_valid id _ hshort hs _ hm f hf

/-! ## Decoding a field block -/

/-- RFC 7541 §5.1: an integer's continuation octets. -/
def readCont : Bytes → Option (Nat × Bytes)
  | [] => none
  | c :: cs =>
    if c.toNat < 128 then some (c.toNat, cs)
    else (readCont cs).map fun (x, r) => (c.toNat % 128 + 128 * x, r)

/-- RFC 7541 §5.1: an integer with an `n`-bit prefix. -/
def readInt (n : Nat) : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: rest =>
    if b.toNat % 2 ^ n < 2 ^ n - 1 then some (b.toNat % 2 ^ n, rest)
    else (readCont rest).map fun (x, r) => (2 ^ n - 1 + x, r)

/-- RFC 7541 §5.2: a raw string literal (H = 0); Huffman strings are left to
the general decoder. -/
def readStr : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest =>
    if 128 ≤ b.toNat then none
    else (readInt 7 (b :: rest)).bind fun (len, r) =>
      if len ≤ r.length then some (r.take len, r.drop len) else none

def readLit (k : LitKind) (bs : Bytes) : Option (Rep × Bytes) :=
  (readInt k.prefixBits bs).bind fun (i, r) =>
    if i = 0 then
      (readStr r).bind fun (nm, r₂) => (readStr r₂).map fun (v, r₃) => (.literal k (.literal nm) v, r₃)
    else (readStr r).map fun (v, r₂) => (.literal k (.index i) v, r₂)

/-- RFC 7541 §6: one representation, by its first octet. -/
def readRep : Bytes → Option (Rep × Bytes)
  | [] => none
  | b :: rest =>
    if 128 ≤ b.toNat then (readInt 7 (b :: rest)).map fun (i, r) => (.indexed i, r)
    else if 64 ≤ b.toNat then readLit .incremental (b :: rest)
    else if 32 ≤ b.toNat then (readInt 5 (b :: rest)).map fun (m, r) => (.sizeUpdate m, r)
    else if 16 ≤ b.toNat then readLit .neverIndexed (b :: rest)
    else readLit .withoutIndexing (b :: rest)

def readReps : Nat → Bytes → Option (List Rep)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: bs => (readRep (b :: bs)).bind fun (r, rest) => (readReps n rest).map (r :: ·)

/-- A candidate decoding from the short parser. It is only taken when it is a
strict decoding (`decodeBlock`), so the parser needs no proof. -/
def candidate (c : Ctx) (bs : Bytes) : Option (List Hpack.Decoded × Ctx) :=
  (readReps bs.length bs).bind fun rs => (Hpack.run c rs).map fun (hs, c₁) => (hs, c₁.endBlock)

/-- RFC 7541 §3.2, RFC 9113 §4.3: decode a complete block to a strict decoding
when one exists, else report the decoding error. -/
noncomputable def decodeBlock (L : Limits) (c : Ctx) (bs : Bytes) : Option (List Field) × Ctx := by
  classical
  exact if h : ∃ p : List Hpack.Decoded × Ctx, Hpack.Decodes L true c bs p.1 p.2 then
    let p := match candidate c bs with
      | some q => if Hpack.Decodes L true c bs q.1 q.2 then q else Classical.choose h
      | none => Classical.choose h
    (some (p.1.map (·.field)), p.2)
  else (none, c)

/-- RFC 9113 §4.3, §10.5.1: what the decoder reports for a received frame:
the decoded list for a frame that completes a block, nothing for any other,
and nothing once the connection is closed. -/
noncomputable def decodeResult (L : Limits) (c : Ctx) (s : State) (f : Frame) :
    Option (List Field) × Ctx :=
  if s.engine.failure.isSome || s.engine.transportClosed then (none, c)
  else if Layers.completesBlock f then decodeBlock L c (Layers.blockBytes s f)
  else (none, c)

theorem decodeBlock_reports (L : Limits) (c : Ctx) (bs : Bytes) :
    match decodeBlock L c bs with
    | (some fs, c') => ∃ hs, Hpack.Decodes L false c bs hs c' ∧ hs.map (·.field) = fs
    | (none, _) => Hpack.DecoderAllowed L c bs .decodingError := by
  classical
  unfold decodeBlock
  by_cases h : ∃ p : List Hpack.Decoded × Ctx, Hpack.Decodes L true c bs p.1 p.2
  · simp only [h, ↓reduceDIte]
    have strict : ∀ p : List Hpack.Decoded × Ctx, Hpack.Decodes L true c bs p.1 p.2 →
        Hpack.Decodes L false c bs p.1 p.2 := by
      rintro p ⟨rs, hw, hp, -, hr⟩
      exact ⟨rs, hw, hp, ⟨fun hf => (by cases hf), hr⟩⟩
    split
    · rename_i q _
      split
      · rename_i hq
        exact ⟨q.1, strict q hq, rfl⟩
      · exact ⟨_, strict _ (Classical.choose_spec h), rfl⟩
    · exact ⟨_, strict _ (Classical.choose_spec h), rfl⟩
  · simp only [h, ↓reduceDIte]
    intro ⟨hs, c', hd⟩
    exact h ⟨(hs, c'), hd⟩

theorem decodeResult_reports (L : Limits) (c : Ctx) (s : State) (f : Frame) :
    Layers.DecoderReports L c s f (decodeResult L c s f).1 (decodeResult L c s f).2 := by
  unfold Layers.DecoderReports decodeResult
  by_cases hc : (s.engine.failure.isSome || s.engine.transportClosed) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : Layers.completesBlock f = true
    · simp only [hb, ↓reduceIte]
      have := decodeBlock_reports L c (Layers.blockBytes s f)
      revert this
      rcases decodeBlock L c (Layers.blockBytes s f) with ⟨_ | fs, c'⟩ <;> exact id
    · simp [hb]

/-- A decoding attempt either retains its old context or reaches a context
    by processing the actual HPACK block. Invalid direct inputs cannot
    introduce unrelated table allocations. -/
theorem decodeBlock_context (L : Limits) (c : Ctx) (bs : Bytes) :
    (decodeBlock L c bs).2 = c ∨
      ∃ fields, Hpack.Decodes L false c bs fields (decodeBlock L c bs).2 := by
  classical
  unfold decodeBlock
  split
  · rename_i possible
    have weaker : ∀ p : List Hpack.Decoded × Ctx, Hpack.Decodes L true c bs p.1 p.2 →
        ∃ fields, Hpack.Decodes L false c bs fields p.2 := by
      rintro p ⟨reps, wire, pending, _, ran⟩
      exact ⟨p.1, reps, wire, pending, (by intro impossible; cases impossible), ran⟩
    right
    split
    · split
      · exact weaker _ ‹_›
      · exact weaker _ (Classical.choose_spec possible)
    · exact weaker _ (Classical.choose_spec possible)
  · exact Or.inl rfl

theorem decodeResult_context (L : Limits) (c : Ctx) (s : State) (f : Frame) :
    (decodeResult L c s f).2 = c ∨
      ∃ fields, Hpack.Decodes L false c (Layers.blockBytes s f) fields
        (decodeResult L c s f).2 := by
  unfold decodeResult
  split
  · exact Or.inl rfl
  · split
    · exact decodeBlock_context L c _
    · exact Or.inl rfl

/-! ## Reading a frame -/

/-- §4.2, §5.4: the violation reported for a frame that cannot be decoded: a
required connection error when there is one, so a stream error never narrows
the scope. -/
def pickViolation (vs : List Http2.Violation) : Http2.Violation :=
  match vs.find? (fun w => w.mandatory && w.scope == .connection) with
  | some w => w
  | none => vs.headD ⟨.exceedsMaxFrameSize, .connection, .frameSizeError, true⟩

/-- §4.2, §6: the frame's meaning, or the violation it is read as. -/
def decodeAt (m : Nat) (h : Http2.FrameHeader) (p : Bytes) : Except Http2.Violation Frame :=
  match Http2.decodeFrame h p with
  | some f => if h.length ≤ m then .ok f else .error (pickViolation (Http2.Interface.frameViolations m h p))
  | none => .error (pickViolation (Http2.Interface.frameViolations m h p))

/-! ## The model engine -/

structure Model where
  view : State
  dec : Ctx
  enc : Ctx
  limits : Limits
  encoderLimit : Nat := Http2.defaultHeaderTableSize

noncomputable def Model.receiveInput (mo : Model) (f : Frame) : Input :=
  let decoded := (decodeResult mo.limits mo.dec mo.view f).1
  if decoded.any (fun fs => mo.view.blockLimit < fieldBytes fs) then
    .decoderError .enhanceYourCalm
  else .receive f decoded

theorem Model.receiveInput_reports (mo : Model) (f : Frame) (h : Http2.FrameHeader) :
    FrameInput mo.limits mo.dec mo.view h (.ok f) (mo.receiveInput f)
      (match mo.receiveInput f with
       | .receive _ _ => (decodeResult mo.limits mo.dec mo.view f).2
       | _ => mo.dec) := by
  by_cases exceeded : ((decodeResult mo.limits mo.dec mo.view f).1.any
      (fun fs => mo.view.blockLimit < fieldBytes fs)) = true
  · simp only [Model.receiveInput, exceeded, ↓reduceIte]
    refine .inl ⟨?_, rfl, rfl⟩
    have reported := decodeResult_reports mo.limits mo.dec mo.view f
    by_cases live : mo.view.engine.failure = none
    · by_cases openTransport : mo.view.engine.transportClosed = false
      · by_cases complete : Layers.completesBlock f = true
        · rcases result : decodeResult mo.limits mo.dec mo.view f with ⟨fields, ctx⟩
          cases fields with
          | none => simp [result] at exceeded
          | some fields =>
            simp only [result, Option.any_some, decide_eq_true_eq] at exceeded
            simp only [Layers.DecoderReports, live, openTransport, complete, Option.isSome_none,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, result] at reported
            obtain ⟨out, decodes, rfl⟩ := reported
            exact ⟨live, openTransport, .inr ⟨complete, by
              by_contra fits
              have bound := decodes.tableSize_le fits
              exact (Nat.not_lt_of_ge bound) exceeded⟩⟩
        · simp [decodeResult, live, openTransport, complete] at exceeded
      · have closed : mo.view.engine.transportClosed = true := by simpa using openTransport
        simp [decodeResult, closed] at exceeded
    · have failed : mo.view.engine.failure.isSome = true := by
        cases hf : mo.view.engine.failure <;> simp_all
      simp [decodeResult, failed] at exceeded
  · simp only [Model.receiveInput, exceeded]
    refine .inr ⟨_, rfl, decodeResult_reports _ _ _ _, ?_⟩
    intro fields member
    rw [Option.mem_def] at member
    simpa [member, Nat.not_lt] using exceeded

noncomputable def Model.read (mo : Model) (bs : Bytes) : Option (Input × Nat) :=
  if MagicRejected mo.view bs then
    some (.decoderError .protocolError, min bs.length Http2.clientMagic.length)
  else match Http2.splitFrame (bs.drop (magicLength mo.view)) with
    | none => none
    | some (h, p, _) =>
      some ((match decodeAt (ReceiveLimits mo.view.engine).maxFrameSize h p with
        | .ok f => mo.receiveInput f
        | .error v => violationInput h v), magicLength mo.view + 9 + h.length)

def Model.poll (mo : Model) : Outgoing :=
  match mo.view.wire with
  | [] => .idle
  | .closeTransport :: _ => .close
  | t :: _ => .octets (opening mo.view ++ octetsOf mo.enc t)

def Model.drainCtx (mo : Model) : Ctx :=
  match mo.view.wire with
  | t :: _ => ctxAfter mo.enc t
  | [] => mo.enc

open Classical in
noncomputable def Model.step (mo : Model) (input : Input) : Bool × Model :=
  let after := advance {} mo.view input
  let notes := newNotices mo.view after input
  (admitted {} mo.view input,
   { view := after
     dec := match input with
       | .receive f _ => notes.foldl Layers.decoderAfter (decodeResult mo.limits mo.dec mo.view f).2
       | _ => notes.foldl Layers.decoderAfter mo.dec
     enc := if input = .drainWire then mo.drainCtx else notes.foldl (Layers.encoderAfter mo.encoderLimit) mo.enc
     limits := mo.limits
     encoderLimit := mo.encoderLimit })

noncomputable def model : Engine Model where
  start cfg := cfg.start.map fun s =>
    { view := s
      dec := Ctx.initial Http2.defaultHeaderTableSize
      enc := Layers.encoderInitial cfg.encoderLimit
      limits := cfg.hpack
      encoderLimit := cfg.encoderLimit }
  step := Model.step
  view := Model.view
  decoder := Model.dec
  encoder := Model.enc
  read := Model.read
  poll := Model.poll
  event mo := mo.view.events.head?
  fields mo := mo.view.processFields.head?
  timer mo := settingsTimer mo.view.engine


/-! ## The reader meets the frame codec rules -/

theorem parseHeader_rest (xs : Bytes) (h : Http2.FrameHeader) (rest : Bytes)
    (hp : Http2.parseHeader xs = some (h, rest)) : rest = xs.drop 9 := by
  unfold Http2.parseHeader at hp
  split at hp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    rfl
  · cases hp

theorem parseHeader_length (xs : Bytes) (h : Http2.FrameHeader) (rest : Bytes)
    (hp : Http2.parseHeader xs = some (h, rest)) : 9 ≤ xs.length := by
  unfold Http2.parseHeader at hp
  split at hp
  · simp
  · cases hp

theorem splitFrame_length (xs : Bytes) (h : Http2.FrameHeader) (p r : Bytes)
    (hs : Http2.splitFrame xs = some (h, p, r)) : 9 + h.length ≤ xs.length := by
  unfold Http2.splitFrame at hs
  split at hs
  · cases hs
  · rename_i h' rest hp
    have h9 := parseHeader_length xs _ rest hp
    have hr := parseHeader_rest xs _ rest hp
    split at hs
    · rename_i hl
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, -, -⟩ := hs
      rw [hr, List.length_drop] at hl
      omega
    · cases hs

theorem splitFrame_rest (xs : Bytes) (h : Http2.FrameHeader) (p r : Bytes)
    (hs : Http2.splitFrame xs = some (h, p, r)) : r = xs.drop (9 + h.length) := by
  unfold Http2.splitFrame at hs
  split at hs
  · cases hs
  · rename_i h' rest hp
    split at hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, -, rfl⟩ := hs
      rw [parseHeader_rest xs _ rest hp, List.drop_drop]
    · cases hs

theorem pickViolation_spec (vs : List Http2.Violation) (ne : vs ≠ []) :
    pickViolation vs ∈ vs ∧ ((pickViolation vs).scope ≠ .connection →
      ∀ w ∈ vs, w.mandatory = true → w.scope ≠ .connection) := by
  unfold pickViolation
  split
  · rename_i w hw
    have hpred := List.find?_some hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    exact ⟨List.mem_of_find?_eq_some hw, fun hs => absurd hpred.2 hs⟩
  · rename_i hn
    rw [List.find?_eq_none] at hn
    refine ⟨?_, fun _ w hw hm hs => ?_⟩
    · cases vs with
      | nil => exact absurd rfl ne
      | cons v rest => simp
    · have := hn w hw
      simp [hm, hs] at this

theorem frameViolations_ne (m : Nat) (h : Http2.FrameHeader) (p : Bytes)
    (bad : ¬ (h.length ≤ m ∧ (Http2.decodeFrame h p).isSome = true)) :
    Http2.Interface.frameViolations m h p ≠ [] := by
  unfold Http2.Interface.frameViolations
  by_cases hl : m < h.length
  · simp [hl]
  · have hd : (Http2.decodeFrame h p).isSome = false := by
      cases hd : (Http2.decodeFrame h p).isSome
      · rfl
      · exact absurd ⟨by omega, hd⟩ bad
    unfold Http2.decodeFrame at hd
    split at hd
    · cases hd
    · rename_i hv
      simp only [Http2.structurallyValid, List.all_eq_true, Bool.not_eq_true',
        not_forall] at hv
      obtain ⟨v, hv, -⟩ := hv
      intro hnil
      have : v ∈ (if m < h.length then
          [Http2.sizeViolation .exceedsMaxFrameSize (Http2.FrameType.ofNat h.type) h.streamId]
          else []) ++ Http2.structuralViolations h p := List.mem_append_right _ hv
      rw [hnil] at this
      cases this

theorem decodeAt_allowed (m : Nat) (h : Http2.FrameHeader) (p : Bytes) :
    Http2.Interface.DecodeAllowed m h p (decodeAt m h p) := by
  have err : ¬ (h.length ≤ m ∧ (Http2.decodeFrame h p).isSome = true) →
      Http2.Interface.DecodeAllowed m h p
        (.error (pickViolation (Http2.Interface.frameViolations m h p))) := fun bad =>
    pickViolation_spec _ (frameViolations_ne m h p bad)
  unfold decodeAt
  split
  · rename_i f hf
    split
    · exact ⟨by assumption, hf⟩
    · rename_i hl
      exact err (fun ⟨hl', _⟩ => hl hl')
  · rename_i hf
    exact err (fun ⟨_, hs⟩ => by simp [hf] at hs)

theorem violationInput_not_receive (h : Http2.FrameHeader) (v : Http2.Violation) :
    ∀ f d, violationInput h v ≠ .receive f d := by
  intro f d
  unfold violationInput
  split <;> simp

/-! ## Writable is an invariant of the spec's transition -/

theorem writable_start (cfg : Config) (s : State) (hs : cfg.start = some s) : Writable s := by
  unfold Config.start initial at hs
  split at hs
  · injection hs with hs
    subst hs
    refine ⟨Nat.le_refl _, ?_⟩
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    trivial
  · cases hs

/-! ## The obligations -/

theorem step_dec_other (mo : Model) (input : Input) (h : ∀ f d, input ≠ .receive f d) :
    (mo.step input).2.dec =
      (newNotices mo.view (mo.step input).2.view input).foldl Layers.decoderAfter mo.dec := by
  cases input <;> first | exact absurd rfl (h _ _) | rfl

theorem model_reachable (cfg : Config) (mo : Model) (h : model.Reachable cfg mo) :
    mo.limits = cfg.hpack ∧ mo.encoderLimit = cfg.encoderLimit ∧ Writable mo.view := by
  induction h with
  | start s hs =>
    simp only [model, Option.map_eq_some_iff] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    exact ⟨rfl, rfl, writable_start cfg v hv⟩
  | step s input _ ih =>
    exact ⟨ih.1, ih.2.1, writable_step s.view input ih.2.2⟩

theorem model_obligations : Obligations model where
  start cfg := by
    simp only [model, Option.map_map]
    cases cfg.start <;> rfl
  contexts cfg s hs := by
    simp only [model, Option.map_eq_some_iff] at hs
    obtain ⟨v, -, rfl⟩ := hs
    exact ⟨rfl, rfl⟩
  step _ s input _ := ⟨{}, rfl, rfl⟩
  magic _ s bs _ hm := by
    simp only [model] at hm ⊢
    simp only [Model.read, hm, ↓reduceIte]
  readMore _ s bs _ hn := by
    simp only [model, Model.read] at hn ⊢
    split at hn
    · cases hn
    · rename_i hm
      refine ⟨by simpa using hm, ?_⟩
      split at hn
      · assumption
      · cases hn
  read cfg s bs input n hr hm hread := by
    obtain ⟨hl, -⟩ := model_reachable cfg s hr
    simp only [model] at hm hread ⊢
    simp only [Model.read, hm, Bool.false_eq_true, ↓reduceIte] at hread ⊢
    split at hread
    · cases hread
    · rename_i h p rest hsplit
      simp only [Option.some.injEq, Prod.mk.injEq] at hread
      obtain ⟨hin, hn⟩ := hread
      have hrest := splitFrame_rest _ h p rest hsplit
      refine ⟨h, decodeAt (ReceiveLimits s.view.engine).maxFrameSize h p,
        match decodeAt (ReceiveLimits s.view.engine).maxFrameSize h p with
        | .ok f => match s.receiveInput f with
          | .receive _ _ => (decodeResult s.limits s.dec s.view f).2
          | _ => s.dec
        | .error _ => s.dec, ⟨?_, Or.inl ⟨p, hn.symm, ?_, decodeAt_allowed _ h p⟩⟩, ?_, ?_⟩
      · have := splitFrame_length _ h p rest hsplit
        rw [List.length_drop] at this
        omega
      · rw [hsplit, ← hn, hrest, List.drop_drop, Nat.add_assoc]
      · rw [← hl]
        revert hin
        cases decodeAt (ReceiveLimits s.view.engine).maxFrameSize h p with
        | ok f => intro hin; rw [← hin]; exact s.receiveInput_reports f h
        | error v => intro hin; exact ⟨hin.symm, rfl⟩
      · revert hin
        cases decodeAt (ReceiveLimits s.view.engine).maxFrameSize h p with
        | ok f =>
          intro hin
          subst hin
          by_cases exceeded : ((decodeResult s.limits s.dec s.view f).1.any
              (fun fs => s.view.blockLimit < fieldBytes fs)) = true <;>
            simp only [Model.receiveInput, exceeded, ↓reduceIte] <;> rfl
        | error v =>
          intro hin
          subst hin
          exact step_dec_other s _ (violationInput_not_receive h v)
  decoder _ s input _ hne := step_dec_other s input hne
  decoderReceive cfg s f decoded reachable := by
    have limits := (model_reachable cfg s reachable).1
    refine ⟨(decodeResult s.limits s.dec s.view f).2, ?_, rfl⟩
    rw [← limits]
    exact decodeResult_context s.limits s.dec s.view f
  poll cfg s hr := by
    obtain ⟨-, -, hm, hw⟩ := model_reachable cfg s hr
    simp only [model, Model.step, ↓reduceIte]
    unfold Model.poll Model.drainCtx Pending
    rcases hwire : s.view.wire with _ | ⟨t, rest⟩
    · exact ⟨rfl, rfl⟩
    · have ht : Sendable t := hw t (by simp [hwire])
      cases t with
      | closeTransport => exact ⟨rfl, rfl⟩
      | frame f => exact ⟨_, rfl, rfl, rfl⟩
      | headers id last fs => exact ⟨_, rfl, headers_octets _ _ id last fs ht hm⟩
      | pushPromise id p fs => exact ⟨_, rfl, push_octets _ _ id p fs ht hm⟩
  encoder cfg s input reachable hne := by
    have cap := (model_reachable cfg s reachable).2.1
    simp only [model, Model.step, hne, ↓reduceIte, cap]
  event _ _ _ := rfl
  fields _ _ _ := rfl
  timer _ _ _ := rfl


/-! ## The obligations are not vacuous: concrete runs

The model is not a machine that refuses everything: in these runs it starts,
writes its preface, reads frames, delivers notices and field blocks, answers a
request, keeps the SETTINGS timer and refuses a local call that does not fit
its output budget. -/

namespace Runs

/-- Decoder limits that admit every integer of the examples. -/
def limits : Limits := ⟨fun _ => 1 <<< 20, fun _ => 8⟩

def serverConfig : Config := { role := .server, ours := {}, hpack := limits }

noncomputable def server0 : Model :=
  { view := (serverConfig.start).get rfl
    dec := Ctx.initial Http2.defaultHeaderTableSize
    enc := Ctx.initial Http2.defaultHeaderTableSize
    limits := limits }

/-- The server starts. -/
theorem server_starts : model.start serverConfig = some server0 := rfl

/-- `poll`: the server's first octets are its SETTINGS frame (RFC 9113 §3.4). -/
theorem server_preface :
    model.poll server0 =
      .octets (Http2.encode (.settings false ((Entries .server {}).map protocolSetting))) := rfl

/-- The client's connection preface: the magic and an empty SETTINGS frame. -/
def clientPreface : Bytes := Http2.clientMagic ++ Http2.encode (.settings false [])

/-- `read`: the server reads the client magic and the SETTINGS frame after it
as one input, using 24 + 9 octets (RFC 9113 §3.4, §6.5). -/
theorem server_reads_preface :
    model.read server0 clientPreface = some (.receive (.settings false []) none, 33) := by
  decide +kernel

/-- `readMore`: ten octets of the client magic are not yet a frame, so `read`
waits (RFC 9113 §3.4, §4.1). -/
theorem server_waits_for_preface : model.read server0 (clientPreface.take 10) = none := by
  decide +kernel

/-- `magic`: an HTTP/1.1 request line is an invalid connection preface, read as a
connection PROTOCOL_ERROR that consumes the 16 octets supplied (RFC 9113 §3.4). -/
theorem server_rejects_http1 :
    model.read server0 (ascii "GET / HTTP/1.1\r\n") = some (.decoderError .protocolError, 16) := by
  decide +kernel


noncomputable def server1 : Model := (model.step server0 (.receive (.settings false []) none)).2

/-- `step` and `event`: the SETTINGS frame is accepted and the application is told
the settings in force (RFC 9113 §6.5.3). -/
theorem server_accepts_preface :
    (model.step server0 (.receive (.settings false []) none)).1 = true ∧
      model.event server1 = some ⟨.settings {} {}, none, []⟩ := by
  decide +kernel

/-- `poll`: the SETTINGS acknowledgment follows the server's own SETTINGS frame. -/
theorem server_acknowledges :
    model.poll server1 =
      .octets (Http2.encode (.settings false ((Entries .server {}).map protocolSetting))) ∧
    model.poll (model.step server1 .drainWire).2 = .octets (Http2.encode (.settings true [])) := by
  decide +kernel


theorem decodeBlock_of_candidate (L : Limits) (c : Ctx) (bs : Bytes) (q : List Hpack.Decoded × Ctx)
    (hc : candidate c bs = some q) (hq : Hpack.Decodes L true c bs q.1 q.2) :
    decodeBlock L c bs = (some (q.1.map (·.field)), q.2) := by
  have h : ∃ p : List Hpack.Decoded × Ctx, Hpack.Decodes L true c bs p.1 p.2 := ⟨q, hq⟩
  unfold decodeBlock
  simp only [h, ↓reduceDIte, hc, hq, ↓reduceIte]

theorem read_frame (mo : Model) (bs : Bytes) (h : Http2.FrameHeader) (p rest : Bytes) (f : Frame)
    (hm : MagicRejected mo.view bs = false)
    (hs : Http2.splitFrame (bs.drop (magicLength mo.view)) = some (h, p, rest))
    (hd : decodeAt (ReceiveLimits mo.view.engine).maxFrameSize h p = .ok f) :
    model.read mo bs = some (mo.receiveInput f,
      magicLength mo.view + 9 + h.length) := by
  simp only [model, Model.read, hm, Bool.false_eq_true, ↓reduceIte, hs, hd]

/-- A GET request for `https://example.com/`: three indexed fields and an
authority literal with an indexed name (RFC 9113 section 8.3.1; RFC 7541
sections 6.1 and 6.2.2, Appendix A entries 1, 2, 7 and 4). -/
def requestBlock : Bytes := [0x82, 0x87, 0x84, 0x01, 0x0b] ++ Hpack.ascii "example.com"
def requestFields : List Field :=
  [⟨Hpack.ascii ":method", Hpack.ascii "GET"⟩, ⟨Hpack.ascii ":scheme", Hpack.ascii "https"⟩,
   ⟨Hpack.ascii ":path", Hpack.ascii "/"⟩,
   ⟨Hpack.ascii ":authority", Hpack.ascii "example.com"⟩]
def requestFrame : Frame := .headers 1 true true none none requestBlock

theorem request_decodes :
    Hpack.Decodes limits true (Ctx.initial 4096) requestBlock
      (requestFields.map (fun f => ⟨f, false⟩)) (Ctx.initial 4096) := by
  have literal : Hpack.RepWire limits.policy
      (.literal .withoutIndexing (.index 1) (Hpack.ascii "example.com"))
      ([0x01, 0x0b] ++ Hpack.ascii "example.com") := by
    refine ⟨by decide, [0x01], [0x0b] ++ Hpack.ascii "example.com", rfl, ?_, ?_⟩
    · simp only [Hpack.IntIn, Hpack.Limits.policy, limits]
      decide +kernel
    · refine ⟨false, 11, [0x0b], Hpack.ascii "example.com", rfl, ?_, ?_, rfl⟩
      · simp only [Hpack.IntIn, Hpack.Limits.policy, limits]
        decide +kernel
      · decide +kernel
  refine ⟨[.indexed 2, .indexed 7, .indexed 4,
    .literal .withoutIndexing (.index 1) (Hpack.ascii "example.com")], ?_, trivial,
    fun _ => ⟨[], _, rfl, by simp, ?_⟩, _, rfl, rfl⟩
  · refine ⟨[0x82], _, rfl, ?_, [0x87], _, rfl, ?_, [0x84], _, rfl, ?_,
      [0x01, 0x0b] ++ Hpack.ascii "example.com", [], rfl, literal, rfl⟩ <;>
      (simp only [Hpack.RepWire, Hpack.IntIn, Hpack.Limits.policy, limits]; decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl

/-- `read` with the HPACK decoder: the server reads a HEADERS frame and decodes
its field block to the request (RFC 9113 §4.3, §8.3.1). -/
theorem server_reads_request :
    model.read server1 (Http2.encode requestFrame) =
      some (.receive requestFrame (some requestFields), 25) := by
  have hdec : server1.dec = Ctx.initial 4096 := by decide +kernel
  have hview : server1.view.engine.failure = none ∧ server1.view.engine.transportClosed = false := by
    decide +kernel
  rw [read_frame server1 _ ⟨16, 1, 5, false, 1⟩ requestBlock [] requestFrame (by decide +kernel)
    (by decide +kernel) (by decide +kernel)]
  have hres : decodeResult limits server1.dec server1.view requestFrame =
      (some requestFields, Ctx.initial 4096) := by
    unfold decodeResult
    simp only [hview.1, hview.2, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      hdec]
    have := decodeBlock_of_candidate limits (Ctx.initial 4096) requestBlock
      (requestFields.map (fun f => ⟨f, false⟩), Ctx.initial 4096)
      (by decide +kernel) request_decodes
    simpa [requestFrame, Layers.completesBlock, Layers.blockBytes, fragmentBytes,
      Function.comp_def] using this
  have hl : server1.limits = limits := rfl
  unfold Model.receiveInput
  rw [hl, hres]
  decide +kernel


noncomputable def server2 : Model :=
  (model.step server1 (.receive requestFrame (some requestFields))).2

noncomputable def drainEvent (mo : Model) : Model := (model.step mo .drainEvent).2
noncomputable def drainWire (mo : Model) : Model := (model.step mo .drainWire).2

/-- `step`, `fields` and `event`: the request is accepted, its completed field
block is reported as processed by HPACK with its payload octets, and after the
two SETTINGS notices the application receives the request with its fields
(RFC 9113 §4.3, §8.1). -/
theorem server_delivers_request :
    (model.step server1 (.receive requestFrame (some requestFields))).1 = true ∧
      model.fields server2 = some requestFrame.payload.length ∧
      model.event (drainEvent (drainEvent server2)) = some ⟨.request 1, some requestFields, []⟩ := by
  decide +kernel

/-- A 200 response with no content. -/
def responseFields : List Field := [⟨ascii ":status", ascii "200"⟩]

noncomputable def server3 : Model := (model.step server2 (.sendHeaders 1 true responseFields)).2

/-- `step` and `poll` with the HPACK writer: the response is accepted and, after
the SETTINGS frame and its acknowledgment are written, goes out as one HEADERS
frame with END_STREAM and END_HEADERS whose block is a literal without
indexing: `00 07 :status 03 200` (RFC 7541 §6.2.2, RFC 9113 §6.2). -/
theorem server_answers :
    (model.step server2 (.sendHeaders 1 true responseFields)).1 = true ∧
      model.poll (drainWire (drainWire server3)) =
        .octets (Http2.encode (.headers 1 true true none none
          ([0x00, 0x07] ++ ascii ":status" ++ [0x03] ++ ascii "200"))) := by
  decide +kernel


def clientConfig : Config := { role := .client, ours := {}, hpack := limits }

noncomputable def client0 : Model :=
  { view := (clientConfig.start).get rfl
    dec := Ctx.initial Http2.defaultHeaderTableSize
    enc := Ctx.initial Http2.defaultHeaderTableSize
    limits := limits }

/-- `poll` on a client: the client magic, then its SETTINGS frame (RFC 9113 §3.4). -/
theorem client_preface :
    model.start clientConfig = some client0 ∧
      model.poll client0 = .octets (Http2.clientMagic ++
        Http2.encode (.settings false ((Entries .client {}).map protocolSetting))) :=
  ⟨rfl, by decide +kernel⟩

/-- The client 7,000 ms later, its preface still unwritten. -/
noncomputable def clientLate : Model := (model.step client0 (.tick 7000)).2

/-- The client once the transport has taken its magic and SETTINGS. -/
noncomputable def clientWritten : Model := (model.step clientLate .drainWire).2

noncomputable def client1 : Model := (model.step clientWritten (.tick 5100)).2

/-- `timer`: no SETTINGS acknowledgment is due while the frame is unwritten,
however long that takes, and `settingsTimeout` changes nothing then. Once the
transport takes the frame, the acknowledgment is due 5,100 ms later (a 100 ms
round trip and 5,000 ms to process it); once that time has passed the timer
gives 0 and `settingsTimeout` fails the connection with SETTINGS_TIMEOUT
(RFC 9113 §6.5.3). -/
theorem client_settings_timer :
    model.timer client0 = none ∧ model.timer clientLate = none ∧
      (model.step clientLate .settingsTimeout).2.view.engine.failure = none ∧
      model.timer clientWritten = some 5100 ∧ model.timer client1 = some 0 ∧
      (model.step client1 .settingsTimeout).2.view.engine.failure = some .settingsTimeout := by
  decide +kernel

def tightConfig : Config := { role := .client, ours := {}, queuedOutputLimit := 1, hpack := limits }

noncomputable def tight0 : Model :=
  { view := (tightConfig.start).get rfl
    dec := Ctx.initial Http2.defaultHeaderTableSize
    enc := Ctx.initial Http2.defaultHeaderTableSize
    limits := limits }

/-- `step` busy: with one queued descriptor allowed and the SETTINGS frame still
queued, a PING is refused and the state is unchanged (RFC 9113 §10.5); once
the SETTINGS frame is written, the PING is accepted. -/
theorem client_busy_then_accepted :
    model.start tightConfig = some tight0 ∧
      (model.step tight0 (.ping [0, 0, 0, 0, 0, 0, 0, 1])).1 = false ∧
      (model.step tight0 (.ping [0, 0, 0, 0, 0, 0, 0, 1])).2.view = tight0.view ∧
      (model.step (drainWire tight0) (.ping [0, 0, 0, 0, 0, 0, 0, 1])).1 = true :=
  ⟨rfl, by decide +kernel, rfl, by decide +kernel⟩

/-- `encoder`: a peer SETTINGS_HEADER_TABLE_SIZE of 0 lowers the encoding
context's limit, and the next field block starts with a size update to 0
(`20`) before its fields (RFC 7541 §4.2, §6.3; RFC 9113 §4.3.1). -/
theorem encoder_follows_table_size :
    (model.step server0 (.receive (.settings false [⟨1, 0⟩]) none)).2.enc =
        (Ctx.initial 4096).setLimit 0 ∧
      blockBytesOf ((Ctx.initial 4096).setLimit 0) responseFields =
        [0x20, 0x00, 0x07] ++ ascii ":status" ++ [0x03] ++ ascii "200" := by
  decide +kernel

def smallTableConfig : Config :=
  { role := .server, ours := { headerTableSize := 0 }, hpack := limits }

noncomputable def small0 : Model :=
  { view := (smallTableConfig.start).get rfl
    dec := Ctx.initial Http2.defaultHeaderTableSize
    enc := Ctx.initial Http2.defaultHeaderTableSize
    limits := limits }

/-- `decoder`: once the client acknowledges the server's SETTINGS_HEADER_TABLE_SIZE
of 0, the decoding context's limit is 0 and a size update is required before
the next block (RFC 9113 §4.3.1, §6.5.3). -/
theorem decoder_follows_acknowledged_size :
    model.start smallTableConfig = some small0 ∧
      (model.step (model.step small0 (.receive (.settings false []) none)).2
        (.receive (.settings true []) none)).2.dec =
        { table := [], maxSize := 4096, limit := 0, pendingMin := some 0 } :=
  ⟨rfl, by decide +kernel⟩

end Runs


/-! ## The frame codec rules are met too

The reader above, as a frame codec (`Http2.Interface.Codec`), with the
encoding as its writer, meets the frame codec obligations of the protocol
spec. -/

def frameCodec : Http2.Interface.Codec where
  read m bs := match Http2.splitFrame bs with
    | none => .more
    | some (h, p, rest) => .frame h p (decodeAt m h p) rest
  write f := some (Http2.encode f)

theorem frameCodec_obligations : Http2.Interface.Obligations frameCodec where
  read m bs := by
    simp only [frameCodec]
    split
    · assumption
    · rename_i h p rest hs
      exact ⟨hs, decodeAt_allowed m h p⟩
  writeSound f bs h := by
    simp only [frameCodec, Option.some.injEq] at h
    exact h.symm
  writeComplete _ _ _ := rfl

#print axioms model_obligations
#print axioms frameCodec_obligations
#print axioms Runs.server_starts
#print axioms Runs.server_preface
#print axioms Runs.server_reads_preface
#print axioms Runs.server_waits_for_preface
#print axioms Runs.server_rejects_http1
#print axioms Runs.server_accepts_preface
#print axioms Runs.server_acknowledges
#print axioms Runs.request_decodes
#print axioms Runs.server_reads_request
#print axioms Runs.server_delivers_request
#print axioms Runs.server_answers
#print axioms Runs.client_preface
#print axioms Runs.client_settings_timer
#print axioms Runs.client_busy_then_accepted
#print axioms Runs.encoder_follows_table_size
#print axioms Runs.decoder_follows_acknowledged_size

end Http2Spec.Interface.Satisfiable

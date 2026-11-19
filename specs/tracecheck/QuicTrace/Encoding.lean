import QuicTrace.Decide

namespace QuicTrace
open QuicSpec

/-- A frame witness split at the varint boundaries. The capture converter
supplies the split and decoded meaning. Lean verifies both. -/
structure FrameView where
  frame : Frame
  kind : Nat
  kindBytes : Bytes
  fields : List Bytes
  tail : Bytes

def FrameView.body (f : FrameView) : Bytes := f.fields.flatten ++ f.tail
def FrameView.bytes (f : FrameView) : Bytes := f.kindBytes ++ f.body

def BodyOk (atEnd : Bool) (f : FrameView) : Prop :=
  let k := f.kind
  let enc := fun vs tail => varintsOk vs f.fields = true ∧ f.tail = tail
  match f.frame with
  | .padding => k = 0 ∧ enc [] []
  | .ping => k = 1 ∧ enc [] []
  | .ack n delay first ranges ecn => k = (if ecn.isSome then 3 else 2) ∧
    enc ([n, delay, ranges.length, first] ++ ranges.flatMap (fun r => [r.gap, r.len]) ++
      (match ecn with | some e => [e.ect0, e.ect1, e.ce] | none => [])) []
  | .resetStream s e size => k = 0x04 ∧ enc [s, e, size] []
  | .stopSending s e => k = 0x05 ∧ enc [s, e] []
  | .crypto off data => k = 6 ∧ enc [off, data.length] data
  | .newToken token => k = 0x07 ∧ enc [token.length] token
  | .stream id off data fin =>
    let offBit := k.testBit 2
    let lenBit := k.testBit 1
    k = 8 + 4 * offBit.toNat + 2 * lenBit.toNat + fin.toNat ∧
      (offBit = false → off = 0) ∧ (lenBit = false → atEnd = true) ∧
      enc ([id] ++ (if offBit then [off] else []) ++ (if lenBit then [data.length] else [])) data
  | .maxData n => k = 0x10 ∧ enc [n] []
  | .maxStreamData s n => k = 0x11 ∧ enc [s, n] []
  | .maxStreams d n => k = (if d = .bidi then 0x12 else 0x13) ∧ enc [n] []
  | .dataBlocked n => k = 0x14 ∧ enc [n] []
  | .streamDataBlocked s n => k = 0x15 ∧ enc [s, n] []
  | .streamsBlocked d n => k = (if d = .bidi then 0x16 else 0x17) ∧ enc [n] []
  | .newConnectionId seq ret cid token =>
    k = 0x18 ∧ 1 ≤ cid.length ∧ cid.length ≤ 20 ∧ token.length = 16 ∧
      enc [seq, ret] ([UInt8.ofNat cid.length] ++ cid ++ token)
  | .retireConnectionId seq => k = 0x19 ∧ enc [seq] []
  | .pathChallenge data => k = 0x1a ∧ data.length = 8 ∧ enc [] data
  | .pathResponse data => k = 0x1b ∧ data.length = 8 ∧ enc [] data
  | .connectionCloseQuic e ft reason => k = 0x1c ∧ enc [e, ft, reason.length] reason
  | .connectionCloseApp e reason => k = 0x1d ∧ enc [e, reason.length] reason
  | .handshakeDone => k = 0x1e ∧ enc [] []

instance (b : Bool) (f : FrameView) : Decidable (BodyOk b f) := by
  obtain ⟨frame, k, wireKind, fields, tail⟩ := f
  unfold BodyOk
  cases frame <;> infer_instance

private theorem varintsOk_empty {fields : List Bytes} (h : varintsOk [] fields = true) :
    fields = [] := by
  cases fields <;> simp_all [varintsOk]

private theorem fields_sound (last : Bool) (kind : Nat) (frame : Frame) (fields : List Bytes)
    (tail : Bytes) (h : BodyOk last ⟨frame, kind, [], fields, tail⟩) :
    BodyEnc (last = true) frame kind (fields.flatten ++ tail) := by
  cases frame <;> simp only [BodyOk, BodyEnc] at h ⊢
  case padding =>
    obtain ⟨hk, vs, rfl⟩ := h
    simp [hk, varintsOk_empty vs]
  case ping =>
    obtain ⟨hk, vs, rfl⟩ := h
    simp [hk, varintsOk_empty vs]
  case handshakeDone =>
    obtain ⟨hk, vs, rfl⟩ := h
    simp [hk, varintsOk_empty vs]
  case ack largest delay first ranges ecn =>
    obtain ⟨hk, vs, rfl⟩ := h
    cases ecn <;> exact ⟨hk, by simpa only [List.append_nil] using varintsOk_sound vs⟩
  case resetStream | stopSending | maxData | maxStreamData | maxStreams | dataBlocked
      | streamDataBlocked | streamsBlocked | retireConnectionId =>
    obtain ⟨hk, vs, rfl⟩ := h
    exact ⟨hk, by simpa using varintsOk_sound vs⟩
  case pathChallenge | pathResponse =>
    obtain ⟨hk, hl, vs, rfl⟩ := h
    exact ⟨hk, hl, by simp [varintsOk_empty vs]⟩
  case stream =>
    obtain ⟨hk, off, lastOk, vs, rfl⟩ := h
    exact ⟨kind.testBit 2, kind.testBit 1, hk, off, lastOk, fields.flatten, varintsOk_sound vs, rfl⟩
  case newConnectionId =>
    obtain ⟨hk, hc, hlen, htok, vs, rfl⟩ := h
    exact ⟨hk, hc, hlen, htok, fields.flatten, varintsOk_sound vs, by simp [List.append_assoc]⟩
  all_goals exact ⟨h.1, fields.flatten, varintsOk_sound h.2.1, by rw [h.2.2]⟩

def FrameOk (last : Bool) (f : FrameView) : Prop :=
  VarintMinEnc f.kind f.kindBytes ∧ BodyOk last f

instance (b : Bool) (f : FrameView) : Decidable (FrameOk b f) := by
  unfold FrameOk VarintMinEnc
  infer_instance

theorem FrameOk.sound {last : Bool} {f : FrameView} (h : FrameOk last f) :
    FrameEnc (last = true) f.frame f.bytes := by
  obtain ⟨frame, kind, encoded, fields, tail⟩ := f
  exact ⟨kind, encoded, fields.flatten ++ tail, rfl, h.1.1,
    by simpa using h.1.2, fields_sound last kind frame fields tail h.2⟩

def EncodingsOk : List FrameView → Prop
  | [] => True
  | f :: rest => FrameOk rest.isEmpty f ∧ EncodingsOk rest

def checkEncodings : List FrameView → Bool
  | [] => true
  | f :: rest => decide (FrameOk rest.isEmpty f) && checkEncodings rest

theorem checkEncodings_iff (fs : List FrameView) :
    checkEncodings fs = true ↔ EncodingsOk fs := by
  induction fs <;> simp_all [checkEncodings, EncodingsOk]

instance (fs : List FrameView) : Decidable (EncodingsOk fs) :=
  decidable_of_iff (checkEncodings fs = true) (checkEncodings_iff fs)

theorem EncodingsOk.sound {fs : List FrameView} (h : EncodingsOk fs) :
    FramesEnc (fs.map (·.frame)) (fs.flatMap (·.bytes)) := by
  induction fs with
  | nil => exact .nil
  | cons f rest ih =>
    have enc := h.1.sound
    have same : (rest.isEmpty = true) = (rest.map (·.frame) = []) := by simp
    rw [same] at enc
    exact .cons enc (ih h.2)

end QuicTrace

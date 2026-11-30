import Http3.Facts.Fields
import Http3.Spec.colState

section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# HTTP/3 wire format: encoding then decoding, acceptance, one meaning

Properties of the frame layout of RFC 9114 §7.1 and §7.2 and the stream
header of §6.2, as `Http3ProtoSpec` states them, from those definitions alone.

* `frame_iff`: the receiver's reading (`splitFrame`, then `checkPayload`)
  accepts exactly the encodings `EncodesFrame` gives, followed by any octets,
  and leaves those octets. Encoding then decoding gives back the frame
  (`frame_roundtrip`), and a sendable frame decodes with no error, required
  or permitted (`sendable_no_error`).
* `encodesFrame_unique`: an octet string encodes at most one frame.
* `uniHeader_type`: a unidirectional stream header reads back as its stream
  type (and push ID).
-/

namespace Http3Spec.Properties.Wire

open Http3Spec

/-! ## Varints -/

theorem decode_encoded {v : Nat} {bs : Bytes} (h : VarintEncoding v bs) (rest : Bytes) :
    decodeVarint (bs ++ rest) = some (v, rest) := Wire.Varint.encodes_decode h rest

theorem exactlyOneVarint_iff (p : Bytes) (v : Nat) : exactlyOneVarint p = some v ↔ VarintEncoding v p := by
  constructor
  · intro h
    unfold exactlyOneVarint at h
    split at h
    · rename_i v' hd
      cases h
      obtain ⟨consumed, he, enc⟩ := Wire.Varint.decode_encodes hd
      simp only [List.append_nil] at he
      rw [he]; exact enc
    · cases h
  · intro h
    have := decode_encoded h []
    simp only [List.append_nil] at this
    simp [exactlyOneVarint, this]

/-! ## SETTINGS payloads -/

theorem settingsParamsAux_succ (fuel : Nat) (p : Bytes) (ne : p ≠ []) :
    settingsParamsAux (fuel + 1) p =
      match decodeVarint p with
      | none => ([], false)
      | some (id, r) =>
        match decodeVarint r with
        | none => ([], false)
        | some (v, r') =>
          let (rest, ok) := settingsParamsAux fuel r'
          (⟨id, v⟩ :: rest, ok) := by
  cases p with
  | nil => exact absurd rfl ne
  | cons x xs => rfl

theorem varint_ne_nil {v : Nat} {bs : Bytes} (h : VarintEncoding v bs) : bs ≠ [] := by
  intro e
  subst e
  have := decode_encoded h []
  simp [decodeVarint, Wire.Varint.decode] at this

theorem settingsParamsAux_encoding {ps : List Setting} {p : Bytes} (h : SettingsEncoding ps p) :
    ∀ fuel, ps.length ≤ fuel → settingsParamsAux fuel p = (ps, true) := by
  induction h with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | @cons s ps a b rest ha hb _ ih =>
    intro fuel hf
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have ne : a ++ b ++ rest ≠ [] := by
        intro e; exact varint_ne_nil ha (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp e).1).1
      rw [settingsParamsAux_succ fuel _ ne, List.append_assoc, decode_encoded ha (b ++ rest)]
      simp only
      rw [decode_encoded hb rest]
      simp only
      rw [ih fuel (by simp at hf; omega)]

theorem settingsEncoding_length {ps : List Setting} {p : Bytes} (h : SettingsEncoding ps p) :
    ps.length ≤ p.length := by
  induction h with
  | nil => simp
  | @cons s ps a b rest ha hb _ ih =>
    have := varint_ne_nil ha
    have : 1 ≤ a.length := List.length_pos_iff.mpr this
    simp only [List.length_cons, List.length_append]
    omega

theorem settingsParams_encoding {ps : List Setting} {p : Bytes} (h : SettingsEncoding ps p) :
    settingsParams p = (ps, true) :=
  settingsParamsAux_encoding h _ (settingsEncoding_length h)

/-- The converse: what `settingsParamsAux` reads as a complete parameter list
is an encoding of it. -/
theorem settingsParamsAux_sound : ∀ (fuel : Nat) (p : Bytes) (ps : List Setting),
    settingsParamsAux fuel p = (ps, true) → SettingsEncoding ps p
  | 0, p, ps, h => by
    simp only [settingsParamsAux, Prod.mk.injEq] at h
    obtain ⟨rfl, e⟩ := h
    rw [List.isEmpty_iff.mp e]; exact .nil
  | fuel + 1, [], ps, h => by
    simp only [settingsParamsAux, Prod.mk.injEq] at h
    rw [← h.1]; exact .nil
  | fuel + 1, x :: xs, ps, h => by
    rw [settingsParamsAux_succ fuel _ (List.cons_ne_nil x xs)] at h
    split at h
    · cases h
    · rename_i id r h1
      split at h
      · cases h
      · rename_i v r' h2
        obtain ⟨a, ea, enca⟩ := Wire.Varint.decode_encodes h1
        obtain ⟨b, eb, encb⟩ := Wire.Varint.decode_encodes h2
        simp only at h
        rcases hr : settingsParamsAux fuel r' with ⟨rest, ok⟩
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := settingsParamsAux_sound fuel r' rest hr
        rw [ea, eb, ← List.append_assoc]
        exact .cons (s := ⟨id, v⟩) enca encb this

/-! ## Frames -/

theorem splitFrame_encodes {f : Frame} {bs : Bytes} (h : EncodesFrame f bs) (rest : Bytes) :
    ∃ p, splitFrame (bs ++ rest) = some (⟨f.type, p⟩, rest) ∧ PayloadEncoding f p := by
  obtain ⟨te, le, p, ht, hp, hl, rfl⟩ := h
  refine ⟨p, ?_, hp⟩
  unfold splitFrame
  rw [List.append_assoc, List.append_assoc, decode_encoded ht]
  simp only
  rw [decode_encoded hl]
  simp only
  rw [ite_eq_right (by simp)]
  simp

theorem not_defined {t : Nat} (h : isDefinedFrameType t = false) :
    t ≠ FrameType.data ∧ t ≠ FrameType.headers ∧ t ≠ FrameType.cancelPush ∧
      t ≠ FrameType.settings ∧ t ≠ FrameType.pushPromise ∧ t ≠ FrameType.goaway ∧
      t ≠ FrameType.maxPushId := by
  simp only [isDefinedFrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  omega

/-- Encoding then checking: the payload of an encoded frame decodes back to the
frame (§7.1, §7.2). -/
theorem checkPayload_encoding (f : Frame) (p : Bytes) (hp : PayloadEncoding f p) :
    (checkPayload ⟨f.type, p⟩).frame = some f := by
  cases f with
  | data d => simp only [PayloadEncoding] at hp; subst hp; rfl
  | headers d => simp only [PayloadEncoding] at hp; subst hp; rfl
  | cancelPush v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | goaway v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | maxPushId v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | settings ps =>
    have := settingsParams_encoding hp
    simp only [checkPayload, Frame.type, isReservedH2FrameType, this]
    simp [FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | pushPromise v fs =>
    obtain ⟨a, ha, rfl⟩ := hp
    have := decode_encoded ha fs
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | unknown t d =>
    obtain ⟨hdef, hres, rfl⟩ := hp
    obtain ⟨n0, n1, n3, n4, n5, n7, n13⟩ := not_defined hdef
    simp [checkPayload, Frame.type, hres, n0, n1, n3, n4, n5, n7, n13]

/-- Encoding then decoding a frame, followed by any octets (§7.1). -/
theorem frame_roundtrip {f : Frame} {bs : Bytes} (h : EncodesFrame f bs) (rest : Bytes) :
    ∃ raw, splitFrame (bs ++ rest) = some (raw, rest) ∧ (checkPayload raw).frame = some f := by
  obtain ⟨p, hs, hp⟩ := splitFrame_encodes h rest
  exact ⟨_, hs, checkPayload_encoding f p hp⟩

/-- A frame a sender may send (`SendableFrame`) is decoded with no error,
required or permitted. -/
theorem sendable_no_error {f : Frame} {p : Bytes} (hs : SendableFrame f) (hp : PayloadEncoding f p) :
    (checkPayload ⟨f.type, p⟩).must = [] ∧ (checkPayload ⟨f.type, p⟩).may = [] := by
  obtain ⟨-, rules⟩ := hs
  cases f with
  | data d => simp only [PayloadEncoding] at hp; subst hp; exact ⟨rfl, rfl⟩
  | headers d => simp only [PayloadEncoding] at hp; subst hp; exact ⟨rfl, rfl⟩
  | cancelPush v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | goaway v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | maxPushId v =>
    have := (exactlyOneVarint_iff p v).mpr hp
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | settings ps =>
    have := settingsParams_encoding hp
    obtain ⟨nodup, noreserved⟩ := rules
    have none : ps.any (fun s => isReservedH2Setting s.id) = false := by
      rw [List.any_eq_false]; intro s hs; simp [noreserved s hs]
    simp only [checkPayload, Frame.type, isReservedH2FrameType, this, none, nodup]
    simp [FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | pushPromise v fs =>
    obtain ⟨a, ha, rfl⟩ := hp
    have := decode_encoded ha fs
    simp [checkPayload, Frame.type, isReservedH2FrameType, this, FrameType.data, FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId]
  | unknown t d =>
    obtain ⟨hdef, hres, rfl⟩ := hp
    obtain ⟨n0, n1, n3, n4, n5, n7, n13⟩ := not_defined hdef
    simp [checkPayload, Frame.type, hres, n0, n1, n3, n4, n5, n7, n13]

/-- What `checkPayload` decodes is a payload encoding of that frame, of the
frame's own type. -/
theorem checkPayload_sound {t : Nat} {p : Bytes} {f : Frame}
    (h : (checkPayload ⟨t, p⟩).frame = some f) : f.type = t ∧ PayloadEncoding f p := by
  unfold checkPayload at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i e; simp only [Option.some.injEq] at h; subst h
    exact ⟨(beq_iff_eq.mp e).symm, rfl⟩
  split at h
  · rename_i e; simp only [Option.some.injEq] at h; subst h
    exact ⟨(beq_iff_eq.mp e).symm, rfl⟩
  split at h
  · rename_i e
    split at h
    · rename_i v hv; simp only [Option.some.injEq] at h; subst h
      exact ⟨(beq_iff_eq.mp e).symm, (exactlyOneVarint_iff p v).mp hv⟩
    · cases h
  split at h
  · rename_i e
    split at h
    · rename_i ok
      simp only [Option.some.injEq] at h; subst h
      refine ⟨(beq_iff_eq.mp e).symm, ?_⟩
      have e2 : settingsParams p = ((settingsParams p).1, true) := by
        rw [← ok]
      exact settingsParamsAux_sound p.length p (settingsParams p).1 e2
    · cases h
  split at h
  · rename_i e
    split at h
    · rename_i v fs hv
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨a, ea, enc⟩ := Wire.Varint.decode_encodes hv
      exact ⟨(beq_iff_eq.mp e).symm, a, enc, ea⟩
    · cases h
  split at h
  · rename_i e
    split at h
    · rename_i v hv; simp only [Option.some.injEq] at h; subst h
      exact ⟨(beq_iff_eq.mp e).symm, (exactlyOneVarint_iff p v).mp hv⟩
    · cases h
  split at h
  · rename_i e
    split at h
    · rename_i v hv; simp only [Option.some.injEq] at h; subst h
      exact ⟨(beq_iff_eq.mp e).symm, (exactlyOneVarint_iff p v).mp hv⟩
    · cases h
  · rename_i r0 r1 r2 r3 r4 r5 r6 r7
    simp only [Option.some.injEq] at h; subst h
    refine ⟨rfl, ?_, by simpa using r0, rfl⟩
    simp only [isDefinedFrameType, Bool.or_eq_false_iff]
    simp_all

/-- §7.1: what the receiver reads as a frame is an encoding of that frame,
followed by the octets it leaves. -/
theorem frame_sound {bs rest : Bytes} {raw : RawFrame} {f : Frame}
    (hs : splitFrame bs = some (raw, rest)) (hf : (checkPayload raw).frame = some f) :
    ∃ consumed, bs = consumed ++ rest ∧ EncodesFrame f consumed := by
  unfold splitFrame at hs
  split at hs
  · cases hs
  rename_i t r1 d1
  split at hs
  · cases hs
  rename_i len r2 d2
  split at hs
  · cases hs
  rename_i enough
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨te, e1, enc1⟩ := Wire.Varint.decode_encodes d1
  obtain ⟨le, e2, enc2⟩ := Wire.Varint.decode_encodes d2
  obtain ⟨ty, payload⟩ := checkPayload_sound hf
  have tl : (r2.take len).length = len := List.length_take_of_le (by omega)
  refine ⟨te ++ le ++ r2.take len, ?_, te, le, r2.take len, by rw [ty]; exact enc1, payload,
    by rw [tl]; exact enc2, rfl⟩
  rw [e1, e2, List.append_assoc, List.append_assoc, List.take_append_drop]

/-- §7.1: the receiver's reading accepts exactly the encodings of a frame. -/
theorem frame_iff (f : Frame) (bs rest : Bytes) :
    (∃ raw, splitFrame (bs ++ rest) = some (raw, rest) ∧ (checkPayload raw).frame = some f) ↔
      EncodesFrame f bs := by
  constructor
  · rintro ⟨raw, hs, hf⟩
    obtain ⟨consumed, e, enc⟩ := frame_sound hs hf
    rw [List.append_cancel_right e]
    exact enc
  · intro h
    exact frame_roundtrip h rest

/-- One meaning: an octet string encodes at most one frame. -/
theorem encodesFrame_unique {f g : Frame} {bs : Bytes} (hf : EncodesFrame f bs) (hg : EncodesFrame g bs) :
    f = g := by
  obtain ⟨r1, s1, c1⟩ := frame_roundtrip hf []
  obtain ⟨r2, s2, c2⟩ := frame_roundtrip hg []
  rw [s1] at s2
  simp only [Option.some.injEq, Prod.mk.injEq] at s2
  rw [s2.1] at c1
  rw [c1] at c2
  exact Option.some.inj c2

/-! ## Stream headers (§6.2) -/

/-- The stream type a unidirectional stream header carries. -/
def uniType : UniHeader → Nat
  | .control => StreamType.control
  | .push _ => StreamType.push
  | .qpack true => StreamType.qpackEncoder
  | .qpack false => StreamType.qpackDecoder
  | .reserved t => t
  | .unknown t => t

/-- A stream header reads back as its stream type, and a push stream's as its
push ID after it (§6.2, §6.2.2). -/
theorem uniHeader_type {h : UniHeader} {bs : Bytes} (enc : EncodesUniHeader h bs) (rest : Bytes) :
    ∃ r, decodeVarint (bs ++ rest) = some (uniType h, r) ∧
      (∀ v, h = .push v → decodeVarint r = some (v, rest)) ∧ ((∀ v, h ≠ .push v) → r = rest) := by
  cases h with
  | control => exact ⟨rest, decode_encoded enc rest, fun _ e => (by cases e), fun _ => rfl⟩
  | push v =>
    obtain ⟨a, b, ha, hb, rfl⟩ := enc
    refine ⟨b ++ rest, by rw [List.append_assoc]; exact decode_encoded ha _, ?_, fun h => absurd rfl (h v)⟩
    intro v' e; cases e; exact decode_encoded hb rest
  | qpack e =>
    cases e
    · exact ⟨rest, decode_encoded enc rest, fun _ e => (by cases e), fun _ => rfl⟩
    · exact ⟨rest, decode_encoded enc rest, fun _ e => (by cases e), fun _ => rfl⟩
  | reserved t => exact ⟨rest, decode_encoded enc.2 rest, fun _ e => (by cases e), fun _ => rfl⟩
  | unknown t => exact ⟨rest, decode_encoded enc.2.2.2.2 rest, fun _ e => (by cases e), fun _ => rfl⟩

end Http3Spec.Properties.Wire

end

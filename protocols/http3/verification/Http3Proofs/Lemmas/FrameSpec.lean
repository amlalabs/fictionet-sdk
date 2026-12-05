import Http3Proofs.Lemmas.FramePayload

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # What the spec reads from a frame's octets (RFC 9114 sections 7.1, 7.2)

`splitFrame` on the octets of a header and what follows it, and
`checkPayload` by type, stated for the proof of the frame reader:

* `Refused t P`: the spec reads a frame of type `t` with payload `P` with an
  error required or permitted, or the reader keeps no room for its payload
  (SETTINGS over 2048 octets or 128 parameters) or RFC 9220 refuses it
  (`SETTINGS_ENABLE_CONNECT_PROTOCOL` above 1). It claims nothing of RFC
  9218's `PRIORITY_UPDATE` (0xf0700, 0xf0701), whose refusals are RFC
  9218's.
* `Accepted input t P f`: the spec reads the frame with no error, and `f`
  is its meaning, its spans counting in `input`; for a type other than
  `PRIORITY_UPDATE`'s.
* `PriMeans input t P f`: for a `PRIORITY_UPDATE` type, `f` is the frame,
  of type `t` and payload `P`, which the spec reads as an `unknown` frame
  (`check_priority`), split at its element ID. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Spec

namespace Http3Rfc.Frame

/-- The octets of `input` at a span. -/
def seg (input : List U8) (sp : fictionet_codec.parse.Span) : Http3Spec.Bytes :=
  octs ((input.drop sp.start.val).take (sp.end.val - sp.start.val))

/-- `f` is the meaning `F` of a frame whose payload is `P`, its spans
counting in `input`. -/
def Means (input : List U8) (f : http3.Frame) (F : Http3Spec.Frame) (P : Http3Spec.Bytes) : Prop :=
  match f.payload, F with
  | .Data sp, .data d => d = seg input sp
  | .Headers sp, .headers d => d = seg input sp
  | .CancelPush v, .cancelPush n => n = v.value.val
  | .Settings st, .settings ps => seg input st.entries.span = P ∧ ps.length = st.entries.count.val
  | .PushPromise pp, .pushPromise n d => n = pp.push_id.value.val ∧ d = seg input pp.field_section
  | .Goaway v, .goaway n => n = v.value.val
  | .MaxPushId v, .maxPushId n => n = v.value.val
  | .Unknown sp, .unknown _ d => d = seg input sp
  | _, _ => False

/-- The spec reads a frame of type `t` and payload `P` with an error required
or permitted, or the reader keeps no room for it, or RFC 9220 refuses it. -/
def Refused (t : Nat) (P : Http3Spec.Bytes) : Prop :=
  t ≠ 984832 → t ≠ 984833 →
    (checkPayload ⟨t, P⟩).must ≠ [] ∨ (checkPayload ⟨t, P⟩).may ≠ [] ∨
    (t = FrameType.settings ∧ (2048 < P.length ∨ 128 < (settingsParams P).1.length ∨
      ∃ st ∈ (settingsParams P).1, st.id = 8 ∧ 1 < st.value))

/-- The spec reads the frame with no error, and `f` is its meaning. -/
def Accepted (input : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame) : Prop :=
  t ≠ 984832 → t ≠ 984833 →
    (checkPayload ⟨t, P⟩).must = [] ∧ (checkPayload ⟨t, P⟩).may = [] ∧
    f.header.kind.value.val = t ∧ f.header.length.value.val = P.length ∧
    ∃ F, (checkPayload ⟨t, P⟩).frame = some F ∧ Means input f F P

theorem seg_append (input more : List U8) (sp : fictionet_codec.parse.Span)
    (h : sp.end.val ≤ input.length) : seg (input ++ more) sp = seg input sp := by
  unfold seg
  congr 1
  by_cases hs : sp.start.val ≤ input.length
  · rw [List.drop_append_of_le_length hs]
    rw [List.take_append_of_le_length (by simp; omega)]
  · have h0 : sp.end.val - sp.start.val = 0 := by omega
    rw [h0]; simp

/-- Every span of `f` ends within the first `n` octets. -/
def SpansWithin (f : http3.Frame) (n : Nat) : Prop :=
  match f.payload with
  | .Data sp | .Headers sp | .Unknown sp => sp.end.val ≤ n
  | .Settings st => st.entries.span.end.val ≤ n
  | .PushPromise pp => pp.field_section.end.val ≤ n
  | _ => True

theorem means_append (input more : List U8) (f : http3.Frame) (F : Http3Spec.Frame)
    (P : Http3Spec.Bytes) (hend : SpansWithin f input.length) (h : Means input f F P) :
    Means (input ++ more) f F P := by
  unfold Means at h ⊢
  unfold SpansWithin at hend
  rcases f with ⟨hd, pl⟩
  cases pl <;> cases F <;> simp only at h hend ⊢ <;>
    first
      | exact h
      | (rw [seg_append _ _ _ hend]; exact h)

/-- A `PRIORITY_UPDATE` frame `f` (RFC 9218) of type `t` and payload `P`, as
RFC 9114 reads it: a frame whose payload is its octets `P`. `f` holds the
frame's header and splits `P` into the element ID's integer and the octets
after it, its span counting in `input`. -/
def PriMeans (input : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame) : Prop :=
  f.header.kind.value.val = t ∧ f.header.length.value.val = P.length ∧
  ∃ p : http3.PriorityUpdate,
    (f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p) ∧
    p.value.end.val ≤ input.length ∧
    decodeVarint P = some (p.element.value.val, seg input p.value)

/-- For a `PRIORITY_UPDATE` type, the frame is read as `PriMeans` states. -/
def PriOk (input : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame) : Prop :=
  t = 984832 ∨ t = 984833 → PriMeans input t P f

theorem priOk_of_ne (input : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame)
    (h1 : t ≠ 984832) (h2 : t ≠ 984833) : PriOk input t P f := by
  intro h; rcases h with h | h <;> contradiction

theorem priMeans_append (input more : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame)
    (h : PriMeans input t P f) : PriMeans (input ++ more) t P f := by
  obtain ⟨hk, hl, p, hp, hend, hd⟩ := h
  refine ⟨hk, hl, p, hp, by simp; omega, ?_⟩
  rw [seg_append _ _ _ hend]
  exact hd

/-- RFC 9114 reads a frame of a `PRIORITY_UPDATE` type as an extension
frame: no error, an `unknown` frame of its octets (sections 7.2.8, 9). -/
theorem check_priority (t : Nat) (P : Http3Spec.Bytes) (h : t = 984832 ∨ t = 984833) :
    checkPayload ⟨t, P⟩ = { frame := some (.unknown t P) } := by
  have hr : isReservedH2FrameType t = false := by
    simp [isReservedH2FrameType]; omega
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  have h5 : t ≠ 5 := by omega
  have h7 : t ≠ 7 := by omega
  have h13 : t ≠ 13 := by omega
  simp [checkPayload, hr, FrameType.data, FrameType.headers, FrameType.cancelPush,
    FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId,
    h0, h1, h3, h4, h5, h7, h13]

/-- A frame header, then octets. -/
theorem split_header (a b x : List U8) (t len : Nat)
    (ha : Wire.Varint.decode (octs a) = some (t, [])) (hb : Wire.Varint.decode (octs b) = some (len, [])) :
    splitFrame (octs (a ++ b ++ x)) =
      if x.length < len then none else some (⟨t, octs (x.take len)⟩, octs (x.drop len)) := by
  have h1 := Wire.Varint.decode_append ha (octs b ++ octs x)
  have h2 := Wire.Varint.decode_append hb (octs x)
  simp only [List.nil_append] at h1 h2
  unfold splitFrame
  simp only [octs_append, List.append_assoc, decodeVarint, h1, h2, List.length_map]
  split <;> simp [List.map_take, List.map_drop]

/-- Octets that end inside the frame type. -/
theorem split_cut_type (p : List U8) (h : Wire.Varint.decode (octs p) = none) :
    splitFrame (octs p) = none := by
  unfold splitFrame; simp only [decodeVarint, h]

/-- Octets that end inside the length. -/
theorem split_cut_length (a q : List U8) (t : Nat) (ha : Wire.Varint.decode (octs a) = some (t, []))
    (hq : Wire.Varint.decode (octs q) = none) : splitFrame (octs (a ++ q)) = none := by
  have h1 := Wire.Varint.decode_append ha (octs q)
  simp only [List.nil_append] at h1
  unfold splitFrame
  simp only [octs_append, decodeVarint, h1, hq]

/-! ## `checkPayload` by type -/

theorem check_reserved (t : Nat) (P : Http3Spec.Bytes) (h : isReservedH2FrameType t = true) :
    (checkPayload ⟨t, P⟩).must ≠ [] := by
  simp [checkPayload, h]

theorem refused_reserved (t : Nat) (P : Http3Spec.Bytes) (h : isReservedH2FrameType t = true) :
    Refused t P := fun _ _ => Or.inl (check_reserved t P h)

theorem oneInt_ne (t : Nat) (h : Frame.OneInt t) :
    isReservedH2FrameType t = false ∧ t ≠ FrameType.data ∧ t ≠ FrameType.headers ∧
      t ≠ FrameType.settings ∧ t ≠ FrameType.pushPromise := by
  rcases h with h | h | h <;> subst h <;> decide

/-- A payload of one integer that is not exactly one integer. -/
theorem refused_one (t : Nat) (P : Http3Spec.Bytes) (ht : Frame.OneInt t) (h : exactlyOneVarint P = none) :
    Refused t P := by
  intro _ _
  left
  rcases ht with rfl | rfl | rfl <;> simp [checkPayload, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise,
    FrameType.goaway, FrameType.maxPushId, h]

/-- A `PUSH_PROMISE` payload that ends inside the push ID. -/
theorem refused_push (P : Http3Spec.Bytes) (h : decodeVarint P = none) : Refused 5 P := by
  intro _ _
  left
  simp [checkPayload, isReservedH2FrameType, FrameType.data, FrameType.headers,
    FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, h]

theorem exactly_none_of_more (a more : List U8) (v : Nat)
    (ha : Wire.Varint.decode (octs a) = some (v, [])) (hm : more ≠ []) :
    exactlyOneVarint (octs (a ++ more)) = none := by
  have h1 := Wire.Varint.decode_append ha (octs more)
  simp only [List.nil_append] at h1
  unfold exactlyOneVarint
  rw [octs_append]
  simp only [decodeVarint, h1]
  split
  · rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    exact absurd (List.map_eq_nil_iff.mp heq.2) hm
  · rfl

theorem exactly_none_of_short (P : List U8) (h : Wire.Varint.decode (octs P) = none) :
    exactlyOneVarint (octs P) = none := by
  unfold exactlyOneVarint; simp only [decodeVarint, h]

theorem exactly_none_of_length (P : List U8) (h : P.length = 0 ∨ 8 < P.length) :
    exactlyOneVarint (octs P) = none := by
  unfold exactlyOneVarint
  split
  · rename_i v heq
    obtain ⟨b, t, rest, hl, hw, -, hr⟩ := decode_cases P v [] heq
    have := widthOf_le b
    cases rest with
    | nil => rw [hl] at h; simp at h; omega
    | cons _ _ => simp at hr
  · rfl

/-- What the settings reader refuses, the spec refuses (or this reader or
RFC 9220 does). -/
theorem refused_settings (P : Http3Spec.Bytes) (h : SettingsSpec.Bad P) : Refused 4 P := by
  intro _ _
  unfold SettingsSpec.Bad at h
  have hc : checkPayload ⟨4, P⟩ =
      (let (ps, ok) := settingsParams P
       let reservedErr : List Err :=
         if ps.any (fun s => isReservedH2Setting s.id) then [.conn .settingsError] else []
       let mayErr : List Err :=
         (if hasDup (ps.map (·.id)) then [.conn .settingsError] else [])
       if ok then { frame := some (.settings ps), must := reservedErr, may := mayErr }
       else { frame := none, must := .conn .frameError :: reservedErr, may := mayErr }) := by
    simp [checkPayload, isReservedH2FrameType, FrameType.data, FrameType.headers,
      FrameType.cancelPush, FrameType.settings]
  rcases hsp : settingsParams P with ⟨ps, okb⟩
  rw [hc, hsp]
  rw [hsp] at h
  simp only at h ⊢
  rcases h with h | h | h | h | h
  · subst h; left; simp
  · left; cases okb <;> simp [h]
  · right; left; cases okb <;> simp [h]
  · right; right; exact ⟨rfl, Or.inr (Or.inl h)⟩
  · right; right; exact ⟨rfl, Or.inr (Or.inr h)⟩

/-- A SETTINGS payload over the 2048 octets the reader keeps. -/
theorem refused_settings_long (P : Http3Spec.Bytes) (h : 2048 < P.length) : Refused 4 P :=
  fun _ _ => Or.inr (Or.inr ⟨rfl, Or.inl h⟩)

end Http3Rfc.Frame

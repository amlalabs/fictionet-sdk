import Http3EngineRefines.FrameFits

/-! # Every decoded frame without content or a field section is a Rust frame

What the frame reader of RFC 9114 section 7.1 (`checkPayload`,
`decodePeerFrame`) gives for a raw frame whose type and length are
variable-length integers: GOAWAY, MAX_PUSH_ID and CANCEL_PUSH carry one
variable-length integer, SETTINGS entries come from a payload that parses
completely, and an unknown frame keeps the raw type and payload, of a type
HTTP/2 reserved or with no defined payload (sections 7.2.8 and 9). So each
such frame is `FrameRel` of a Rust `PeerFrame` (`frame_named`), which
`step_representable` uses for its `frame` case. -/

open Aeneas Aeneas.Std Result

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

theorem varint_of_lt {n : Nat} (h : n < 2 ^ 62) : Http3Engine.VarInt n := by
  unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega

theorem varint_u64_lt {n : Nat} (h : Http3Engine.VarInt n) : n < 2 ^ 64 := by
  unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max at h; omega

/-- A variable-length integer as a Rust `u64`. -/
def u64Var (n : Nat) (h : Http3Engine.VarInt n) : U64 := UScalar.ofNatCore n (varint_u64_lt h)

theorem u64Var_val (n : Nat) (h : Http3Engine.VarInt n) : (u64Var n h).val = n := by
  simp [u64Var, UScalar.ofNatCore_val_eq]

theorem one_varint_bound {p : Http3Engine.Bytes} {n : Nat} (h : Http3Spec.exactlyOneVarint p = some n) :
    Http3Engine.VarInt n := by
  unfold Http3Spec.exactlyOneVarint at h
  split at h
  · rename_i v hv
    cases h
    exact varint_of_lt (Wire.Varint.decode_bound hv)
  · cases h

/-- Every parsed SETTINGS entry is two variable-length integers. -/
theorem params_varint (fuel : Nat) (p : Http3Engine.Bytes) :
    ∀ x ∈ (Http3Spec.settingsParamsAux fuel p).1, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value := by
  induction fuel generalizing p with
  | zero => simp [Http3Spec.settingsParamsAux]
  | succ f ih =>
    cases p with
    | nil => simp [Http3Spec.settingsParamsAux]
    | cons b bs =>
      simp only [Http3Spec.settingsParamsAux]
      cases h1 : Http3Spec.decodeVarint (b :: bs) with
      | none => simp [h1]
      | some r1 =>
        obtain ⟨id, r⟩ := r1
        cases h2 : Http3Spec.decodeVarint r with
        | none => simp [h2]
        | some r2 =>
          obtain ⟨v, r'⟩ := r2
          simp only [h2]
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨varint_of_lt (Wire.Varint.decode_bound h1), varint_of_lt (Wire.Varint.decode_bound h2)⟩
          · exact ih r' x hx

/-- The kept values of entries that are variable-length integers are
variable-length integers. -/
theorem settingsValues_varint {ss : List Http3Spec.Setting}
    (hv : ∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value) :
    (∀ n, (Http3Engine.settingsValues ss).fields = some n → Http3Engine.VarInt n) ∧
      Http3Engine.VarInt (Http3Engine.settingsValues ss).table ∧
      Http3Engine.VarInt (Http3Engine.settingsValues ss).blocked := by
  have v0 : Http3Engine.VarInt 0 := varint_of_lt (by omega)
  have found : ∀ k, ∀ x, ss.find? (fun s => s.id == k) = some x → Http3Engine.VarInt x.value :=
    fun k x hx => (hv x (List.mem_of_find?_eq_some hx)).2
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · simp only [Http3Engine.settingsValues] at hn
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact found _ x hx
  · simp only [Http3Engine.settingsValues]
    cases hx : ss.find? (fun s => s.id == 1) with
    | none => exact v0
    | some x => exact found _ x hx
  · simp only [Http3Engine.settingsValues]
    cases hx : ss.find? (fun s => s.id == 7) with
    | none => exact v0
    | some x => exact found _ x hx

/-- Spec settings of variable-length integers, as the Rust keeps them. -/
def peerOf (st : Http3Engine.Settings) (hf : ∀ n, st.fields = some n → Http3Engine.VarInt n)
    (ht : Http3Engine.VarInt st.table) (hb : Http3Engine.VarInt st.blocked) :
    fictionet_engine_http3.PeerSettings :=
  ⟨match h : st.fields with
    | none => none
    | some n => some (u64Var n (hf n h)), u64Var _ ht, u64Var _ hb⟩

theorem peerOf_settings (st : Http3Engine.Settings) (hf : ∀ n, st.fields = some n → Http3Engine.VarInt n)
    (ht : Http3Engine.VarInt st.table) (hb : Http3Engine.VarInt st.blocked) :
    settings (peerOf st hf ht hb) = st := by
  obtain ⟨fields, table, blocked⟩ := st
  cases fields <;> simp [settings, peerOf, u64Var_val]

/-- What the payload check gives, on a type HTTP/2 did not reserve. -/
def PayloadFacts (raw : Http3Spec.RawFrame) : Http3Spec.Frame → Prop
  | .cancelPush n => Http3Spec.exactlyOneVarint raw.payload = some n
  | .settings ps => Http3Spec.settingsParams raw.payload = (ps, true)
  | .goaway n => Http3Spec.exactlyOneVarint raw.payload = some n
  | .maxPushId n => Http3Spec.exactlyOneVarint raw.payload = some n
  | .unknown k b => k = raw.type ∧ b = raw.payload ∧ Http3Spec.isDefinedFrameType raw.type = false
  | _ => True

theorem payload_facts {raw : Http3Spec.RawFrame} {pf : Http3Spec.Frame}
    (hr : Http3Spec.isReservedH2FrameType raw.type = false) (h : (Http3Spec.checkPayload raw).frame = some pf) :
    PayloadFacts raw pf := by
  obtain ⟨t, p⟩ := raw
  simp only at hr
  unfold Http3Spec.checkPayload at h
  simp only [hr, Bool.false_eq_true, ↓reduceIte, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise,
    Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId] at h
  by_cases h0 : t = 0
  · subst h0; simp at h; subst h; trivial
  by_cases h1 : t = 1
  · subst h1; simp at h; subst h; trivial
  by_cases h3 : t = 3
  · subst h3
    cases hx : Http3Spec.exactlyOneVarint p with
    | none => simp [hx] at h
    | some n => simp [hx] at h; subst h; exact hx
  by_cases h4 : t = 4
  · subst h4
    cases hq : Http3Spec.settingsParams p with
    | mk ps ok =>
      cases ok
      · simp [hq] at h
      · simp [hq] at h; subst h; exact hq
  by_cases h5 : t = 5
  · subst h5
    cases hx : Http3Spec.decodeVarint p with
    | none => simp [hx] at h
    | some n => obtain ⟨v, fs⟩ := n; simp [hx] at h; subst h; trivial
  by_cases h7 : t = 7
  · subst h7
    cases hx : Http3Spec.exactlyOneVarint p with
    | none => simp [hx] at h
    | some n => simp [hx] at h; subst h; exact hx
  by_cases h13 : t = 13
  · subst h13
    cases hx : Http3Spec.exactlyOneVarint p with
    | none => simp [hx] at h
    | some n => simp [hx] at h; subst h; exact hx
  simp [h0, h1, h3, h4, h5, h7, h13] at h
  subst h
  refine ⟨rfl, rfl, ?_⟩
  simp [Http3Spec.isDefinedFrameType, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise,
    Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId, h0, h1, h3, h4, h5, h7, h13]

/-- Decoding a field section gives a fault, the frame with a section, or the
frame unchanged. -/
theorem fields_cases (limits : Qpack.Limits) (c : Http3Engine.Config) (a : Http3Engine.Connection)
    (r : Http3Engine.Stream) (f : Http3Engine.Frame) (bytes : Http3Engine.Bytes) :
    (∃ e, Http3Engine.decodePeerFields limits c a r f bytes = .error e) ∨
    (∃ sec, Http3Engine.decodePeerFields limits c a r f bytes = .ok (f.withSection sec)) ∨
    Http3Engine.decodePeerFields limits c a r f bytes = .ok f := by
  unfold Http3Engine.decodePeerFields
  split_ifs
  · cases hq : Qpack.Interface.readSection limits bytes with
    | error e => exact Or.inl ⟨_, rfl⟩
    | ok pl =>
      obtain ⟨pfx, lines⟩ := pl
      exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr rfl)

/-- A HEADERS or PUSH_PROMISE frame the reader decodes carries a field
section. -/
theorem fields_sec {limits : Qpack.Limits} {c : Http3Engine.Config} {a : Http3Engine.Connection}
    {r : Http3Engine.Stream} {f v : Http3Engine.Frame} {bytes : Http3Engine.Bytes}
    (hf : f.sec ≠ none) (hs : ∀ sec, (f.withSection sec).sec ≠ none)
    (h : Http3Engine.decodePeerFields limits c a r f bytes = .ok v) : v.sec ≠ none := by
  rcases fields_cases limits c a r f bytes with ⟨e, he⟩ | ⟨sec, he⟩ | he
  · rw [he] at h; cases h
  · rw [he] at h; cases h; exact hs sec
  · rw [he] at h; cases h; exact hf

/-- Every frame the spec's reader decodes from an admitted raw frame, other
than DATA and the frames that carry a field section, is a Rust frame. -/
theorem frame_named {limits : Qpack.Limits} {c : Http3Engine.Config} {a : Http3Engine.Connection}
    {r : Http3Engine.Stream} {raw : Http3Spec.RawFrame}
    (tb : Http3Engine.VarInt raw.type) (lb : Http3Engine.VarInt raw.payload.length)
    (dec : (Http3Engine.decodePeerFrame limits c a r raw).toOption.isSome = true)
    (hsec : (Http3Engine.decodedPeerFrame limits c a r raw).sec = none)
    (hdata : ∀ b, Http3Engine.decodedPeerFrame limits c a r raw ≠ .data b) :
    ∃ f, FrameRel f (Http3Engine.decodedPeerFrame limits c a r raw) := by
  obtain ⟨v, hv⟩ : ∃ v, Http3Engine.decodePeerFrame limits c a r raw = .ok v := by
    cases e : Http3Engine.decodePeerFrame limits c a r raw with
    | error _ => rw [e] at dec; cases dec
    | ok v => exact ⟨v, rfl⟩
  have hd : Http3Engine.decodedPeerFrame limits c a r raw = v := by
    unfold Http3Engine.decodedPeerFrame; rw [hv]; rfl
  rw [hd] at hsec hdata ⊢
  unfold Http3Engine.decodePeerFrame at hv
  by_cases hr : Http3Spec.isReservedH2FrameType raw.type = true
  · simp only [hr, ↓reduceIte] at hv
    cases hv
    exact ⟨.Unknown (u64Var _ tb) (u64Var _ lb), raw.payload, by simp [u64Var_val], by simp [u64Var_val],
      by simpa [u64Var_val] using tb, by simpa [u64Var_val] using lb, Or.inl (by simpa [u64Var_val] using hr)⟩
  have hr' : Http3Spec.isReservedH2FrameType raw.type = false := by simpa using hr
  simp only [hr', Bool.false_eq_true, ↓reduceIte] at hv
  cases hc : (Http3Spec.checkPayload raw).frame with
  | none => rw [hc] at hv; cases hv
  | some pf =>
    have facts := payload_facts hr' hc
    rw [hc] at hv
    cases pf with
    | data bytes => cases hv; exact absurd rfl (hdata bytes)
    | headers bytes =>
      exact absurd hsec (fields_sec (by simp [Http3Engine.Frame.sec])
        (fun _ => by simp [Http3Engine.Frame.withSection, Http3Engine.Frame.sec]) hv)
    | pushPromise push bytes =>
      exact absurd hsec (fields_sec (by simp [Http3Engine.Frame.sec])
        (fun _ => by simp [Http3Engine.Frame.withSection, Http3Engine.Frame.sec]) hv)
    | cancelPush n =>
      cases hv
      have hn := one_varint_bound facts
      exact ⟨.CancelPush (u64Var n hn), by simp [FrameRel, u64Var_val, hn]⟩
    | goaway n =>
      cases hv
      have hn := one_varint_bound facts
      exact ⟨.Goaway (u64Var n hn), by simp [FrameRel, u64Var_val, hn]⟩
    | maxPushId n =>
      cases hv
      have hn := one_varint_bound facts
      exact ⟨.MaxPushId (u64Var n hn), by simp [FrameRel, u64Var_val, hn]⟩
    | settings ps =>
      cases hv
      have hpv : ∀ x ∈ ps, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value := by
        have := params_varint raw.payload.length raw.payload
        have facts' : Http3Spec.settingsParamsAux raw.payload.length raw.payload = (ps, true) := facts
        rw [facts'] at this
        exact this
      obtain ⟨hf, ht, hb⟩ := settingsValues_varint hpv
      exact ⟨.Settings ⟨peerOf _ hf ht hb, ps.any (fun x => Http3Spec.isReservedH2Setting x.id),
          decide (ps.map Http3Spec.Setting.id).Nodup⟩,
        ps, rfl, hpv, ⟨raw.payload, facts, lb⟩, peerOf_settings _ hf ht hb, rfl, rfl⟩
    | unknown k b =>
      cases hv
      obtain ⟨rfl, rfl, hdef⟩ := facts
      exact ⟨.Unknown (u64Var _ tb) (u64Var _ lb), raw.payload, by simp [u64Var_val], by simp [u64Var_val],
        by simpa [u64Var_val] using tb, by simpa [u64Var_val] using lb, Or.inr (by simpa [u64Var_val] using hdef)⟩

end Http3EngineRefines

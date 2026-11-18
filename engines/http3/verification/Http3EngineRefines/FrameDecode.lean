import Http3EngineRefines.Model

/-! # Peer frames a frame reader can produce

The spec's `frame` step takes a frame some raw frame decodes to
(`decodePeerFrame`, RFC 9114 section 7.1). For each frame the engine takes
without a field section or content, this gives the raw frame: its type and
the shortest encoding of its payload (RFC 9000 section 16). -/

open Aeneas Aeneas.Std Result

namespace Http3EngineRefines

theorem varint_encodes {n : Nat} (h : Http3Engine.VarInt n) :
    Wire.Varint.Encodes n (Wire.Varint.write n : List UInt8) :=
  Wire.Varint.write_encodes n (by
    unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max at h; omega)

theorem decode_write {n : Nat} (h : Http3Engine.VarInt n) (rest : Http3Engine.Bytes) :
    Http3Spec.decodeVarint (Wire.Varint.write n ++ rest) = some (n, rest) :=
  Wire.Varint.encodes_decode (varint_encodes h) rest

theorem one_varint {n : Nat} (h : Http3Engine.VarInt n) :
    Http3Spec.exactlyOneVarint (Wire.Varint.write n) = some n := by
  have := decode_write h []
  simp only [List.append_nil] at this
  simp [Http3Spec.exactlyOneVarint, this]

theorem write_ne_nil (n : Nat) : (Wire.Varint.write n : List UInt8) ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [Wire.Varint.write_length] at this
  simp at this

theorem settingsWire_cons (x : Http3Spec.Setting) (rest : List Http3Spec.Setting) :
    settingsWire (x :: rest) = Wire.Varint.write x.id ++ (Wire.Varint.write x.value ++ settingsWire rest) := by
  simp [settingsWire]

theorem settingsWire_length (ss : List Http3Spec.Setting) : ss.length ≤ (settingsWire ss).length := by
  induction ss with
  | nil => simp [settingsWire]
  | cons x rest ih =>
    rw [settingsWire_cons]
    have := write_ne_nil x.id
    have : 0 < (Wire.Varint.write x.id : List UInt8).length := List.length_pos_iff.mpr this
    simp only [List.length_append, List.length_cons]
    omega

/-- The SETTINGS reader reads back the entries of their shortest encoding. -/
theorem params_wire (ss : List Http3Spec.Setting)
    (hv : ∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value) (fuel : Nat)
    (hf : ss.length ≤ fuel) : Http3Spec.settingsParamsAux fuel (settingsWire ss) = (ss, true) := by
  induction ss generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x rest ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨hi, hval⟩ := hv x (by simp)
    have ne : settingsWire (x :: rest) ≠ [] := by
      rw [settingsWire_cons]; simp [write_ne_nil]
    obtain ⟨b, bs, hb⟩ : ∃ b bs, settingsWire (x :: rest) = b :: bs := by
      cases e : settingsWire (x :: rest) with
      | nil => exact absurd e ne
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hb]
    simp only [Http3Spec.settingsParamsAux]
    rw [← hb, settingsWire_cons]
    simp only [decode_write hi, decode_write hval]
    rw [ih (fun y hy => hv y (by simp [hy])) f (by simp at hf; omega)]

section
variable (limits : Qpack.Limits) (c : Http3Engine.Config) (a : Http3Engine.Connection) (r : Http3Engine.Stream)

theorem decode_goaway {n : Nat} (h : Http3Engine.VarInt n) :
    Http3Engine.decodePeerFrame limits c a r ⟨0x7, Wire.Varint.write n⟩ = .ok (.goaway n) := by
  simp [Http3Engine.decodePeerFrame, Http3Spec.checkPayload, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.goaway, one_varint h]

theorem decode_max_push {n : Nat} (h : Http3Engine.VarInt n) :
    Http3Engine.decodePeerFrame limits c a r ⟨0xd, Wire.Varint.write n⟩ = .ok (.maxPushId n) := by
  simp [Http3Engine.decodePeerFrame, Http3Spec.checkPayload, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.goaway,
    Http3Spec.FrameType.maxPushId, one_varint h]

theorem decode_cancel_push {n : Nat} (h : Http3Engine.VarInt n) :
    Http3Engine.decodePeerFrame limits c a r ⟨0x3, Wire.Varint.write n⟩ = .ok (.cancelPush n) := by
  simp [Http3Engine.decodePeerFrame, Http3Spec.checkPayload, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush, one_varint h]

theorem decode_settings {ss : List Http3Spec.Setting}
    (hv : ∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value) :
    Http3Engine.decodePeerFrame limits c a r ⟨0x4, settingsWire ss⟩ = .ok (.settings ss) := by
  have hp : Http3Spec.settingsParams (settingsWire ss) = (ss, true) :=
    params_wire ss hv _ (settingsWire_length ss)
  simp [Http3Engine.decodePeerFrame, Http3Spec.checkPayload, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, hp]

theorem decode_unknown {kind : Nat} (bytes : Http3Engine.Bytes)
    (h : Http3Spec.isReservedH2FrameType kind = true ∨ Http3Spec.isDefinedFrameType kind = false) :
    Http3Engine.decodePeerFrame limits c a r ⟨kind, bytes⟩ = .ok (.unknown kind bytes) := by
  by_cases hr : Http3Spec.isReservedH2FrameType kind = true
  · simp [Http3Engine.decodePeerFrame, hr]
  · have hd : Http3Spec.isDefinedFrameType kind = false := by simpa [hr] using h
    simp only [Http3Spec.isDefinedFrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hd
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h3⟩, h4⟩, h5⟩, h7⟩, hd⟩ := hd
    simp [Http3Engine.decodePeerFrame, Http3Spec.checkPayload, hr, h0, h1, h3, h4, h5, h7, hd]

end

/-- A step on a frame of a raw frame the reader decoded. -/
theorem frame_core {c : Http3Engine.Config} {a : Http3Engine.Connection} {id : Nat} {r : Http3Engine.Stream}
    {v : Http3Engine.Frame} (d x rp : Bool) (found : a.streams id = some r) (source : Http3Engine.FramedSource r)
    (raw : Http3Spec.RawFrame) (tb : Http3Engine.VarInt raw.type) (lb : Http3Engine.VarInt raw.payload.length)
    (dec : Http3Engine.decodePeerFrame Qpack.floorLimits c a r raw = .ok v)
    (ready : Http3Engine.FrameReady a id v) :
    Http3Engine.CoreStep c a (.frame id v d x rp) (Http3Engine.receiveFrame c a id v d x rp) := by
  have e : Http3Engine.decodedPeerFrame Qpack.floorLimits c a r raw = v := by
    unfold Http3Engine.decodedPeerFrame; rw [dec]; rfl
  have := Http3Engine.CoreStep.frame a id raw Qpack.floorLimits r d x rp found source tb lb
    (by rw [dec]; rfl) (by rw [e]; exact ready)
  rw [e] at this
  exact this

/-- Every frame the engine names has a raw frame. -/
theorem frame_raw (c : Http3Engine.Config) (a : Http3Engine.Connection) (r : Http3Engine.Stream)
    {f : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame} (hf : FrameRel f v) :
    ∃ raw : Http3Spec.RawFrame, Http3Engine.VarInt raw.type ∧ Http3Engine.VarInt raw.payload.length ∧
      Http3Engine.decodePeerFrame Qpack.floorLimits c a r raw = .ok v := by
  have v7 : Http3Engine.VarInt 0x7 := by unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have vd : Http3Engine.VarInt 0xd := by unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have v3 : Http3Engine.VarInt 0x3 := by unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have v4 : Http3Engine.VarInt 0x4 := by unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have short : ∀ n, (Wire.Varint.write n : List UInt8).length ≤ 8 := by
    intro n; rw [Wire.Varint.write_length]
    have : 2 ^ Wire.Varint.minTag n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by have := Wire.Varint.minTag_lt n; omega)
    simpa using this
  have vs : ∀ n, Http3Engine.VarInt (Wire.Varint.write n : List UInt8).length := by
    intro n; have := short n; unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  cases f with
  | Settings sf =>
    obtain ⟨ss, rfl, hv, hl, _⟩ := hf
    exact ⟨⟨0x4, settingsWire ss⟩, v4, hl, decode_settings _ c a r hv⟩
  | Goaway n =>
    obtain ⟨rfl, hn⟩ := hf; exact ⟨⟨0x7, Wire.Varint.write n.val⟩, v7, vs _, decode_goaway _ c a r hn⟩
  | MaxPushId n =>
    obtain ⟨rfl, hn⟩ := hf; exact ⟨⟨0xd, Wire.Varint.write n.val⟩, vd, vs _, decode_max_push _ c a r hn⟩
  | CancelPush n =>
    obtain ⟨rfl, hn⟩ := hf; exact ⟨⟨0x3, Wire.Varint.write n.val⟩, v3, vs _, decode_cancel_push _ c a r hn⟩
  | Unknown kind length =>
    obtain ⟨bytes, hlen, rfl, hk, hl, hd⟩ := hf
    exact ⟨⟨kind.val, bytes⟩, hk, by rw [hlen]; exact hl, decode_unknown _ c a r bytes hd⟩

end Http3EngineRefines

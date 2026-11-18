import Http3EngineRefines.Frame

/-! # Which Rust frames name a spec frame

`frame_fits` is exactly "some spec frame is this Rust frame" (`FrameRel`):
`frame_fits_iff`. Every Rust frame either names a spec frame, and the step
theorems of `FrameStep.lean` and `LiveFrame.lean` cover it, or names none,
and `prepare_live` gives no transition for it (`frame_unfit_none`); `handle`
then refuses it with the state unchanged (`handle_unfit` in `Handle.lean`). A SETTINGS frame names a
spec frame exactly when every value it keeps is a variable-length integer
(RFC 9114 section 7.2.4, RFC 9000 section 16): the witness entries are the
kept values, a reserved identifier when the reader saw one, and a repeated
identifier when it saw one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem write_short (n : Nat) : (Wire.Varint.write n : List UInt8).length ≤ 8 := by
  rw [Wire.Varint.write_length]
  have : 2 ^ Wire.Varint.minTag n ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by decide) (by have := Wire.Varint.minTag_lt n; omega)
  simpa using this

theorem settingsWire_short (ss : List Http3Spec.Setting) : (settingsWire ss).length ≤ 16 * ss.length := by
  induction ss with
  | nil => simp [settingsWire]
  | cons x rest ih =>
    rw [settingsWire_cons]
    have := write_short x.id
    have := write_short x.value
    simp only [List.length_append, List.length_cons]
    omega

/-- Whether every kept value is a variable-length integer. -/
def SettingsFit (p : fictionet_engine_http3.PeerSettings) : Prop :=
  (∀ n, p.fields = some n → Http3Engine.VarInt n.val) ∧ Http3Engine.VarInt p.table.val ∧
    Http3Engine.VarInt p.blocked.val

theorem settings_fit_spec (p : fictionet_engine_http3.PeerSettings) :
    ∃ b, fictionet_engine_http3.settings_fit p = ok b ∧ (b = true ↔ SettingsFit p) := by
  have e : ∀ w : U64, w.val ≤ fictionet_engine_http3.VARINT_MAX.val ↔ Http3Engine.VarInt w.val :=
    fun w => (u64_le _ _).symm.trans (varint_le w)
  obtain ⟨fields, table, blocked⟩ := p
  unfold fictionet_engine_http3.settings_fit SettingsFit
  cases fields with
  | none => simp [e]
  | some n => simp [e]

/-- The values a SETTINGS frame of variable-length integers keeps are
variable-length integers. -/
theorem settingsValues_fit {ss : List Http3Spec.Setting}
    (hv : ∀ x ∈ ss, Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value)
    {p : fictionet_engine_http3.PeerSettings} (hp : settings p = Http3Engine.settingsValues ss) :
    SettingsFit p := by
  have v0 : Http3Engine.VarInt 0 := by
    unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have found : ∀ k, ∀ x, ss.find? (fun s => s.id == k) = some x → Http3Engine.VarInt x.value :=
    fun k x hx => (hv x (List.mem_of_find?_eq_some hx)).2
  obtain ⟨fields, table, blocked⟩ := p
  simp only [settings, Http3Engine.settingsValues, Http3Engine.Settings.mk.injEq] at hp
  obtain ⟨hf, ht, hb⟩ := hp
  refine ⟨fun n hn => ?_, ?_, ?_⟩
  · subst hn
    simp only [Option.map_some] at hf
    obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp hf.symm
    rw [← hxv]; exact found _ x hx
  · cases hx : ss.find? (fun s => s.id == 1) with
    | none => rw [hx] at ht; simp only [Option.map_none, Option.getD_none] at ht; rw [ht]; exact v0
    | some x => rw [hx] at ht; simp only [Option.map_some, Option.getD_some] at ht; rw [ht]; exact found _ x hx
  · cases hx : ss.find? (fun s => s.id == 7) with
    | none => rw [hx] at hb; simp only [Option.map_none, Option.getD_none] at hb; rw [hb]; exact v0
    | some x => rw [hx] at hb; simp only [Option.map_some, Option.getD_some] at hb; rw [hb]; exact found _ x hx

/-- Entries a reader could have decoded to the summary `sf`: the kept
values, then a setting HTTP/2 reserved if `sf.reserved`, then a repeated
identifier unless `sf.distinct`. -/
def settingsOf (sf : fictionet_engine_http3.SettingsFrame) : List Http3Spec.Setting :=
  ⟨1, sf.values.table.val⟩ :: ⟨7, sf.values.blocked.val⟩ ::
    ((sf.values.fields.map fun n => [⟨6, n.val⟩]).getD [] ++
      ((if sf.reserved then [⟨2, 0⟩] else []) ++ (if sf.distinct then [] else [⟨1, 0⟩])))

theorem settingsOf_rel (sf : fictionet_engine_http3.SettingsFrame) (hp : SettingsFit sf.values) :
    FrameRel (.Settings sf) (.settings (settingsOf sf)) := by
  obtain ⟨⟨fields, table, blocked⟩, reserved, distinct⟩ := sf
  obtain ⟨hf, ht, hb⟩ := hp
  have small : ∀ n, n < 8 → Http3Engine.VarInt n := by
    intro n hn; unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  have hv : ∀ x ∈ settingsOf ⟨⟨fields, table, blocked⟩, reserved, distinct⟩,
      Http3Engine.VarInt x.id ∧ Http3Engine.VarInt x.value := by
    have v0 := small 0 (by omega)
    have v1 := small 1 (by omega)
    have v2 := small 2 (by omega)
    have v6 := small 6 (by omega)
    have v7 := small 7 (by omega)
    simp only at ht hb hf
    simp only [settingsOf]
    cases fields with
    | none => cases reserved <;> cases distinct <;> simp [v0, v1, v2, v6, v7, ht, hb]
    | some n => cases reserved <;> cases distinct <;> simp [v0, v1, v2, v6, v7, ht, hb, hf n rfl]
  refine ⟨_, rfl, hv, ⟨_, params_wire _ hv _ (settingsWire_length _), ?_⟩, ?_, ?_, ?_⟩
  · have hl : (settingsOf ⟨⟨fields, table, blocked⟩, reserved, distinct⟩).length ≤ 5 := by
      simp only [settingsOf]
      cases fields <;> cases reserved <;> cases distinct <;> simp
    have := settingsWire_short (settingsOf ⟨⟨fields, table, blocked⟩, reserved, distinct⟩)
    unfold Http3Engine.VarInt Http3Spec.varintMax Wire.Varint.max; omega
  · simp only [settingsOf]
    cases fields <;> cases reserved <;> cases distinct <;>
      simp [settings, Http3Engine.settingsValues]
  · simp only [settingsOf]
    cases fields <;> cases reserved <;> cases distinct <;> simp [Http3Spec.isReservedH2Setting]
  · simp only [settingsOf]
    cases fields <;> cases reserved <;> cases distinct <;> simp

/-- `frame_fits` decides whether a Rust frame names a spec frame. -/
theorem frame_fits_spec (f : fictionet_engine_http3.PeerFrame) :
    ∃ b, fictionet_engine_http3.frame_fits f = ok b ∧ (b = true ↔ ∃ v, FrameRel f v) := by
  cases f with
  | Settings sf =>
    obtain ⟨b, hb, hbi⟩ := settings_fit_spec sf.values
    refine ⟨b, by simp [fictionet_engine_http3.frame_fits, hb], hbi.trans ⟨fun hp => ⟨_, settingsOf_rel sf hp⟩, ?_⟩⟩
    rintro ⟨v, ss, rfl, hv, _, hval, _⟩
    exact settingsValues_fit hv hval
  | Goaway n => exact ⟨_, rfl, by rw [decide_eq_true_iff, varint_le]; simp [FrameRel]⟩
  | MaxPushId n => exact ⟨_, rfl, by rw [decide_eq_true_iff, varint_le]; simp [FrameRel]⟩
  | CancelPush n => exact ⟨_, rfl, by rw [decide_eq_true_iff, varint_le]; simp [FrameRel]⟩
  | Unknown kind length =>
    refine ⟨_, by simp only [fictionet_engine_http3.frame_fits, reserved_frame_spec, defined_frame_spec, bind_ok]; rfl,
      ?_⟩
    constructor
    · intro hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true, varint_le] at hb
      obtain ⟨⟨hk, hl⟩, hd⟩ := hb
      exact ⟨_, List.replicate length.val 0, by simp, rfl, hk, hl, hd⟩
    · rintro ⟨_, bytes, _, rfl, hk, hl, hd⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true, varint_le]
      exact ⟨⟨hk, hl⟩, hd⟩

theorem frame_fits_iff (f : fictionet_engine_http3.PeerFrame) :
    fictionet_engine_http3.frame_fits f = ok true ↔ ∃ v, FrameRel f v := by
  obtain ⟨b, hb, hbi⟩ := frame_fits_spec f
  rw [hb, ← hbi]
  simp

theorem frame_fits_rel {f : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame} (hf : FrameRel f v) :
    fictionet_engine_http3.frame_fits f = ok true :=
  (frame_fits_iff f).mpr ⟨v, hf⟩

/-- The spec's `Settings` names the kept values. -/
theorem settings_inj {p p' : fictionet_engine_http3.PeerSettings} (h : settings p = settings p') : p = p' := by
  obtain ⟨f, t, b⟩ := p
  obtain ⟨f', t', b'⟩ := p'
  simp only [settings, Http3Engine.Settings.mk.injEq] at h
  obtain ⟨hf, ht, hb⟩ := h
  have e : ∀ x y : U64, x.val = y.val → x = y := fun x y h => UScalar.eq_of_val_eq h
  have hff : f = f' := by
    cases f <;> cases f' <;> simp at hf <;> first | rfl | rw [e _ _ hf]
  rw [hff, e t t' ht, e b b' hb]

/-- A spec frame names at most one Rust frame. -/
theorem frameRel_unique {f f' : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame}
    (h : FrameRel f v) (h' : FrameRel f' v) : f = f' := by
  have e : ∀ x y : U64, x.val = y.val → x = y := fun x y h => UScalar.eq_of_val_eq h
  cases f with
  | Settings sf =>
    obtain ⟨ss, rfl, _, _, hv, hr, hd⟩ := h
    cases f' with
    | Settings sf' =>
      obtain ⟨ss', he, _, _, hv', hr', hd'⟩ := h'
      cases he
      obtain ⟨vals, res, dis⟩ := sf
      obtain ⟨vals', res', dis'⟩ := sf'
      simp only at hv hr hd hv' hr' hd'
      rw [settings_inj (hv.trans hv'.symm), hr.trans hr'.symm, hd.trans hd'.symm]
    | Goaway _ => obtain ⟨he, _⟩ := h'; cases he
    | MaxPushId _ => obtain ⟨he, _⟩ := h'; cases he
    | CancelPush _ => obtain ⟨he, _⟩ := h'; cases he
    | Unknown _ _ => obtain ⟨_, _, he, _⟩ := h'; cases he
  | Goaway n =>
    obtain ⟨rfl, _⟩ := h
    cases f' with
    | Goaway n' => obtain ⟨he, _⟩ := h'; simp only [Http3Engine.Frame.goaway.injEq] at he; rw [e n n' he]
    | Settings _ => obtain ⟨_, he, _⟩ := h'; cases he
    | MaxPushId _ => obtain ⟨he, _⟩ := h'; cases he
    | CancelPush _ => obtain ⟨he, _⟩ := h'; cases he
    | Unknown _ _ => obtain ⟨_, _, he, _⟩ := h'; cases he
  | MaxPushId n =>
    obtain ⟨rfl, _⟩ := h
    cases f' with
    | MaxPushId n' => obtain ⟨he, _⟩ := h'; simp only [Http3Engine.Frame.maxPushId.injEq] at he; rw [e n n' he]
    | Settings _ => obtain ⟨_, he, _⟩ := h'; cases he
    | Goaway _ => obtain ⟨he, _⟩ := h'; cases he
    | CancelPush _ => obtain ⟨he, _⟩ := h'; cases he
    | Unknown _ _ => obtain ⟨_, _, he, _⟩ := h'; cases he
  | CancelPush n =>
    obtain ⟨rfl, _⟩ := h
    cases f' with
    | CancelPush n' => obtain ⟨he, _⟩ := h'; simp only [Http3Engine.Frame.cancelPush.injEq] at he; rw [e n n' he]
    | Settings _ => obtain ⟨_, he, _⟩ := h'; cases he
    | Goaway _ => obtain ⟨he, _⟩ := h'; cases he
    | MaxPushId _ => obtain ⟨he, _⟩ := h'; cases he
    | Unknown _ _ => obtain ⟨_, _, he, _⟩ := h'; cases he
  | Unknown k l =>
    obtain ⟨bytes, hl, rfl, _⟩ := h
    cases f' with
    | Unknown k' l' =>
      obtain ⟨bytes', hl', he, _⟩ := h'
      simp only [Http3Engine.Frame.unknown.injEq] at he
      obtain ⟨hk, rfl⟩ := he
      rw [e k k' hk, e l l' (hl.symm.trans hl')]
    | Settings _ => obtain ⟨_, he, _⟩ := h'; cases he
    | Goaway _ => obtain ⟨he, _⟩ := h'; cases he
    | MaxPushId _ => obtain ⟨he, _⟩ := h'; cases he
    | CancelPush _ => obtain ⟨he, _⟩ := h'; cases he

/-- A Rust frame that names no spec frame is refused: `prepare_live` gives
no transition, so the state is unchanged. -/
theorem frame_unfit_none (h : Core c s a) (w : U64) {f : fictionet_engine_http3.PeerFrame} (d : Bool)
    (hn : fictionet_engine_http3.frame_fits f = ok false) :
    Http3.prepare_live s (.Frame w f d) = ok none := by
  obtain ⟨rs, o, hrs, _, _, _, ho, hm⟩ := find_row h w
  simp only [Http3.prepare_live, Http3.prepare_frame, ho, bind_ok]
  cases o with
  | none => rfl
  | some k =>
    obtain ⟨hk, _, _⟩ := hm
    simp [Http3Rows.get_spec _ s.rows rs hrs k hk, hn]

end Http3EngineRefines

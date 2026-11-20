import SshRefines.Negotiate

/-! # Strict KEX and the place of the client's EXT_INFO

`strict_of_spec`: the engine's test of the two first KEXINITs' markers is
`Ssh.strictOf` (draft-miller-sshm-strict-kex-01 section 3.1).
`first_kexinit_refused_spec`: on the first exchange the markers are taken,
and with strict KEX on a KEXINIT that was not the first packet is refused
(`SshSpec.firstKexinitRefused`, section 3.2). `restart_spec`,
`ext_info_after_spec`, `ext_info_at_newkeys_spec`, `place_of_spec` and
`initial_kex_message_spec`: the small functions of strict KEX section 3.3
and RFC 8308 section 2.4 are the spec's. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open View

variable {B N M A W : Type}

/-- The number of every message is the spec's number of its view. -/
theorem number_spec (m : Model B N M A) (x : types.Msg B N) :
    ∃ n, types.Msg.number x = ok n ∧ n.val = SshSpec.Message.number (msg m x) := by
  cases x <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [msg, SshSpec.Message.number, Ssh.msgNum, Ssh.encodeMsg, types.number.DISCONNECT,
      types.number.IGNORE, types.number.UNIMPLEMENTED, types.number.DEBUG,
      types.number.SERVICE_REQUEST, types.number.SERVICE_ACCEPT, types.number.KEXINIT,
      types.number.NEWKEYS, types.number.KEXDH_INIT, types.number.KEXDH_REPLY,
      types.number.USERAUTH_REQUEST, types.number.USERAUTH_FAILURE,
      types.number.USERAUTH_SUCCESS, types.number.USERAUTH_BANNER, types.number.USERAUTH_60,
      types.number.GLOBAL_REQUEST, types.number.REQUEST_SUCCESS, types.number.REQUEST_FAILURE,
      types.number.CHANNEL_OPEN, types.number.CHANNEL_OPEN_CONFIRMATION,
      types.number.CHANNEL_OPEN_FAILURE, types.number.CHANNEL_WINDOW_ADJUST,
      types.number.CHANNEL_DATA, types.number.CHANNEL_EXTENDED_DATA, types.number.CHANNEL_EOF,
      types.number.CHANNEL_CLOSE, types.number.CHANNEL_REQUEST, types.number.CHANNEL_SUCCESS,
      types.number.CHANNEL_FAILURE]
  all_goals rfl

theorem strict_c_bytes : sliceBytes names.KEX_STRICT_C.to_slice = Ssh.strictClient := by
  unfold names.KEX_STRICT_C; decide

theorem strict_s_bytes : sliceBytes names.KEX_STRICT_S.to_slice = Ssh.strictServer := by
  unfold names.KEX_STRICT_S; decide

theorem strict_c_v00_bytes : sliceBytes names.KEX_STRICT_C_V00.to_slice = Ssh.strictClientV00 := by
  unfold names.KEX_STRICT_C_V00; decide

theorem strict_s_v00_bytes : sliceBytes names.KEX_STRICT_S_V00.to_slice = Ssh.strictServerV00 := by
  unfold names.KEX_STRICT_S_V00; decide

theorem ext_info_s_bytes : sliceBytes names.EXT_INFO_S.to_slice = SshSpec.«name» "ext-info-s" := by
  unfold names.EXT_INFO_S; decide

section
variable {bi : world.Bytes B} {wi : world.World W B N M} {ai : world.Accounts A B}
  {m : Model B N M A} {c : SshSpec.Config} {w : W}

/-- Strict KEX section 3.1: the engine's marker test is `Ssh.strictOf`. -/
theorem strict_of_spec (laws : Laws bi wi ai m c w) (client server : Slice B) :
    ∃ r, engine.strict_of bi.coreconvertAsRefSelfSliceU8Inst client server = ok r ∧
      strict r = Ssh.strictOf (client.val.map m.bytes) (server.val.map m.bytes) := by
  unfold engine.strict_of Ssh.strictOf
  simp only [index_full, bind_ok, contains_spec laws, strict_c_bytes, strict_s_bytes,
    strict_c_v00_bytes, strict_s_v00_bytes]
  cases (client.val.map m.bytes).contains Ssh.strictClient <;>
    cases (server.val.map m.bytes).contains Ssh.strictServer <;>
    cases (client.val.map m.bytes).contains Ssh.strictClientV00 <;>
    cases (server.val.map m.bytes).contains Ssh.strictServerV00 <;>
    exact ⟨_, rfl, rfl⟩

end

/-- Strict KEX section 3.1 and RFC 8308 section 2.1 (`SshSpec.firstKexinit`):
the markers of the first KEXINITs. Only the strict flag and the place of the
client's EXT_INFO change. -/
theorem first_kexinit_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (k : types.KexInit B) :
    ∃ st ei, engine.Ssh.first_kexinit bi wi ai s k =
        ok (match s.exchange with
          | none => s
          | some _ => { s with strict := st, ext_info := ei }) ∧
      view m c (match s.exchange with
          | none => s
          | some _ => { s with strict := st, ext_info := ei }) =
        SshSpec.firstKexinit (view m c s) (kex m k) := by
  unfold engine.Ssh.first_kexinit SshSpec.firstKexinit
  cases hx : s.exchange with
  | none => exact ⟨.Off, .NotOffered, rfl, by simp [view, hx]⟩
  | some x =>
    obtain ⟨r, hr, hrv⟩ := strict_of_spec laws (alloc.vec.Vec.deref k.kex)
      (alloc.vec.Vec.deref x.own.kex)
    rw [deref_val, deref_val] at hrv
    have hc := contains_spec laws (alloc.vec.Vec.deref x.own.kex) names.EXT_INFO_S.to_slice
    rw [deref_val, ext_info_s_bytes] at hc
    cases he : (x.own.kex.val.map m.bytes).contains (SshSpec.«name» "ext-info-s") with
    | true =>
      refine ⟨r, .Offered, ?_, ?_⟩
      · simp only [hr, bind_ok, index_full, hc, he, ↓reduceIte]
      · simp [view, hx, exchange, hrv, kex, extInfo]
        simpa using he
    | false =>
      refine ⟨r, .NotOffered, ?_, ?_⟩
      · simp only [hr, bind_ok, index_full, hc, he, Bool.false_eq_true, ↓reduceIte]
      · simp [view, hx, exchange, hrv, kex, extInfo]
        simpa using he

theorem u32_bne_one (x : Std.U32) : (x != 1#u32) = (u32 x != 1) := by
  by_cases hx : x = 1#u32
  · subst hx
    rfl
  · have hu : u32 x ≠ 1 := by
      intro e
      apply hx
      apply UScalar.eq_of_val_eq
      have h1 : (u32 x).toNat = x.val := rfl
      rw [e] at h1
      simpa using h1.symm
    rw [bne_iff_ne.mpr hx, bne_iff_ne.mpr hu]

/-- Strict KEX sections 3.1, 3.2 (`SshSpec.firstKexinitRefused`). The state
after changes only the strict flag and the place of the client's EXT_INFO. -/
theorem first_kexinit_refused_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (k : types.KexInit B) :
    ∃ b st ei, engine.Ssh.first_kexinit_refused bi wi ai s k = ok (b, { s with strict := st, ext_info := ei }) ∧
      (b, view m c { s with strict := st, ext_info := ei }) =
        SshSpec.firstKexinitRefused (view m c s) (kex m k) := by
  unfold engine.Ssh.first_kexinit_refused SshSpec.firstKexinitRefused
  cases hs : s.session_id with
  | some sid =>
    refine ⟨false, s.strict, s.ext_info, ?_, ?_⟩
    · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      rw [← hs]
    · simp [view, hs]
  | none =>
    obtain ⟨st, ei, h, hv⟩ := first_kexinit_spec bi wi ai m c s laws k
    have vs : (view m c s).sessionId = none := by simp [view, hs]
    simp only [vs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, core.option.Option.is_some,
      hs, h, bind_ok]
    rw [← hv]
    cases hx : s.exchange with
    | none =>
      cases hst : s.strict
      · refine ⟨false, s.strict, s.ext_info, ?_, ?_⟩
        · simp [hst]
          rw [← hst, ← hx, ← hs]
        · simp [hst, view, strict, hx, hs]
      · refine ⟨s.receive_sequence != 1#u32, s.strict, s.ext_info, ?_, ?_⟩
        · simp [hst]
          rw [← hst, ← hx, ← hs]
        · simp [hst, view, strict, hx, hs, u32_bne_one]
    | some x =>
      cases st
      · refine ⟨false, .Off, ei, ?_, ?_⟩
        · rfl
        · simp [view, strict, hs]
      · refine ⟨s.receive_sequence != 1#u32, .On, ei, ?_, ?_⟩
        · rfl
        · simp [view, strict, hs, u32_bne_one]

/-- Strict KEX section 3.3 (`Ssh.restart`). -/
theorem restart_spec (st : engine.Strict) (sq : Std.U32) :
    ∃ r, engine.restart st sq = ok r ∧ u32 r = Ssh.restart (strict st) (u32 sq) := by
  cases st <;> exact ⟨_, rfl, rfl⟩

/-- RFC 8308 section 2.4 (`SshSpec.extInfoAfter`). -/
theorem ext_info_after_spec (e : engine.ExtInfo) :
    ∃ r, engine.ext_info_after e = ok r ∧ extInfo r = SshSpec.extInfoAfter (extInfo e) := by
  cases e <;> exact ⟨_, rfl, rfl⟩

/-- RFC 8308 section 2.4 (`SshSpec.extInfoAtNewkeys`). -/
theorem ext_info_at_newkeys_spec (e : engine.ExtInfo) :
    ∃ r, engine.ext_info_at_newkeys e = ok r ∧
      extInfo r = SshSpec.extInfoAtNewkeys (extInfo e) := by
  cases e <;> exact ⟨_, rfl, rfl⟩

theorem ext_info_number : engine.EXT_INFO = 7#u8 := by
  unfold engine.EXT_INFO; rfl

/-- RFC 8308 sections 2.3, 2.4 (`SshSpec.placeOf`). -/
theorem place_of_spec (e : engine.ExtInfo) (n : Std.U8) :
    ∃ r, engine.place_of e n = ok r ∧ place r = SshSpec.placeOf (extInfo e) n.val := by
  cases e
  case Next =>
    unfold engine.place_of
    by_cases h : n = 7#u8
    · subst h; exact ⟨.ExtInfo, by simp [ext_info_number], rfl⟩
    · have hv : n.val ≠ 7 := by
        intro hv; apply h; scalar_tac
      exact ⟨.Other, by simp [ext_info_number, h], by simp [place, SshSpec.placeOf, extInfo, hv]⟩
  all_goals exact ⟨_, rfl, rfl⟩

/-- Strict KEX section 3.2 (`Ssh.initialKexMessage` for a client's packets):
DISCONNECT, KEXINIT, NEWKEYS and KEXDH_INIT. -/
theorem initial_kex_message_spec (n : Std.U8) :
    engine.initial_kex_message n = ok (Ssh.initialKexMessage .client n.val) := by
  unfold engine.initial_kex_message Ssh.initialKexMessage Ssh.initialKexNumber
  have e1 : (n = 1#u8) ↔ n.val = 1 := by constructor <;> intro h <;> scalar_tac
  have e20 : (n = 20#u8) ↔ n.val = 20 := by constructor <;> intro h <;> scalar_tac
  have e21 : (n = 21#u8) ↔ n.val = 21 := by constructor <;> intro h <;> scalar_tac
  have e30 : (n = 30#u8) ↔ n.val = 30 := by constructor <;> intro h <;> scalar_tac
  simp only [e1, e20, e21, e30]
  by_cases a : n.val = 1 <;> by_cases b : n.val = 20 <;> by_cases d : n.val = 21 <;>
    by_cases f : n.val = 30 <;> simp [a, b, d, f]

/-- RFC 4253 section 12 (`Ssh.isKexMethodSpecific`): the numbers 30 to 49. -/
theorem kex_method_message_spec (n : Std.U8) :
    engine.kex_method_message n = ok (Ssh.isKexMethodSpecific n.val) := by
  unfold engine.kex_method_message Ssh.isKexMethodSpecific
  have l30 : (30#u8 ≤ n) ↔ 30 ≤ n.val := by constructor <;> intro h <;> scalar_tac
  have l49 : (n ≤ 49#u8) ↔ n.val ≤ 49 := by constructor <;> intro h <;> scalar_tac
  simp only [l30, l49]
  by_cases f : 30 ≤ n.val <;> by_cases g : n.val ≤ 49 <;> simp [f, g]

end SshRefines

#print axioms SshRefines.first_kexinit_refused_spec
#print axioms SshRefines.place_of_spec
#print axioms SshRefines.initial_kex_message_spec
#print axioms SshRefines.kex_method_message_spec


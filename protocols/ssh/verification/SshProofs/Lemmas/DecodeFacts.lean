import SshMessageWire

/-! # The transport messages: facts about the spec decoder

Spec-only facts used by `SshRfcMessages.lean`. For each transport message
number, `decodeMsg` reads the encoding of its fields (the `dec_*` lemmas),
and a payload it reads in any context is that encoding (the `inv_*`
lemmas). This file imports no translation. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace SshDecodeFacts

open Ssh Ssh.WireProps Ssh.MessageWireProps

set_option hygiene false in
/-- Reads the fields of a decoded payload into equations. -/
local macro "fields_tac" : tactic => `(tactic|
  (simp only [bind_ok, pure_ok, pEnd_iff, pRest_iff, pU32_iff, pStr_iff, pBool_iff,
      pNameList_iff, Option.some.injEq, reduceCtorEq, ↓reduceIte] at h
   casesm* _ ∧ _, ∃ _, _
   subst_vars))

theorem pBool_cons (c : UInt8) (r : Bytes) : pBool (c :: r) = .ok (c != 0, r) := rfl

theorem pNameList_split (d r : Bytes) (l : List Bytes) (hd : d.length < 2 ^ 32)
    (h : splitNameList d = some l) : pNameList (encStr d ++ r) = .ok (l, r) := by
  simp only [pNameList, bind, StateT.bind, pStr_enc d r hd]
  simp [Except.bind, h, pure, StateT.pure, Except.pure]

/-! ## Reading the encodings -/

theorem dec_disconnect (ctx : Ctx) (c : UInt32) (d l : Bytes) (hd : d.length < 2 ^ 32)
    (hl : l.length < 2 ^ 32) :
    decodeMsg ctx (1 :: (encU32 c ++ (encStr d ++ encStr l))) = .ok (.disconnect c d l) := by
  wire_run

theorem dec_ignore (ctx : Ctx) (d : Bytes) (hd : d.length < 2 ^ 32) :
    decodeMsg ctx (2 :: encStr d) = .ok (.ignore d) := by
  wire_run

theorem dec_unimplemented (ctx : Ctx) (s : UInt32) :
    decodeMsg ctx (3 :: encU32 s) = .ok (.unimplemented s) := by
  wire_run

theorem dec_debug (ctx : Ctx) (c : UInt8) (m l : Bytes) (hm : m.length < 2 ^ 32)
    (hl : l.length < 2 ^ 32) :
    decodeMsg ctx (4 :: c :: (encStr m ++ encStr l)) = .ok (.debug (c != 0) m l) := by
  rw [decodeMsg_cons]
  simp (disch := first | omega | decide) only [pBody, UInt8.reduceToNat, StateT.run', bind,
    StateT.bind, pBool_cons, pStr_enc, pStr_enc', pEnd_ok, Except.bind, pure, StateT.pure,
    Except.pure, Functor.map, StateT.map, Except.map]

theorem dec_service_request (ctx : Ctx) (s : Bytes) (hs : s.length < 2 ^ 32) :
    decodeMsg ctx (5 :: encStr s) = .ok (.serviceRequest s) := by
  wire_run

theorem dec_service_accept (ctx : Ctx) (s : Bytes) (hs : s.length < 2 ^ 32) :
    decodeMsg ctx (6 :: encStr s) = .ok (.serviceAccept s) := by
  wire_run

theorem dec_newkeys (ctx : Ctx) : decodeMsg ctx [21] = .ok .newkeys := rfl

theorem pTake_iff (n : Nat) (s a r : Bytes) : pTake n s = .ok (a, r) ↔ s = a ++ r ∧ a.length = n :=
  ⟨pTake_inv n s a r, fun ⟨h1, h2⟩ => h1 ▸ pTake_append' n a r h2⟩

theorem dec_kexinit (ctx : Ctx) (C : Bytes) (hC : C.length = 16) (d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 : Bytes) (L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 : List Bytes)
    (hd1 : d1.length < 2 ^ 32) (hs1 : splitNameList d1 = some L1)
    (hd2 : d2.length < 2 ^ 32) (hs2 : splitNameList d2 = some L2)
    (hd3 : d3.length < 2 ^ 32) (hs3 : splitNameList d3 = some L3)
    (hd4 : d4.length < 2 ^ 32) (hs4 : splitNameList d4 = some L4)
    (hd5 : d5.length < 2 ^ 32) (hs5 : splitNameList d5 = some L5)
    (hd6 : d6.length < 2 ^ 32) (hs6 : splitNameList d6 = some L6)
    (hd7 : d7.length < 2 ^ 32) (hs7 : splitNameList d7 = some L7)
    (hd8 : d8.length < 2 ^ 32) (hs8 : splitNameList d8 = some L8)
    (hd9 : d9.length < 2 ^ 32) (hs9 : splitNameList d9 = some L9)
    (hd10 : d10.length < 2 ^ 32) (hs10 : splitNameList d10 = some L10)
    (c : UInt8) (r : UInt32) :
    decodeMsg ctx (20 :: (C ++ (encStr d1 ++ (encStr d2 ++ (encStr d3 ++ (encStr d4 ++ (encStr d5 ++ (encStr d6 ++ (encStr d7 ++ (encStr d8 ++ (encStr d9 ++ (encStr d10 ++ (c :: encU32 r))))))))))))) =
      .ok (.kexinit {
        cookie := C, kexAlgs := L1, hostKeyAlgs := L2, encC2S := L3, encS2C := L4,
        macC2S := L5, macS2C := L6, compC2S := L7, compS2C := L8, langC2S := L9, langS2C := L10,
        firstKexFollows := c != 0, reserved := r
      }) := by
  rw [decodeMsg_cons]
  simp (disch := first | omega | decide) only [pBody, UInt8.reduceToNat, StateT.run', bind,
    StateT.bind, pTake_append' 16 C _ hC, pNameList_split d1 _ L1 hd1 hs1, pNameList_split d2 _ L2 hd2 hs2, pNameList_split d3 _ L3 hd3 hs3, pNameList_split d4 _ L4 hd4 hs4, pNameList_split d5 _ L5 hd5 hs5, pNameList_split d6 _ L6 hd6 hs6, pNameList_split d7 _ L7 hd7 hs7, pNameList_split d8 _ L8 hd8 hs8, pNameList_split d9 _ L9 hd9 hs9, pNameList_split d10 _ L10 hd10 hs10,
    pBool_cons, pU32_enc', pEnd_ok, Except.bind, pure, StateT.pure, Except.pure, Functor.map,
    StateT.map, Except.map]

/-- Payload fields of a decoded `SSH_MSG_DISCONNECT`. -/
structure DisconnectData where
  code : UInt32
  desc : Bytes
  lang : Bytes

/-- Decoded fields of an `SSH_MSG_DISCONNECT` payload. -/
structure DecodedDisconnect (body : Bytes) (M : Msg) (w : DisconnectData) : Prop where
  msg_eq : M = .disconnect w.code w.desc w.lang
  body_eq : body = encU32 w.code ++ (encStr w.desc ++ encStr w.lang)
  desc_len : w.desc.length < 2 ^ 32
  lang_len : w.lang.length < 2 ^ 32

theorem inv_disconnect (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (1 :: body) = .ok M) :
    ∃ w : DisconnectData, DecodedDisconnect body M w := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨{ code := _, desc := _, lang := _ }, {
    msg_eq := rfl
    body_eq := by simp only [List.append_nil, List.append_assoc]
    desc_len := by assumption
    lang_len := by assumption
  }⟩

theorem inv_ignore (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (2 :: body) = .ok M) :
    ∃ d, M = .ignore d ∧ body = encStr d ∧ d.length < 2 ^ 32 := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨_, rfl, by simp only [List.append_nil], by assumption⟩

theorem inv_service_request (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (5 :: body) = .ok M) :
    ∃ d, M = .serviceRequest d ∧ body = encStr d ∧ d.length < 2 ^ 32 := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨_, rfl, by simp only [List.append_nil], by assumption⟩

theorem inv_service_accept (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (6 :: body) = .ok M) :
    ∃ d, M = .serviceAccept d ∧ body = encStr d ∧ d.length < 2 ^ 32 := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨_, rfl, by simp only [List.append_nil], by assumption⟩

theorem inv_unimplemented (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (3 :: body) = .ok M) :
    ∃ s, M = .unimplemented s ∧ body = encU32 s := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨_, rfl, by simp only [List.append_nil]⟩

/-- Payload fields of a decoded `SSH_MSG_DEBUG`. -/
structure DebugData where
  flag : UInt8
  msg : Bytes
  lang : Bytes

/-- Decoded fields of an `SSH_MSG_DEBUG` payload. -/
structure DecodedDebug (body : Bytes) (M : Msg) (w : DebugData) : Prop where
  msg_eq : M = .debug (w.flag != 0) w.msg w.lang
  body_eq : body = w.flag :: (encStr w.msg ++ encStr w.lang)
  msg_len : w.msg.length < 2 ^ 32
  lang_len : w.lang.length < 2 ^ 32

theorem inv_debug (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (4 :: body) = .ok M) :
    ∃ w : DebugData, DecodedDebug body M w := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨{ flag := _, msg := _, lang := _ }, {
    msg_eq := rfl
    body_eq := by simp only [List.append_nil, List.append_assoc]
    msg_len := by assumption
    lang_len := by assumption
  }⟩

theorem inv_newkeys (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (21 :: body) = .ok M) :
    M = .newkeys ∧ body = [] := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  fields_tac
  exact ⟨rfl, rfl⟩

/-- Decoded fields of an `SSH_MSG_KEXINIT` payload. -/
structure DecodedKexInit (body : Bytes) (M : Msg) (kex : KexInit) (flagByte : UInt8) : Prop where
  msg_eq : M = .kexinit kex
  follows_eq : kex.firstKexFollows = (flagByte != 0)
  cookie_len : kex.cookie.length = 16
  body_eq : body = kex.cookie ++ (encNameList kex.kexAlgs ++ (encNameList kex.hostKeyAlgs ++
    (encNameList kex.encC2S ++ (encNameList kex.encS2C ++ (encNameList kex.macC2S ++
    (encNameList kex.macS2C ++ (encNameList kex.compC2S ++ (encNameList kex.compS2C ++
    (encNameList kex.langC2S ++ (encNameList kex.langS2C ++ (flagByte :: encU32 kex.reserved)))))))))))
  kexAlgs_len : (joinWith 44 kex.kexAlgs).length < 2 ^ 32
  hostKeyAlgs_len : (joinWith 44 kex.hostKeyAlgs).length < 2 ^ 32
  encC2S_len : (joinWith 44 kex.encC2S).length < 2 ^ 32
  encS2C_len : (joinWith 44 kex.encS2C).length < 2 ^ 32
  macC2S_len : (joinWith 44 kex.macC2S).length < 2 ^ 32
  macS2C_len : (joinWith 44 kex.macS2C).length < 2 ^ 32
  compC2S_len : (joinWith 44 kex.compC2S).length < 2 ^ 32
  compS2C_len : (joinWith 44 kex.compS2C).length < 2 ^ 32
  langC2S_len : (joinWith 44 kex.langC2S).length < 2 ^ 32
  langS2C_len : (joinWith 44 kex.langS2C).length < 2 ^ 32

theorem inv_kexinit (ctx : Ctx) (body : Bytes) (M : Msg) (h : decodeMsg ctx (20 :: body) = .ok M) :
    ∃ (kex : KexInit) (flagByte : UInt8), DecodedKexInit body M kex flagByte := by
  rw [decodeMsg_cons, run'_ok] at h
  obtain ⟨r0, h⟩ := h
  simp only [pBody, UInt8.reduceToNat] at h
  simp only [bind_ok, pure_ok, pEnd_iff, pU32_iff, pBool_iff, pNameList_iff, pTake_iff] at h
  casesm* _ ∧ _, ∃ _, _
  subst_vars
  exact ⟨_, _, {
    msg_eq := rfl
    follows_eq := rfl
    cookie_len := by assumption
    body_eq := by simp only [List.append_nil, List.append_assoc, List.cons_append]
    kexAlgs_len := by assumption
    hostKeyAlgs_len := by assumption
    encC2S_len := by assumption
    encS2C_len := by assumption
    macC2S_len := by assumption
    macS2C_len := by assumption
    compC2S_len := by assumption
    compS2C_len := by assumption
    langC2S_len := by assumption
    langS2C_len := by assumption
  }⟩

/-! ## Octets after a transport message

A transport message is exactly its listed fields, so octets after them are
`DecodeError.trailing` (the spec's reading of RFC 4253 sections 7.1, 10 and
11, stated in its header). -/

theorem pEnd_cons (r : UInt8) (rs : Bytes) : pEnd (r :: rs) = .error .trailing := rfl

set_option hygiene false in
/-- Reads the fields of `h`, then runs the decoder over them and the octets
after them. -/
local macro "trail_tac" : tactic => `(tactic|
  (rw [decodeMsg_cons, run'_ok] at h
   obtain ⟨r0, h⟩ := h
   simp only [pBody, UInt8.reduceToNat] at h
   simp only [bind_ok, pure_ok, pEnd_iff, pU32_iff, pStr_iff, pBool_iff, pNameList_iff, pTake_iff,
     Option.some.injEq, reduceCtorEq, ↓reduceIte] at h
   casesm* _ ∧ _, ∃ _, _
   subst_vars
   simp (disch := first | omega | decide | assumption) only [decodeMsg_cons, pBody,
     UInt8.reduceToNat, StateT.run', bind, StateT.bind, List.append_assoc, List.cons_append,
     List.nil_append, List.append_nil, pU32_enc, pStr_enc, pNameList_enc, pTake_append', pBool_cons,
     pEnd_cons, Except.bind, pure, StateT.pure, Except.pure, Functor.map, StateT.map, Except.map]))

theorem trail_disconnect (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (1 :: X) = .ok M) : decodeMsg ctx (1 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_ignore (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (2 :: X) = .ok M) : decodeMsg ctx (2 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_unimplemented (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (3 :: X) = .ok M) : decodeMsg ctx (3 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_debug (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (4 :: X) = .ok M) : decodeMsg ctx (4 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_service_request (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (5 :: X) = .ok M) : decodeMsg ctx (5 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_service_accept (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (6 :: X) = .ok M) : decodeMsg ctx (6 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_kexinit (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (20 :: X) = .ok M) : decodeMsg ctx (20 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

theorem trail_newkeys (ctx : Ctx) (X : Bytes) (M : Msg) (r : UInt8) (rs : Bytes)
    (h : decodeMsg ctx (21 :: X) = .ok M) : decodeMsg ctx (21 :: (X ++ r :: rs)) = .error .trailing := by
  trail_tac

/-- Octets after a transport message make the payload `DecodeError.trailing`
in every context. -/
theorem dec_trailing (ctx : Ctx) (k : UInt8) (X R : Bytes) (M : Msg)
    (hk : k.toNat ∈ [1, 2, 3, 4, 5, 6, 20, 21]) (h : decodeMsg ctx (k :: X) = .ok M) (hR : R ≠ []) :
    decodeMsg ctx (k :: (X ++ R)) = .error .trailing := by
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [u8 hk] at h ⊢
  · exact trail_disconnect ctx X M r rs h
  · exact trail_ignore ctx X M r rs h
  · exact trail_unimplemented ctx X M r rs h
  · exact trail_debug ctx X M r rs h
  · exact trail_service_request ctx X M r rs h
  · exact trail_service_accept ctx X M r rs h
  · exact trail_kexinit ctx X M r rs h
  · exact trail_newkeys ctx X M r rs h

end SshDecodeFacts

import SshWire

import SshWire.Theorems
/-! # The decoder accepts exactly the encodings

`WireProps.decode_encode` shows that the decoder reads back what the encoder
writes. Here the other direction, for every message without a boolean field
(`Flat`), CHANNEL_OPEN with its channel-type-specific data included: if the
decoder accepts a payload in any context, the payload is the encoding of the
message it reads (`decode_exact`). So the decoder accepts no other bytes for
these messages, and the bytes have one meaning.

The messages with a boolean field (DEBUG, KEXINIT, USERAUTH_FAILURE,
USERAUTH_REQUEST, GLOBAL_REQUEST, CHANNEL_REQUEST): RFC 4251 §5 itself makes
the reader accept more than the writer writes ("All non-zero values MUST be
interpreted as TRUE; however, applications MUST NOT store values other than
0 and 1"). For them `decode_exact_bool` states the same up to that: the
payload is the encoding except that a TRUE may be any non-zero byte. -/

namespace Ssh
namespace MessageWireProps

open WireProps

/-- The messages without a boolean field (RFC 4251 §5 boolean). -/
def Flat : Msg → Prop
  | .debug .. | .kexinit _ | .userauthFailure .. | .userauthRequest .. | .globalRequest .. |
    .channelRequest .. => False
  | _ => True

theorem run'_ok {α : Type} (p : Parser α) (s : Bytes) (v : α) :
    p.run' s = .ok v ↔ ∃ r, p s = .ok (v, r) := by
  simp only [StateT.run']
  cases h : p s with
  | error e => simp [Functor.map, Except.map]
  | ok x => obtain ⟨a, r⟩ := x; simp [Functor.map, Except.map]

theorem bind_ok {α β : Type} (p : Parser α) (f : α → Parser β) (s : Bytes) (v : β) (r : Bytes) :
    (p >>= f) s = .ok (v, r) ↔ ∃ a s', p s = .ok (a, s') ∧ f a s' = .ok (v, r) := by
  show StateT.bind p f s = _ ↔ _
  simp only [StateT.bind]
  cases h : p s with
  | error e => simp [bind, Except.bind]
  | ok x => obtain ⟨a, s'⟩ := x; simp [bind, Except.bind]

theorem pure_ok {α : Type} (a : α) (s : Bytes) (v : α) (r : Bytes) :
    (pure a : Parser α) s = .ok (v, r) ↔ a = v ∧ s = r := by
  show Except.ok (a, s) = Except.ok (v, r) ↔ _
  simp

theorem pEnd_iff (s r : Bytes) (u : Unit) : pEnd s = .ok (u, r) ↔ s = [] ∧ r = [] := by
  unfold pEnd
  cases s <;> simp

theorem pRest_iff (s r v : Bytes) : pRest s = .ok (v, r) ↔ s = v ∧ r = [] := by
  unfold pRest
  simp

theorem u8 {n : UInt8} {k : Nat} (h : n.toNat = k) : n = UInt8.ofNat k := by
  rw [← h, UInt8.ofNat_toNat]

/-- RFC 4254 §5.1: the channel-type-specific data the decoder accepts is the
encoding of the channel type it reads, and nothing follows it. -/
theorem pChanType_exact (t s : Bytes) (ct : ChanType) (r : Bytes) (h : pChanType t s = .ok (ct, r)) :
    chanTypeName ct = t ∧ s = chanTypeData ct ++ r ∧ r = [] := by
  unfold pChanType at h
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [chanTypeName, chanTypeData, *]
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pU32_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [chanTypeName, chanTypeData, *]
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pU32_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [chanTypeName, chanTypeData, *]
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pU32_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [chanTypeName, chanTypeData, *]
  · simp only [bind_ok, pure_ok, pRest_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    simp [chanTypeName, chanTypeData]

set_option hygiene false in
/-- Closes a branch of `decode_exact` once the parsed fields are equations:
the message is not `Flat`, or the payload is its encoding. -/
local macro "close_tac" : tactic => `(tactic| first
  | exact absurd hf id
  | rfl
  | (simp only [encodeMsg, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
      List.append_nil, and_true]
     exact u8 (by assumption)))

set_option hygiene false in
/-- Reads the fields of a branch of `decode_exact` into equations. -/
local macro "fields_tac" : tactic => `(tactic|
  (simp only [bind_ok, pure_ok, pEnd_iff, pRest_iff, pU32_iff, pStr_iff, pMpint_iff, pBool_iff,
      pNameList_iff, Option.some.injEq, reduceCtorEq, ↓reduceIte] at h
   casesm* _ ∧ _, ∃ _, _
   subst_vars))

/-- The decoder accepts exactly the encodings: a payload that decodes, in
any context, to a `Flat` message is that message's encoding. -/
theorem decode_exact (ctx : Ctx) (b : Bytes) (m : Msg) (h : decodeMsg ctx b = .ok m) (hf : Flat m) :
    b = encodeMsg m := by
  obtain ⟨kex, auth, ct⟩ := ctx
  cases b with
  | nil => cases h
  | cons n body =>
    rw [decodeMsg_cons, run'_ok] at h
    obtain ⟨r0, h⟩ := h
    generalize hp : pBody ⟨kex, auth, ct⟩ n = p at h
    unfold pBody at hp
    split at hp <;> subst hp <;>
    first
    | (fields_tac; close_tac)
    | (rcases kex with _ | ⟨_ | _ | _⟩ <;> rcases auth with _ | _ | _ <;> fields_tac <;> close_tac)
    | (rcases ct with _ | c <;> (try cases c) <;> fields_tac <;> close_tac)
    | (fields_tac
       obtain ⟨hn, hs, hr⟩ := pChanType_exact _ _ _ _ (by assumption)
       subst_vars
       close_tac)

/-! ## The messages with a boolean field

RFC 4251 §5: "All non-zero values MUST be interpreted as TRUE; however,
applications MUST NOT store values other than 0 and 1." So a reader takes
any non-zero byte for TRUE while the encoder writes 1. For every message,
`decode_exact_bool` states what the decoder accepts: the payload is the
encoding of the message it reads, byte for byte, except that where the
encoding writes TRUE (1) the payload may carry another non-zero byte. -/

/-- A payload byte `x` stands for the encoder's byte `y`: the same byte, or
TRUE (1) written as another non-zero byte (RFC 4251 §5). -/
def BoolByte (x y : UInt8) : Prop := x = y ∨ (y = 1 ∧ x ≠ 0)

theorem fa_refl (l : Bytes) : List.Forall₂ BoolByte l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (Or.inl rfl) ih

theorem fa_append {a a' b b' : Bytes} (h1 : List.Forall₂ BoolByte a a') (h2 : List.Forall₂ BoolByte b b') :
    List.Forall₂ BoolByte (a ++ b) (a' ++ b') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

/-- The byte the reader took for a boolean stands for the byte the encoder
writes for that boolean. -/
theorem fa_bool (c : UInt8) : List.Forall₂ BoolByte [c] (encBool (c != 0)) := by
  refine .cons ?_ .nil
  by_cases h : c = 0
  · subst h; exact Or.inl rfl
  · exact Or.inr ⟨by simp [h], h⟩

theorem fa_same (l : Bytes) {b b' : Bytes} (h : List.Forall₂ BoolByte b b') :
    List.Forall₂ BoolByte (l ++ b) (l ++ b') := fa_append (fa_refl l) h

theorem fa_of_eq {a b : Bytes} (h : a = b) : List.Forall₂ BoolByte a b := h ▸ fa_refl a

set_option hygiene false in
/-- Walks a payload and an encoding of the same shape: equal parts, and a
boolean byte read as `c` against the encoder's `encBool (c != 0)`. -/
local macro "fa_walk" : tactic => `(tactic| (
  try simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.singleton_append]
  repeat' (first
    | exact fa_refl _
    | assumption
    | exact fa_bool _
    | apply fa_same
    | apply fa_append (fa_bool _)
    | refine List.Forall₂.cons (Or.inl rfl) ?_)))

set_option hygiene false in
/-- Splits a branch whose parser reads a boolean and continues on its
value. -/
local macro "bool_branch" : tactic => `(tactic| (
  simp only [bind_ok, pBool_iff] at h
  obtain ⟨_, _, ⟨c, rfl, rfl⟩, h⟩ := h
  by_cases hc : (c != 0) = true
  · simp only [hc, ↓reduceIte, bind_ok, pure_ok, pEnd_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨rfl, ?_⟩
    simp only [encAuthMethod]
    rw [show true = (c != 0) from hc.symm]
    fa_walk
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok, pEnd_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    refine ⟨rfl, ?_⟩
    simp only [encAuthMethod]
    rw [show false = (c != 0) from hc.symm]
    fa_walk))

/-- RFC 4252 §5, §7, §8: the method-specific fields the decoder accepts are
the encoding of the method it reads, booleans as RFC 4251 §5 reads them, and
nothing follows them. -/
theorem pAuthMethod_exact (meth s : Bytes) (am : AuthMethod) (r : Bytes)
    (h : pAuthMethod meth s = .ok (am, r)) :
    r = [] ∧ List.Forall₂ BoolByte (encStr meth ++ s) (encAuthMethod am) := by
  unfold pAuthMethod at h
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fa_of_eq (by simp [encAuthMethod])⟩
  split at h
  · subst_vars; bool_branch
  split at h
  · subst_vars; bool_branch
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pStr_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fa_of_eq (by simp [encAuthMethod])⟩
  · simp only [bind_ok, pure_ok, pRest_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fa_refl _⟩

/-- RFC 4254 §4, §7.1: the request-specific data the decoder accepts is the
encoding of the global request it reads, and nothing follows it. -/
theorem pGlobalReq_exact («name» s : Bytes) (g : GlobalReq) (r : Bytes)
    (h : pGlobalReq «name» s = .ok (g, r)) :
    r = [] ∧ ∀ w, encGlobalReq w g = encStr «name» ++ encBool w ++ s := by
  unfold pGlobalReq at h
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pStr_iff, pU32_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fun w => by simp [encGlobalReq]⟩
  split at h
  · simp only [bind_ok, pure_ok, pEnd_iff, pStr_iff, pU32_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fun w => by simp [encGlobalReq]⟩
  · simp only [bind_ok, pure_ok, pRest_iff] at h
    casesm* _ ∧ _, ∃ _, _
    subst_vars
    exact ⟨rfl, fun w => by simp [encGlobalReq]⟩

set_option hygiene false in
/-- One branch of `pChanReq_exact`. -/
local macro "chan_branch" : tactic => `(tactic| (
  simp only [bind_ok, pure_ok, pEnd_iff, pRest_iff, pStr_iff, pU32_iff, pBool_iff] at h
  casesm* _ ∧ _, ∃ _, _
  subst_vars
  refine ⟨rfl, rfl, ?_⟩
  simp only [chanReqData]
  fa_walk))

/-- RFC 4254 §6: the request-specific data of a session channel request the
decoder accepts is the encoding of the request it reads, booleans as RFC
4251 §5 reads them, and nothing follows it. -/
theorem pChanReq_exact («name» s : Bytes) (q : ChanReq) (r : Bytes)
    (h : pChanReq «name» s = .ok (q, r)) :
    r = [] ∧ chanReqName q = «name» ∧ List.Forall₂ BoolByte s (chanReqData q) := by
  unfold pChanReq at h
  by_cases h0 : «name» = nm "pty-req"
  · subst h0; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at h
  by_cases h1 : «name» = nm "x11-req"
  · subst h1; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at h
  by_cases h2 : «name» = nm "env"
  · subst h2; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
  by_cases h3 : «name» = nm "shell"
  · subst h3; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at h
  by_cases h4 : «name» = nm "exec"
  · subst h4; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h4)] at h
  by_cases h5 : «name» = nm "subsystem"
  · subst h5; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h5)] at h
  by_cases h6 : «name» = nm "window-change"
  · subst h6; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h6)] at h
  by_cases h7 : «name» = nm "xon-xoff"
  · subst h7; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h7)] at h
  by_cases h8 : «name» = nm "signal"
  · subst h8; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h8)] at h
  by_cases h9 : «name» = nm "exit-status"
  · subst h9; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h9)] at h
  by_cases h10 : «name» = nm "exit-signal"
  · subst h10; rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at h; chan_branch
  rw [ite_eq_right_of_eq_false _ _ (eq_false h10)] at h
  simp only [bind_ok, pure_ok, pRest_iff] at h
  casesm* _ ∧ _, ∃ _, _
  subst_vars
  exact ⟨rfl, rfl, fa_refl _⟩

/-- The decoder accepts exactly the encodings, booleans as RFC 4251 §5 reads
them: a payload that decodes, in any context, to any message is that
message's encoding, except that where the encoding writes TRUE (1) the
payload may carry another non-zero byte. For a message without a boolean
field this is `decode_exact`. -/
theorem decode_exact_bool (ctx : Ctx) (b : Bytes) (m : Msg) (h : decodeMsg ctx b = .ok m) :
    List.Forall₂ BoolByte b (encodeMsg m) := by
  by_cases hf : Flat m
  · exact fa_of_eq (decode_exact ctx b m h hf)
  obtain ⟨kex, auth, ct⟩ := ctx
  cases b with
  | nil => cases h
  | cons n body =>
    rw [decodeMsg_cons, run'_ok] at h
    obtain ⟨r0, h⟩ := h
    generalize hp : pBody ⟨kex, auth, ct⟩ n = p at h
    unfold pBody at hp
    split at hp <;> subst hp <;>
    first
    | (fields_tac; exact absurd trivial hf)
    | (rcases kex with _ | ⟨_ | _ | _⟩ <;> rcases auth with _ | _ | _ <;> fields_tac <;>
        exact absurd trivial hf)
    | (fields_tac
       obtain rfl := u8 (by assumption)
       first
       | (show List.Forall₂ BoolByte _ (encodeMsg (Msg.userauthRequest _ _ _))
          obtain ⟨-, ha⟩ := pAuthMethod_exact _ _ _ _ (by assumption)
          simp only [encodeMsg]
          fa_walk)
       | (show List.Forall₂ BoolByte _ (encodeMsg (Msg.globalRequest _ _))
          obtain ⟨-, hg⟩ := pGlobalReq_exact _ _ _ _ (by assumption)
          simp only [encodeMsg, hg]
          fa_walk)
       | (show List.Forall₂ BoolByte _ (encodeMsg (Msg.kexinit _))
          obtain ⟨rfl, -⟩ := pTake_inv _ _ _ _ (by assumption)
          simp only [encodeMsg, encKexInit]
          fa_walk)
       | (simp only [encodeMsg]
          fa_walk
          done))
    | (rcases ct with _ | c <;> (try cases c) <;> fields_tac <;>
       obtain rfl := u8 (by assumption) <;>
       first
       | (simp only [encodeMsg, chanReqName, chanReqData]
          fa_walk
          done)
       | (obtain ⟨-, hn, hq⟩ := pChanReq_exact _ _ _ _ (by assumption)
          simp only [encodeMsg, hn]
          fa_walk))

end MessageWireProps
end Ssh

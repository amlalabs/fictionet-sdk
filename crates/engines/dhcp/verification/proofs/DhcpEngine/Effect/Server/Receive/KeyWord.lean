import DhcpEngine.Lemmas.Server.Lib
import DhcpEncodeBase
import DhcpEncodeValidate

/-! # `receive::key_word` and its loop, the one place proofs read them

`key_word key`: a word drawn from the client's key, the octets folded as
`h * 31 + octet` modulo the prime 4294967291 (`keyHash`), cut to a `u32`.
`key_word_loop` is the fold from octet `i` with the hash `h` so far.

Form: a loop and the call that runs it. `key_word_loop_eq` and
`key_word_eq` are their equation lemmas for a key of at most 255 octets
(its octet array's size), with the answers `keyHash` and `keyWordOf`. This
is the only proof that unfolds `receive::key_word` or names
`key_word_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- Octet `i` of a key's array, 0 past it. -/
def keyOctet (k : server.Key) (i : Nat) : Nat := (k.octets.val[i]?.getD 0#u8).val

/-- The hash `key_word_loop` folds from hash `h` at octet `i`. -/
def keyHash (k : server.Key) (h i : Nat) : Nat :=
  if i < k.length.val then keyHash k ((h * 31 + keyOctet k i) % 4294967291) (i + 1) else h
termination_by k.length.val - i

/-- What `key_word` answers. -/
def keyWordOf (k : server.Key) : U32 := UScalar.cast .U32 (⟨BitVec.ofNat 64 (keyHash k 0 0)⟩ : U64)

private theorem loop_eq (k : server.Key) (hk : k.length.val ≤ 255) :
    ∀ n (h : U64) (i : Usize), k.length.val - i.val = n → h.val < 4294967291 →
      server.receive.key_word_loop k h i = ok ⟨BitVec.ofNat 64 (keyHash k h.val i.val)⟩ := by
  intro n
  induction n with
  | zero =>
    intro h i hn hh
    rw [server.receive.key_word_loop]
    have hge : ¬ (i < k.length) := by change ¬ (i.val < k.length.val); omega
    have hge' : ¬ i.val < k.length.val := by omega
    simp only [hge, ↓reduceIte]
    rw [keyHash]
    simp only [hge', ↓reduceIte]
    congr 1
    apply UScalar.eq_of_val_eq
    show h.val = (BitVec.ofNat 64 h.val).toNat
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by have := h.hmax; simpa [UScalarTy.numBits] using this)).symm
  | succ n ih =>
    intro h i hn hh
    rw [server.receive.key_word_loop]
    have hlt : i < k.length := by change i.val < k.length.val; omega
    have hlt' : i.val < k.length.val := by omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨m, hm, hmv⟩ := DhcpServerEffect.ok_of_spec
      (U64.mul_spec (x := h) (y := 31#u64) (by scalar_tac))
    have hil : i.val < k.octets.val.length := by rw [k.octets.property]; simp; omega
    rw [hm, bind_ok, DhcpEncode.array_idx k.octets i (by simp; omega), bind_ok]
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U64 (k.octets.val[i.val]'hil) : U64).val =
        (k.octets.val[i.val]'hil).val := by
      rw [UScalar.cast_val_eq]
      have := (k.octets.val[i.val]'hil).hBounds
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have hcb : (UScalar.cast .U64 (k.octets.val[i.val]'hil) : U64).val < 256 := by
      rw [hc]
      have := (k.octets.val[i.val]'hil).hBounds
      simp only [UScalarTy.numBits] at this
      omega
    obtain ⟨s, hs, hsv⟩ := DhcpServerEffect.ok_of_spec
      (U64.add_spec (x := m) (y := UScalar.cast .U64 (k.octets.val[i.val]'hil)) (by scalar_tac))
    rw [hs, bind_ok]
    obtain ⟨q, hq, hqv⟩ := DhcpServerEffect.ok_of_spec
      (U64.rem_spec (x := s) (y := 4294967291#u64) (by simp))
    rw [hq, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := DhcpServerEffect.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by
      have := DhcpEncode.usize_max_ge_2_32; scalar_tac))
    rw [hi1, bind_ok]
    have hi1' : i1.val = i.val + 1 := by scalar_tac
    rw [ih q i1 (by rw [hi1']; omega) (by rw [hqv]; exact Nat.mod_lt _ (by simp))]
    have hq' : q.val = (h.val * 31 + keyOctet k i.val) % 4294967291 := by
      rw [hqv, hsv, hmv, hc]
      unfold keyOctet
      rw [List.getElem?_eq_getElem hil, Option.getD_some]
      rfl
    have hstep : keyHash k h.val i.val = keyHash k q.val i1.val := by
      rw [keyHash]
      simp only [hlt', ↓reduceIte, hq', hi1']
    rw [hstep]

/-- The effect lemma of `receive::key_word_loop`. -/
theorem key_word_loop_eq (k : server.Key) (hk : k.length.val ≤ 255) (h : U64) (i : Usize)
    (hh : h.val < 4294967291) :
    server.receive.key_word_loop k h i = ok ⟨BitVec.ofNat 64 (keyHash k h.val i.val)⟩ :=
  loop_eq k hk _ h i rfl hh

/-- The effect lemma of `receive::key_word`. -/
theorem key_word_eq (k : server.Key) (hk : k.length.val ≤ 255) :
    server.receive.key_word k = ok (keyWordOf k) := by
  unfold server.receive.key_word keyWordOf
  rw [key_word_loop_eq k hk 0#u64 0#usize (by simp), bind_ok]
  all_goals rfl

end DhcpServerRecv

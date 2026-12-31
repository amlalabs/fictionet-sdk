import FictionetEngineDhcp
import DhcpEngine.Record.Server.View
import DhcpValues
import DhcpEngine.Effect.Values.Decode

/-! # `reply::word_octets`, the one place proofs read it

`word_octets a`: the four octets of `a`, big-endian (RFC 2132 section 2,
`wordBytes`).

Form: straight-line (one outcome). `word_octets_eq` is its equation lemma, with
the answer `wordOctets a`; `wordOctets_octs` gives its octets. `shifts_eq` is
the body, which `select::address_octets` repeats. It is the only proof that
unfolds `reply::word_octets`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerDraft

/-- An octet of `x`, as the spec's. -/
theorem oct_eq_ofNat (c : U8) (n : Nat) (h : c.val = n % 256) : oct c = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change c.val = (UInt8.ofNat n).toNat
  rw [h]; simp

theorem shr_spec (a : U32) (y : I32) (k : Nat) (hy : y.toNat = k) (h0 : 0 ≤ y.val)
    (hk : y.val < 32) : ∃ r, a >>> y = ok r ∧ r.val = a.val / 2 ^ k := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := y) h0 (by simpa using hk))
  exact ⟨r, hr, by rw [hrv.1, ← hy, Nat.shiftRight_eq_div_pow]⟩

/-- The octet of `a` above its low `k` bits. -/
def octetAt (a : U32) (k : Nat) : U8 := ⟨BitVec.ofNat 8 (a.val / 2 ^ k)⟩

/-- What `word_octets` answers: the four octets of `a`, high first. -/
def wordOctets (a : U32) : Array U8 4#usize :=
  Array.make 4#usize [octetAt a 24, octetAt a 16, octetAt a 8, octetAt a 0]

theorem octetAt_val (a : U32) (k : Nat) : (octetAt a k).val = a.val / 2 ^ k % 256 := by
  show (BitVec.ofNat 8 (a.val / 2 ^ k)).toNat = _
  rw [BitVec.toNat_ofNat]

/-- The four shifts `word_octets` (and `address_octets`, the same body)
computes: the octets of `a`, high first. -/
theorem shifts_eq (a : U32) :
    (do
      let i ← a >>> 24#i32
      let i1 ← lift (UScalar.cast .U8 i)
      let i2 ← a >>> 16#i32
      let i3 ← lift (UScalar.cast .U8 i2)
      let i4 ← a >>> 8#i32
      let i5 ← lift (UScalar.cast .U8 i4)
      let i6 ← lift (UScalar.cast .U8 a)
      ok (Array.make 4#usize [i1, i3, i5, i6]) : Result (Array U8 4#usize)) =
      ok (wordOctets a) := by
  unfold wordOctets
  obtain ⟨r24, h24, h24v⟩ := shr_spec a 24#i32 24 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r16, h16, h16v⟩ := shr_spec a 16#i32 16 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r8, h8, h8v⟩ := shr_spec a 8#i32 8 rfl (by scalar_tac) (by scalar_tac)
  simp only [h24, h16, h8, bind_ok, lift]
  have c : ∀ (x : U32) (k : Nat), x.val = a.val / 2 ^ k → (UScalar.cast .U8 x : U8) = octetAt a k :=
      by
    intro x k hx
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hx, octetAt_val]
    rfl
  rw [c r24 24 h24v, c r16 16 h16v, c r8 8 h8v, c a 0 (by simp)]

/-- The effect lemma of `word_octets`. -/
theorem word_octets_eq (a : U32) : server.reply.word_octets a = ok (wordOctets a) := by
  unfold server.reply.word_octets
  exact shifts_eq a

/-- The octets `word_octets` answers are `a`'s, big-endian (RFC 2132
section 2, `wordBytes`). -/
theorem wordOctets_octs (a : U32) :
    octs (wordOctets a).val = DhcpHostDefaults.wordBytes (ip a) := by
  have ha := DhcpEngineValues.u32_lt a
  change List.map oct [octetAt a 24, octetAt a 16, octetAt a 8, octetAt a 0] = _
  simp only [DhcpHostDefaults.wordBytes, ip, DhcpEngineValues.u32_ofNat_toNat,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_⟩ <;>
    simp only [octetAt_val] <;> omega

end DhcpServerDraft

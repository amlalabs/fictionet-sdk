import FictionetEngineDhcp
import DhcpEngine.Record.Server.View
import DhcpValues
import DhcpEngine.Effect.Values.Decode

/-! # `reply::word_octets`, the one place proofs read it

`word_octets a`: the four octets of `a`, big-endian (RFC 2132 section 2,
`wordBytes`).

Form: straight-line (one outcome). `word_octets_spec` is its equation lemma. -/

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

/-- The effect lemma of `word_octets` (and `address_octets`): the octets of
`a`, big-endian (RFC 2132 section 2, `wordBytes`). -/
theorem word_octets_spec (a : U32) :
    ∃ w, server.reply.word_octets a = ok w ∧ octs w.val = DhcpHostDefaults.wordBytes (ip a) := by
  unfold server.reply.word_octets
  obtain ⟨r24, h24, h24v⟩ := shr_spec a 24#i32 24 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r16, h16, h16v⟩ := shr_spec a 16#i32 16 rfl (by scalar_tac) (by scalar_tac)
  obtain ⟨r8, h8, h8v⟩ := shr_spec a 8#i32 8 rfl (by scalar_tac) (by scalar_tac)
  have ha := DhcpEngineValues.u32_lt a
  simp only [h24, h16, h8, bind_ok, lift]
  refine Exists.intro _ ⟨rfl, ?_⟩
  change List.map oct [UScalar.cast UScalarTy.U8 r24, UScalar.cast UScalarTy.U8 r16,
    UScalar.cast UScalarTy.U8 r8, UScalar.cast UScalarTy.U8 a] = _
  simp only [DhcpHostDefaults.wordBytes, ip, DhcpEngineValues.u32_ofNat_toNat,
    List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_, oct_eq_ofNat _ _ ?_⟩ <;>
    simp only [UScalar.cast_val_eq, UScalarTy.numBits, h24v, h16v, h8v] <;> omega

end DhcpServerDraft

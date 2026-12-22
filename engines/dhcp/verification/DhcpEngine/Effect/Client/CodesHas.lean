import FictionetEngineDhcp.Groups.Codes
import DhcpEngine.Record.Server.View
import DhcpEngine.Effect.Values.Decode
import DhcpEncodeBase
import FictionetEngineDhcp.Groups.Codes_has

/-! # `Codes::has`, the one place proofs read it

Form: one equation lemma (`codes_has_spec`), since the call always answers:
`has` reads a code's bit, the spec's `codesHas`. `codes_has_spec` is the only
proof that unfolds `Codes.has`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerHostReq

theorem codes_has_spec (cs : Codes) (code : U8) :
    Codes.has cs code = ok (codesHas cs (oct code)) := by
  unfold Codes.has codesHas
  obtain ⟨i, hi, hiv⟩ := UScalar.div_spec code (y := 64#u8) (by simp)
  rw [hi, bind_ok]
  simp only [lift, bind_ok]
  have hcv : (UScalar.cast .Usize i).val = code.val / 64 := by
    have h4 := DhcpEngineValues.usize_big32
    have hb : code.val < 256 := by have := code.hBounds; simpa using this
    rw [UScalar.cast_val_eq, hiv]
    have h64 : (64#u8 : U8).val = 64 := rfl
    rw [h64]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.numBits]
    omega
  have hlt : (UScalar.cast .Usize i).val < 4 := by
    rw [hcv]; have := code.hBounds; simp at this; omega
  have hcs : cs.val.length = 4 := by simp
  rw [DhcpEncode.array_idx cs _ (by simpa using hlt), bind_ok]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (UScalar.rem_spec code (y := 64#u8) (by simp))
  rw [hr, bind_ok]
  have hr4 : (UScalar.cast .U32 r).val = code.val % 64 := by
    rw [UScalar.cast_val_eq, hrv]
    simp; omega
  obtain ⟨sh, hsh, hshv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_spec (cs.val[(UScalar.cast .Usize i).val]'(by omega)) (UScalar.cast .U32 r)
      (by rw [hr4]; simp; omega))
  rw [hsh, bind_ok, Result.ok.injEq]
  have hoct : (oct code).toNat = code.val := rfl
  rw [hoct]
  have hget : cs.val.getD (code.val / 64) 0#u64 = cs.val[(UScalar.cast .Usize i).val]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [hcv]
  rw [hget]
  have h1v : (1#u64 : U64).val = 1 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  constructor
  · intro h
    have h1 := congrArg UScalar.val h
    rw [UScalar.val_and, h1v, Nat.and_one_is_mod] at h1
    rw [← hr4, ← hshv.1]
    exact h1
  · intro h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, h1v, Nat.and_one_is_mod, hshv.1, hr4]
    exact h

end DhcpServerHostReq

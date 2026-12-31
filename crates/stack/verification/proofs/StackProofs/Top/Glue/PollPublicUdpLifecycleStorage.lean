import StorageLaws
import Library
import StackProofs.Lemmas.SliceWritten
import FictionetStack.Groups.sockets_udp_UdpSockets
import FictionetStack.Groups.sockets_Use
import FictionetStack.Groups.sockets_tag_of

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- UDP layer `memory.Memory` projected from `sockets.UdpMemory`. -/
abbrev udpMemOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

/-- UDP socket-table `layer.Rows` projected from `sockets.UdpMemory`. -/
abbrev udpRowsOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Low 32 bits of `sockets.tag_of set gen` recover `gen` exactly. -/
theorem tag_of_mod_u32 (set gen : U32) {tag : U64}
    (h : sockets.tag_of set gen = ok tag) :
    tag.val % 2 ^ 32 = gen.val := by
  unfold sockets.tag_of at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨hi1, hshl, htail⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj htail
  obtain ⟨sh, hsh, _, hsh_bv⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 set) 32#i32 (by scalar_tac) (by scalar_tac))
  obtain rfl := Library.ok_inj (hsh.symm.trans hshl)
  have hsh_eq : sh.bv = (UScalar.cast .U64 set).bv <<< (32 : Nat) := by simpa using hsh_bv
  have hCastGen : (UScalar.cast .U64 gen).val = gen.val := by scalar_tac
  have hLow : ((sh ||| UScalar.cast .U64 gen) : U64).val % 2 ^ 32 =
      ((sh.bv ||| (UScalar.cast .U64 gen).bv).toNat) % 2 ^ 32 := rfl
  rw [hLow, hsh_eq]
  have hMod : (((UScalar.cast .U64 set).bv <<< (32 : Nat)) |||
      (UScalar.cast .U64 gen).bv).toNat % 2 ^ 32 =
      ((UScalar.cast .U64 gen).bv).toNat % 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 32
    · simp only [hi, decide_true, Bool.true_and]
      have h64 : i < 64 := by omega
      change (((UScalar.cast .U64 set).bv <<< (32 : Nat)) |||
          (UScalar.cast .U64 gen).bv).getLsbD i = (UScalar.cast .U64 gen).bv.getLsbD i
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show ¬ (32 ≤ i) by omega]
    · simp [hi]
  rw [hMod]
  have hGenVal : ((UScalar.cast .U64 gen).bv).toNat = gen.val := hCastGen
  rw [hGenVal]
  exact Nat.mod_eq_of_lt gen.hBounds

/-- Distinct generations for the same socket set always produce distinct tags. -/
theorem tag_of_inj {set g₁ g₂ : U32} {t₁ t₂ : U64}
    (h₁ : sockets.tag_of set g₁ = ok t₁) (h₂ : sockets.tag_of set g₂ = ok t₂)
    (hne : g₁ ≠ g₂) : t₁ ≠ t₂ := by
  intro heq
  apply hne
  apply UScalar.eq_of_val_eq
  rw [← tag_of_mod_u32 set g₁ h₁, ← tag_of_mod_u32 set g₂ h₂, heq]

theorem tag_of_exists (set gen : U32) : ∃ t, sockets.tag_of set gen = ok t := by
  unfold sockets.tag_of; simp only [lift, Std.bind_ok]
  obtain ⟨sh, hsh, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (UScalar.cast .U64 set) 32#i32 (by scalar_tac) (by scalar_tac))
  rw [hsh, Std.bind_ok]; exact ⟨_, rfl⟩

/-- Any nonzero generation yields a nonzero handle tag. -/
theorem tag_of_ne_zero {set gen : U32} {tag : U64}
    (h : sockets.tag_of set gen = ok tag) (hgen : gen ≠ 0#u32) :
    tag ≠ 0#u64 := by
  intro hz
  apply hgen
  apply UScalar.eq_of_val_eq
  have hm := tag_of_mod_u32 set gen h
  rw [hz] at hm
  simpa using hm.symm

end StackGlue.Poll

import StorageLaws
import Library
import FictionetStack.Groups.sockets_udp_UdpSockets
import FictionetStack.Groups.sockets_Use
import FictionetStack.Groups.sockets_tag_of

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

/-- Slice `Usize` lookup equals underlying list lookup at `i.val`. -/
theorem slice_getElem?_eq_val {α : Type} (s : Slice α) (i : Usize) :
    s[i]? = s.val[i.val]? := rfl

/-- `List.set_opt` with `some x` equals `List.set`. -/
theorem list_set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih => cases i <;> simp [List.set_opt, ih]

theorem list_set_opt_none {α : Type} (l : List α) (k : Nat) :
    l.set_opt k none = l := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons hd tl ih => cases k <;> simp [List.set_opt, ih]

theorem slice_set_opt_none_getElem? {α : Type} (s : Slice α) (slot i : Usize) :
    (s.set_opt slot none)[i]? = s[i]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_none]

/-- Lookup at the written index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_self {α : Type} (s : Slice α) (i : Usize) (x : α)
    (hi : i.val < s.val.length) : (s.set_opt i (some x))[i]? = some x := by
  rw [slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_self hi

/-- Lookup at any distinct index of `Slice.set_opt s i (some x)`. -/
theorem slice_set_opt_some_getElem?_ne {α : Type} (s : Slice α) (i j : Usize) (x : α)
    (hne : i ≠ j) : (s.set_opt i (some x))[j]? = s[j]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, Slice.set_opt_val_eq, list_set_opt_some]
  exact List.getElem?_set_ne (fun h => hne (UScalar.eq_of_val_eq h))

/-- UDP layer `memory.Memory` projected from `sockets.UdpMemory`. -/
abbrev udpMemOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

/-- UDP socket-table `layer.Rows` projected from `sockets.UdpMemory`. -/
abbrev udpRowsOf {UM UE U P Rows Addr : Type} (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Number of `Use.Named` entries in a list of UDP entries. -/
def udpNamedCount : List sockets.UdpEntry → Nat
  | [] => 0
  | e :: rest => (match e.state with | .Named => 1 | _ => 0) + udpNamedCount rest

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

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Structural invariant of the public `UdpSockets` handle table:
row/entry length agreement, no `Use.Leaving` entries, valid nonzero tags on
named entries, zero tags and empty TX queues on free entries, and exact count
of named entries. -/
structure UdpSocketTableInv (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (us : UdpSocks) : Prop where
  count : ∃ n, (udpRowsOf udp).count us.udp.rows = ok n ∧
    ∃ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es ∧
      es.length = n.val ∧
      us.count.val = udpNamedCount es.val ∧
      ∀ (i : Usize) (e : sockets.UdpEntry), i.val < n.val → es[i]? = some e →
        e.state ≠ sockets.Use.Leaving ∧
        (e.state = sockets.Use.Named →
          e.generation ≠ 0#u32 ∧ sockets.tag_of us.set e.generation = ok e.tag ∧ e.tag ≠ 0#u64) ∧
        (e.state = sockets.Use.Free →
          e.tag = 0#u64 ∧
          ∀ sock, (udpRowsOf udp).row us.udp.rows i = ok (some sock) → sock.tx.len = 0#usize)

end StackGlue.Poll

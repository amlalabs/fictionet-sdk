import HuffmanProtoSpec

namespace Fictionet.Spec.Huffman.Satisfiable

theorem eos_length : (symBits eos).length = 30 := by decide +kernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem lower_ascii_extensions :
    ∀ cl ∈ codeTable.take 64, ∀ (k : Fin cl.2) (b : Bool),
      ∃ dl ∈ codeTable, k.val + 1 ≤ dl.2 ∧
        dl.1 >>> (dl.2 - k.val) = cl.1 >>> (cl.2 - k.val) ∧
        dl.1.testBit (dl.2 - 1 - k.val) = b := by
  decide +kernel

private theorem upper_ascii_extensions :
    ∀ cl ∈ (codeTable.drop 64).take 64, ∀ (k : Fin cl.2) (b : Bool),
      ∃ dl ∈ codeTable, k.val + 1 ≤ dl.2 ∧
        dl.1 >>> (dl.2 - k.val) = cl.1 >>> (cl.2 - k.val) ∧
        dl.1.testBit (dl.2 - 1 - k.val) = b := by
  decide +kernel

private theorem lower_extended_extensions :
    ∀ cl ∈ (codeTable.drop 128).take 64, ∀ (k : Fin cl.2) (b : Bool),
      ∃ dl ∈ codeTable, k.val + 1 ≤ dl.2 ∧
        dl.1 >>> (dl.2 - k.val) = cl.1 >>> (cl.2 - k.val) ∧
        dl.1.testBit (dl.2 - 1 - k.val) = b := by
  decide +kernel

private theorem upper_extended_extensions :
    ∀ cl ∈ codeTable.drop 192, ∀ (k : Fin cl.2) (b : Bool),
      ∃ dl ∈ codeTable, k.val + 1 ≤ dl.2 ∧
        dl.1 >>> (dl.2 - k.val) = cl.1 >>> (cl.2 - k.val) ∧
        dl.1.testBit (dl.2 - 1 - k.val) = b := by
  decide +kernel

theorem table_value_extensions :
    ∀ cl ∈ codeTable, ∀ (k : Fin cl.2) (b : Bool),
      ∃ dl ∈ codeTable, k.val + 1 ≤ dl.2 ∧
        dl.1 >>> (dl.2 - k.val) = cl.1 >>> (cl.2 - k.val) ∧
        dl.1.testBit (dl.2 - 1 - k.val) = b := by
  intro cl hcl k b
  have hparts : codeTable = codeTable.take 64 ++
      ((codeTable.drop 64).take 64 ++ ((codeTable.drop 128).take 64 ++ codeTable.drop 192)) := by
    decide +kernel
  rw [hparts] at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with h | h | h | h
  · exact lower_ascii_extensions cl h k b
  · exact upper_ascii_extensions cl h k b
  · exact lower_extended_extensions cl h k b
  · exact upper_extended_extensions cl h k b

theorem code_value_extensions :
    ∀ (s : Sym) (k : Fin (code s).2) (b : Bool),
      ∃ t : Sym, k.val + 1 ≤ (code t).2 ∧
        (code t).1 >>> ((code t).2 - k.val) = (code s).1 >>> ((code s).2 - k.val) ∧
        (code t).1.testBit ((code t).2 - 1 - k.val) = b := by
  intro s k b
  have hs : s.val < codeTable.length := by rw [codeTable_length]; exact s.isLt
  have hcode : code s = codeTable[s.val] := by
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
  have hmem : code s ∈ codeTable := by rw [hcode]; exact List.getElem_mem hs
  obtain ⟨dl, hdl, hlen, hpre, hbit⟩ := table_value_extensions (code s) hmem k b
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hdl
  have hi' : i < 257 := by simpa only [codeTable_length] using hi
  have ht : code (⟨i, hi'⟩ : Sym) = dl := by
    simp only [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact he
  refine ⟨⟨i, hi'⟩, ?_⟩
  rw [ht]
  exact ⟨hlen, hpre, hbit⟩

theorem proper_prefix_extensions :
    ∀ (s : Sym) (k : Fin (code s).2) (b : Bool),
      ∃ t : Sym, (symBits s).take k.val ++ [b] <+: symBits t := by
  intro s k b
  obtain ⟨t, hlen, hpre, hbit⟩ := code_value_extensions s k b
  have hslen : (symBits s).length = (code s).2 := length_bitsOf _ _
  have htlen : (symBits t).length = (code t).2 := length_bitsOf _ _
  have htake : ((symBits s).take k.val).length = k.val := by
    rw [List.length_take, hslen, Nat.min_eq_left (by omega)]
  refine ⟨t, List.prefix_iff_getElem.mpr ⟨?_, ?_⟩⟩
  · simp only [List.length_append, List.length_singleton, htake, htlen]
    exact hlen
  · intro i hi
    by_cases hik : i < k.val
    · rw [List.getElem_append_left (by omega), List.getElem_take]
      simp only [symBits, getElem_bitsOf]
      have he := congrArg (fun x : Nat => x.testBit (k.val - 1 - i)) hpre
      simp only [Nat.testBit_shiftRight] at he
      have hsi : (code s).2 - k.val + (k.val - 1 - i) = (code s).2 - 1 - i := by omega
      have hti : (code t).2 - k.val + (k.val - 1 - i) = (code t).2 - 1 - i := by omega
      simpa only [hsi, hti] using he.symm
    · have hik' : i = k.val := by
        simp only [List.length_append, List.length_singleton, htake] at hi
        omega
      subst i
      rw [List.getElem_append_right (by omega)]
      simp only [htake, Nat.sub_self, List.getElem_cons_zero]
      simpa only [symBits, getElem_bitsOf] using hbit.symm

theorem incomplete_extend {p : Bits} (hp : IncompleteCode p) (b : Bool) :
    ∃ s : Sym, p ++ [b] <+: symBits s := by
  obtain ⟨s, hs, hlen⟩ := hp
  have hlen' : p.length < (code s).2 := by
    simpa [symBits, length_bitsOf] using hlen
  obtain ⟨t, ht⟩ := proper_prefix_extensions s ⟨p.length, hlen'⟩ b
  rw [← List.prefix_iff_eq_take.mp hs] at ht
  exact ⟨t, ht⟩

theorem incomplete_nil : IncompleteCode [] :=
  ⟨eos, by simp, by rw [eos_length]; decide⟩

end Fictionet.Spec.Huffman.Satisfiable

import IpLayer.Inv.Reasm

/-! # The first fragment that covers a position

What `firstAt` finds, octets that stay in place (`HoldsFirst.same`) and what they are (`HoldsFirst.octets`), and what a
datagram of first octets is: the same after more fragments (`ReassemblesFirst.append`), one the rules allow
(`ReassemblesFirst.reassembles`), whose first 8 octets came in one fragment (`ReassemblesFirst.first_block`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

/-- The first fragment that covers a position is one of them, and covers it. -/
theorem firstAt_some {fragments : List Fragment} {pos : Nat} {f : Fragment} (first : firstAt fragments pos = some f) :
    f ∈ fragments ∧ f.start ≤ pos ∧ pos < f.finish :=
  ⟨List.mem_of_find?_eq_some first, of_decide_eq_true
    (List.find?_some (p := fun f : Fragment => decide (f.start ≤ pos ∧ pos < f.finish)) first)⟩

/-- Octets that stay hold what they held. -/
theorem HoldsFirst.same {old new : Slice U8} {base dataMax : Nat} {fragments : List Fragment}
    (held : HoldsFirst old base fragments) (fits : ∀ f ∈ fragments, f.finish ≤ dataMax)
    (stays : ∀ pos < dataMax, new.val[base + pos]? = old.val[base + pos]?) : HoldsFirst new base fragments := by
  intro pos f first
  obtain ⟨mem, _, below⟩ := firstAt_some first
  rw [stays pos (Nat.lt_of_lt_of_le below (fits f mem))]
  exact held pos f first

/-- Where the first octets are held, a datagram of them is read. -/
theorem HoldsFirst.octets {bs : Slice U8} {base n : Nat} {fragments : List Fragment} {output : List UInt8}
    (held : HoldsFirst bs base fragments) (whole : ReassemblesFirst fragments n output) :
    wire ((bs.val.drop base).take n) = output := by
  refine List.ext_getElem? fun pos => ?_
  by_cases inside : pos < n
  · have there : pos < output.length := by rw [whole.1]; exact inside
    obtain ⟨f, first, octet⟩ := whole.2 pos _ (List.getElem?_eq_getElem there)
    obtain ⟨u, at_, same⟩ := held pos f first
    rw [List.getElem?_eq_getElem there, wire, List.getElem?_map, List.getElem?_take_of_lt inside, List.getElem?_drop, at_]
    exact same.symm.trans octet
  · rw [List.getElem?_eq_none (by rw [wire_length, List.length_take]; omega),
      List.getElem?_eq_none (by rw [whole.1]; omega)]

/-- Fragments that come later change no octet of a datagram of first octets. -/
theorem ReassemblesFirst.append {fragments : List Fragment} {n : Nat} {output : List UInt8}
    (whole : ReassemblesFirst fragments n output) (more : List Fragment) :
    ReassemblesFirst (fragments ++ more) n output :=
  ⟨whole.1, fun pos byte held =>
    let ⟨f, first, octet⟩ := whole.2 pos byte held
    ⟨f, by rw [firstAt, List.find?_append, show fragments.find? _ = some f from first, Option.some_or], octet⟩⟩

/-- The rules take each octet from any fragment that covers it (RFC 791 3.2). -/
theorem ReassemblesFirst.reassembles {fragments : List Fragment} {n : Nat} {output : List UInt8}
    (whole : ReassemblesFirst fragments n output) : Reassembles fragments n output :=
  ⟨whole.1, fun pos byte held =>
    let ⟨f, first, octet⟩ := whole.2 pos byte held
    ⟨f, List.mem_of_find?_eq_some first, octet⟩⟩

/-- The first 8 octets of a datagram put together, which hold the identifier and the sequence number of an Echo,
came in one fragment, however often fragments at offset 0 came: data is cut "on 8 octet boundaries" (RFC 791 3.2). -/
theorem ReassemblesFirst.first_block {fragments : List Fragment} {n : Nat} {output : List UInt8}
    (whole : ReassemblesFirst fragments n output) (long : 8 ≤ n)
    (cut : ∀ f ∈ fragments, Aligned f ∧ f.start % 8 = 0 ∧ (f.more = false → f.finish = n)) :
    ∃ f ∈ fragments, f.start = 0 ∧ output.take 8 = f.bytes.take 8 := by
  have same : ∀ i < 8, firstAt fragments i = firstAt fragments 0 := fun i small => by
    refine List.find?_congr fun f mem => decide_eq_decide.mpr ?_
    obtain ⟨aligned, start, ends⟩ := cut f mem
    unfold Fragment.finish at ends ⊢
    cases more : f.more with
    | true => have : f.bytes.length % 8 = 0 := aligned more; omega
    | false => have := ends more; omega
  have octet : ∀ i < 8, ∃ f byte, output[i]? = some byte ∧ firstAt fragments 0 = some f ∧ f.byteAt i = some byte :=
    fun i small => by
      have inside : i < output.length := by rw [whole.1]; omega
      obtain ⟨f, first, holds⟩ := whole.2 i _ (List.getElem?_eq_getElem inside)
      exact ⟨f, _, List.getElem?_eq_getElem inside, (same i small).symm.trans first, holds⟩
  obtain ⟨f, _, _, first, _⟩ := octet 0 (by omega)
  obtain ⟨mem, start, _⟩ := firstAt_some first
  refine ⟨f, mem, by omega, List.ext_getElem? fun i => ?_⟩
  by_cases small : i < 8
  swap
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [List.getElem?_take_of_lt small, List.getElem?_take_of_lt small]
  obtain ⟨f', byte, holds, first', reads⟩ := octet i small
  cases first.symm.trans first'
  rw [holds, ← reads, Fragment.byteAt, ite_eq_left (by omega), Nat.le_zero.mp start, Nat.sub_zero]

end IpLayerReassemble

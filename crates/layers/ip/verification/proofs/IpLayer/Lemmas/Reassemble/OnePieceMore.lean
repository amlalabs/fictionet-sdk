import IpLayer.Lemmas.Reassemble.HoldsFirst

/-! # A reassembly with one more fragment

For `r`, which is `q` with the fragment `g`: `piece_last` (the fragment its end comes from),
`piece_blocks` (the slot's marked blocks), `piece_data` (its octets, each of the first fragment) and `piece_first` (its
first octets, when `g` is the first fragment at offset zero). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {q r : FictionetSpec.Ip.Host.Reassembly} {g : Fragment}

/-- The end of `r` is the end of one of its last fragments, if that was so for `q`. -/
theorem piece_last (witness : ∀ n, q.last = some n → ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n)
    (frags : r.fragments = q.fragments ++ [g])
    (last : r.last = if g.more then q.last else some g.finish) :
    ∀ n, r.last = some n → ∃ f ∈ r.fragments, f.more = false ∧ f.finish = n := by
  intro n hn
  rw [frags]
  cases hgm : g.more with
  | true =>
    simp only [last, hgm, ↓reduceIte] at hn
    obtain ⟨f0, hf0, hfm, hff⟩ := witness n hn
    exact ⟨f0, List.mem_append_left _ hf0, hfm, hff⟩
  | false =>
    simp only [last, hgm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
    exact ⟨g, List.mem_append_right _ List.mem_cons_self, hgm, hn⟩

/-- With the blocks of `g` marked, a block is marked exactly when a fragment of `r` covers it. -/
theorem piece_blocks {dataMax i start finish : Nat} {old new : Slice U8}
    (frags : r.fragments = q.fragments ++ [g]) (hg_start : g.start = start)
    (hg_finish : g.finish = finish)
    (held : ∀ b < dataMax / 8, old.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
      ∃ f ∈ q.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (blocks : ∀ b < dataMax / 8, new.val[slotBlocksOff dataMax i + b]? =
      if start < finish ∧ start / 8 ≤ b ∧ b < ceilDiv8 finish then some 1#u8
      else old.val[slotBlocksOff dataMax i + b]?) :
    ∀ b < dataMax / 8, new.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
      ∃ f ∈ r.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish := by
  subst hg_start hg_finish
  intro b hb
  rw [blocks b hb, frags]
  split
  · rename_i hit
    exact iff_of_true rfl ⟨g, List.mem_append_right _ List.mem_cons_self, hit⟩
  · rename_i hit
    rw [held b hb]
    constructor
    · rintro ⟨f, mem, covers⟩; exact ⟨f, List.mem_append_left _ mem, covers⟩
    · rintro ⟨f, mem, covers⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨f, mem, covers⟩
      · cases List.mem_singleton.mp mem; exact absurd covers hit

/-- With the octets of `g` written only where no fragment of `q` is, each octet is still that of the first
fragment that covers it. -/
theorem piece_data {base dataMax start finish : Nat} {writes : Bool} {old new data : Slice U8}
    (held : HoldsFirst old base q.fragments) (frags : r.fragments = q.fragments ++ [g])
    (hg_start : g.start = start) (hg_finish : g.finish = finish) (hg_bytes : g.bytes = wire data.val)
    (fits : ∀ f ∈ r.fragments, f.finish ≤ dataMax)
    (covered : ∀ pos, start ≤ pos → pos < finish →
      (writes = false ↔ ∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish))
    (octets : ∀ pos < dataMax, new.val[base + pos]? =
      if writes = true ∧ start ≤ pos ∧ pos < finish then data.val[pos - start]? else old.val[base + pos]?) :
    HoldsFirst new base r.fragments := by
  subst hg_start hg_finish
  intro pos f first
  obtain ⟨mem, low, high⟩ := firstAt_some first
  rw [octets pos (Nat.lt_of_lt_of_le high (fits f mem))]
  rw [frags, firstAt, List.find?_append] at first
  cases before : q.fragments.find? (fun f => decide (f.start ≤ pos ∧ pos < f.finish)) with
  | some f₀ =>
    rw [before] at first
    cases first
    rw [ite_eq_right fun wrote => by
      rw [(covered pos wrote.2.1 wrote.2.2).2 ⟨f, (firstAt_some before)⟩] at wrote; cases wrote.1]
    exact held pos f before
  | none =>
    rw [before, Option.none_or] at first
    obtain rfl := List.mem_singleton.mp (List.mem_of_find?_eq_some first)
    have wrote : writes = true := by
      by_contra no
      obtain ⟨f₀, mem₀, covers⟩ := (covered pos low high).1 (Bool.eq_false_iff.mpr no)
      exact List.find?_eq_none.mp before f₀ mem₀ (decide_eq_true covers)
    have inside : pos - f.start < data.val.length := by
      have := congrArg List.length hg_bytes
      rw [wire_length] at this; unfold Fragment.finish at high; omega
    rw [ite_eq_left ⟨wrote, low, high⟩, List.getElem?_eq_getElem inside]
    refine ⟨_, rfl, ?_⟩
    unfold Fragment.byteAt
    rw [ite_eq_left low, hg_bytes, wire, List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some]

/-- The data of `g`, the first fragment at offset zero, is where the datagram of `r` starts: a fragment that covers none
of it, or all, covers none, for no other holds the first octet. -/
theorem piece_first {finish : Nat} {writes : Bool} {data : Slice U8} (headless : ∀ f ∈ q.fragments, f.start ≠ 0)
    (frags : r.fragments = q.fragments ++ [g]) (hg_start : g.start = 0) (hg_finish : g.finish = finish)
    (hg_bytes : g.bytes = wire data.val)
    (covered : ∀ pos, 0 ≤ pos → pos < finish →
      (writes = false ↔ ∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish)) :
    ReassemblesFirst r.fragments data.length (wire data.val) := by
  subst hg_finish
  have length : g.finish = data.length := by
    unfold Fragment.finish; rw [hg_start, hg_bytes, wire_length, Nat.zero_add]
  refine ⟨wire_length _, fun pos byte held => ?_⟩
  have inside : pos < g.finish := by
    have := (List.getElem?_eq_some_iff.mp held).1
    rw [wire_length] at this
    rw [length]; exact this
  have wrote : writes ≠ false := fun no =>
    let ⟨f, mem, low, _⟩ := (covered 0 (Nat.le_refl 0) (by omega)).1 no
    headless f mem (Nat.le_zero.mp low)
  have alone : firstAt q.fragments pos = none := List.find?_eq_none.mpr fun f mem covers =>
    wrote ((covered pos (Nat.zero_le _) inside).2 ⟨f, mem, of_decide_eq_true covers⟩)
  refine ⟨g, ?_, by rw [Fragment.byteAt, ite_eq_left (by omega), hg_start, Nat.sub_zero, hg_bytes]; exact held⟩
  rw [frags, firstAt, List.find?_append, show q.fragments.find? _ = none from alone, Option.none_or]
  exact List.find?_cons_of_pos (decide_eq_true ⟨by omega, inside⟩)

end IpLayerReassemble

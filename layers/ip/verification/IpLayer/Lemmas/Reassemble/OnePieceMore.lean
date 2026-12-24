import IpLayer.Inv.Reasm

/-! # A reassembly with one more fragment

For `r`, which is `q` with the fragment `g`: `piece_last` (the fragment its end comes from) and
`piece_blocks` (the slot's marked blocks). -/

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

end IpLayerReassemble

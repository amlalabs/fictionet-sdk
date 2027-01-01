import LinkLayer.Lemmas.Arp.Lookup
import LinkLayer.Top.Learn

/-! # A send goes to the pair just taught

An address whose link address the link did not know, with a place in the table: after `learn` the link
answers the pair for it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `learn` does for an address not known at `t` that the table has a place for. `keeps` and `late` say
that a pair taught at `t` has time left. -/
theorem LinkCalled.now_known {config : memory.Config} {defers : Prop} {s s' : lm.State} {t : U64} {address : U32}
    {mac : Std.Array U8 6#usize} {merged : Bool} (called : LinkCalled config defers s)
    (ran : Link.learn lm.mem s address mac t .Yes .Told = ok (merged, s'))
    (one : ¬ LinkLearn.Group s address) (unknown : Link.lookup lm.mem s address t = ok none)
    (place : ∃ row ∈ LinkLearn.rows s, (row.kept ≠ .Empty ∧ row.address = address) ∨ row.kept = .Empty ∧ row.until.val = 0)
    (keeps : 0 < s.keep_ms.val) (late : t.val < U64.max) :
    Link.lookup lm.mem s' address t = ok (some mac) := by
  obtain ⟨_, _, returned, learned⟩ := called.learned t address mac
  cases Library.ok_inj (returned.symm.trans ran)
  rw [Machines.callNow_of_lt late] at learned
  have dead : ∀ n ∈ LinkLearn.rows s, n.address = address → ¬ LinkLearn.Live n t := by
    intro n member named live
    obtain ⟨found, read, all⟩ := LinkLayerArp.lookup_table called.ready.2.1 address t
    cases Library.ok_inj (read.symm.trans unknown)
    exact nomatch (all n.link).mpr ⟨n, member, named, live, rfl⟩
  obtain ⟨found, read, all⟩ := learned.read address
  have shown : ∀ {after : List Neighbour} {i old asked origin}, i < after.length →
      LinkLearn.rows s' = after.set i (LinkLearn.taught s old address mac t asked origin) →
      Link.lookup lm.mem s' address t = ok (some mac) := by
    intro after i old asked origin inside rows
    refine read.trans (congrArg ok ((all mac).mpr ⟨_, by rw [rows]; exact List.mem_set inside _, rfl, ⟨rfl, ?_⟩, rfl⟩))
    show t.val < (core.num.U64.saturating_add t s.keep_ms).val
    rw [Library.u64_saturating_add_val]
    omega
  have table := learned.table
  generalize rows : LinkLearn.rows s' = after at table
  cases table with
  | group group => exact absurd group one
  | locked _ at_ named live => exact absurd live (dead _ (List.mem_of_getElem? at_) named)
  | merged _ at_ named live => exact absurd live (dead _ (List.mem_of_getElem? at_) named)
  | renewed _ at_ => exact shown (by simpa using (List.getElem?_eq_some_iff.mp at_).1) rows
  | added _ _ at_ => exact shown (by simpa using (List.getElem?_eq_some_iff.mp at_).1) rows
  | full _ new none_ =>
    obtain ⟨row, member, ⟨used, named⟩ | ⟨free, _⟩⟩ := place
    · exact absurd named (new row member used)
    · exact absurd (.inl (.inl free)) (none_ row member).1

#print axioms LinkCalled.now_known

end LinkLayerTop

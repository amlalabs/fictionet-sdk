import FictionetStack
import IpLayer.Top.Given.Same

/-! # Two addressings compared

`==` on `Addressing` returns, and says whether the two are the same. `!=` says the opposite. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem addressing_same (a b : iface.Addressing) :
    ∃ same, iface.Addressing.Insts.CoreCmpPartialEqAddressing.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨v4, n4, v6, n6, routing⟩ := a
  obtain ⟨w4, m4, w6, m6, routing'⟩ := b
  obtain ⟨fours, compares4, same4⟩ := IpGiven.cidrs4_same v4 w4
  obtain ⟨sixes, compares6, same6⟩ := IpGiven.cidrs6_same v6 w6
  obtain ⟨routed, compares, sameRouting⟩ := IpGiven.routing_same routing routing'
  simp only [iface.Addressing.Insts.CoreCmpPartialEqAddressing.eq, compares4, compares6, compares, Std.bind_ok,
    iface.Addressing.mk.injEq, ← same4, ← same6, ← sameRouting]
  repeat' split
  all_goals simp_all

theorem addressing_other (a b : iface.Addressing) :
    ∃ other, core.cmp.PartialEq.ne.trait_default iface.Addressing.Insts.CoreCmpPartialEqAddressing a b = ok other ∧
      (other = false ↔ a = b) := by
  obtain ⟨same, compares, iff⟩ := addressing_same a b
  refine ⟨!same, ?_, by simp [iff]⟩
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, compares]

end StackEffect

import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Observers

/-! # The path rule after a size-refusal path reduction

`IcmpPathMtuOk` reads, for each ICMP entry, the entry right after it, and for each
reduction the entry right before it. A size refusal's reduction stands right after
the refusal of its size, so the rule carries over.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem icmpPathMtuOk_snoc_size {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (t limit : Nat) (before : IcmpPathMtuOk cfg a tr)
    (refused : tr.getLast? = some (.sizeRefusal t limit)) :
    IcmpPathMtuOk cfg a (tr ++ [Entry.wire (.pathMtuReduced t limit)]) := by
  refine ⟨fun i ti e hi => ?_, fun i ti n reduced => ?_⟩
  · have hilt : i < tr.length := by
      by_contra outside
      have bound := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_append, List.length_singleton] at bound
      obtain rfl : i = tr.length := by omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hi
      cases hi
    rw [getElem?_snoc_lt hilt] at hi
    have next : i + 1 < tr.length := by
      by_contra last
      have hlast : i + 1 = tr.length := by omega
      rw [List.getLast?_eq_getElem?, ← hlast, Nat.add_sub_cancel, hi] at refused
      cases refused
    have hnext : (tr ++ [Entry.wire (.pathMtuReduced t limit)])[i + 1]? = tr[i + 1]? :=
      getElem?_snoc_lt next
    have htake : (tr ++ [Entry.wire (.pathMtuReduced t limit)]).take i = tr.take i :=
      take_snoc_le tr _ (by omega)
    have old := before.1 i ti e hi
    dsimp only at old ⊢
    rw [htake, hnext]
    exact old
  · by_cases old : i < tr.length
    · rw [getElem?_snoc_lt old] at reduced
      obtain ⟨j, rfl, cause⟩ := before.2 i ti n reduced
      exact ⟨j, rfl, by rwa [getElem?_snoc_lt (by omega)]⟩
    · obtain rfl : i = tr.length := by
        have := (List.getElem?_eq_some_iff.mp reduced).1
        simp at this
        omega
      obtain ⟨rfl, rfl⟩ : ti = t ∧ n = limit := by simpa [eq_comm] using reduced
      have bound : 0 < tr.length := List.length_pos_iff.mpr fun empty => by simp [empty] at refused
      rw [List.getLast?_eq_getElem?] at refused
      exact ⟨tr.length - 1, by omega, .inr (by rwa [getElem?_snoc_lt (by omega)])⟩

end TcpLayerSizeRefusal

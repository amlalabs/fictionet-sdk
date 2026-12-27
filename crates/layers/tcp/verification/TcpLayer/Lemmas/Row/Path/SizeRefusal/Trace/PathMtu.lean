import TcpLayer.Lemmas.Row.Path.SizeRefusal.Trace.Observers

/-! # The ICMP path-feedback rule after a size-refusal path reduction

`IcmpPathMtuOk` reads, for each ICMP entry, the entry right after it. A size
refusal's `.pathMtuReduced` follows no ICMP entry when the connection's log does
not end in one, so the rule carries over.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem icmpPathMtuOk_snoc_size {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (t limit : Nat) (before : IcmpPathMtuOk cfg a tr)
    (notAfterIcmp : ∀ t' (ie : IcmpError M), tr.getLast? ≠ some (.icmp t' ie)) :
    IcmpPathMtuOk cfg a (tr ++ [Entry.wire (.pathMtuReduced t limit)]) := by
  intro i ti e hi
  have hilt : i < tr.length := by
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
    apply notAfterIcmp ti e
    rw [List.getLast?_eq_getElem?, ← hlast, Nat.add_sub_cancel]
    exact hi
  have hnext : (tr ++ [Entry.wire (.pathMtuReduced t limit)])[i + 1]? = tr[i + 1]? :=
    getElem?_snoc_lt next
  have htake : (tr ++ [Entry.wire (.pathMtuReduced t limit)]).take i = tr.take i :=
    take_snoc_le tr _ (by omega)
  have old := before i ti e hi
  dsimp only at old ⊢
  rw [htake, hnext]
  exact old

end TcpLayerSizeRefusal

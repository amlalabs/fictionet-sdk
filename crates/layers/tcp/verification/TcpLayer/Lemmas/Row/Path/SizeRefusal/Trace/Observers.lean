import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers

/-! # Trace observers after a lone size-refusal path reduction

A size refusal that lowers the path limit appends `.wire (.pathMtuReduced t limit)`
to the connection's log, with no ICMP entry before it. The entry is not a
reaction, so it ends any reaction burst before it; its projection is the
reduction event itself.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem proj_snoc_size {M : Type} (tr : List (Entry M)) (t limit : Nat) :
    proj (tr ++ [Entry.wire (.pathMtuReduced t limit)]) = proj tr ++ [.pathMtuReduced t limit] := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

theorem reactionEnd_snoc_size {M : Type} (tr : List (Entry M)) (t limit : Nat)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.wire (.pathMtuReduced t limit)]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega : j + 1 ≤ tr.length)]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.wire (.pathMtuReduced t limit)) rfl]

theorem rtoAtReaction_snoc_size {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t limit : Nat) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.wire (.pathMtuReduced t limit)]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_size tr t limit hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

theorem maxSmssInRange_snoc_size {M : Type} (tr : List (Entry M)) (t limit : Nat)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [Entry.wire (.pathMtuReduced t limit)]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    TcpLayerTopHandshakeArriveIcmp.icmpRangeFilterSnoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

end TcpLayerSizeRefusal

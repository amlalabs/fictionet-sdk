import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Observers

/-! # Trace observers after IP's size refusal

A size refusal whose limit lowers the connection's path limit logs IP's
refusal, `.sizeRefusal t limit`, before the reduction. The entry is an input
with no protocol event, no reaction, no user call, no received segment and no
congestion record, so every reading of the log before it stays as it was.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeArriveIcmp (icmpRangeFilterSnoc)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem proj_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat) :
    proj (tr ++ [Entry.sizeRefusal t limit]) = proj tr := by
  unfold proj; simp [List.filterMap_append, Entry.event?]

theorem reactionEnd_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.sizeRefusal t limit]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega : j + 1 ≤ tr.length)]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.sizeRefusal t limit) rfl]

theorem rtoAtReaction_snoc_input {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t limit : Nat) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.sizeRefusal t limit]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_input tr t limit hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

theorem maxSmssInRange_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [Entry.sizeRefusal t limit]) lo hi = maxSmssInRange tr lo hi := by
  unfold maxSmssInRange
  simp only [List.length_append, List.length_singleton]
  have hfilt :
      (List.range (tr.length + 1)).filter (fun k => decide (lo < k ∧ k ≤ hi)) =
        (List.range tr.length).filter (fun k => decide (lo < k ∧ k ≤ hi)) :=
    icmpRangeFilterSnoc (by simp; omega)
  rw [hfilt]
  congr 1
  apply List.filterMap_congr
  intro k hk
  have hmem := List.mem_filter.mp hk
  have hklt : k < tr.length := List.mem_range.mp hmem.1
  rw [getElem?_snoc_lt hklt]

theorem lastCall_snoc_input {M α : Type} (tr : List (Entry M)) (t limit : Nat)
    (f : UserCall → Option α) :
    lastCall (tr ++ [.sizeRefusal t limit]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  simp

theorem returnRoutes_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat) :
    returnRoutes (tr ++ [.sizeRefusal t limit]) = returnRoutes tr := by
  unfold returnRoutes
  simp [List.filterMap_append]

theorem userRoute_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat) :
    userRoute (tr ++ [.sizeRefusal t limit]) = userRoute tr := by
  unfold userRoute
  rw [lastCall_snoc_input]

theorem routeOptionFloor_snoc_input {M : Type} (net : Network) (tr : List (Entry M))
    (t limit : Nat) :
    routeOptionFloor net (tr ++ [.sizeRefusal t limit]) = routeOptionFloor net tr := by
  unfold routeOptionFloor
  rw [userRoute_snoc_input, lastCall_snoc_input, returnRoutes_snoc_input]

theorem congestionNow_snoc_input {M : Type} (tr : List (Entry M)) (t limit : Nat) :
    congestionNow (tr ++ [.sizeRefusal t limit]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append, List.filterMap_append]
  simp

/-- The ICMP path-feedback rule reads, for each ICMP entry, the entry right
after it; IP's size refusal is neither an ICMP entry nor a reduction. -/
theorem icmpPathMtuOk_snoc_input {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (t limit : Nat) (before : IcmpPathMtuOk cfg a tr) :
    IcmpPathMtuOk cfg a (tr ++ [Entry.sizeRefusal t limit]) :=
  before.append_neutral [Entry.sizeRefusal t limit]
    (fun i t' e found => by
      cases i with
      | zero => cases found
      | succ i => cases found)
    (fun i t' n found => by
      cases i with
      | zero => cases found
      | succ i => cases found)

end TcpLayerSizeRefusal

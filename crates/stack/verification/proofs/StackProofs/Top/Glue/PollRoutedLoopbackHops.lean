import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec
import StackProofs.Top.Glue.PollConfiguredPublicApplications

/-! # Routed bare-IP loopback: the example rows under the next-hop rule

The ordered route match and the next-hop selection rule evaluated on the
example rows of `PollPublicRoutedNonemptyExampleSetup`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The host configuration the routed configure installs. No next hop reads its key. -/
def routedHopConfig : Config := { initStackIpConfig 1500#usize true (Array.repeat 32#usize 0#u8) with gateway4 := routedDefault4 }

theorem routed_not_direct (c : Config) (dst : U32) (which : dst = routedPeer4 ∨ dst = routedOffTable4) :
    direct4 (hostOf c [bareIpLoopbackCidr] ⟨[], []⟩ [] [])
      (natBytes 4 bareIpLoopbackCidr.address.val) (natBytes 4 dst.val) = false := by
  rcases which with rfl | rfl <;>
  · unfold direct4 connected4 sameNet4 broadcastTo4 hostOf RfcFormIpReading.ipHostOf
    dsimp only [bareIpLoopbackCidr, routedPeer4, routedOffTable4]
    decide

theorem routed_static_hop (g : U32)
    (which : g = routedHopWide ∨ g = routedHopNarrow ∨ g = routedHopTwin) :
    hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some g) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some g := by
  unfold hop4WithStatic
  rw [routed_not_direct _ _ (Or.inl rfl)]
  rcases which with rfl | rfl | rfl <;> decide

theorem routed_default_hop :
    hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none none bareIpLoopbackCidr.address
      routedOffTable4 0#u8 = some routedDefault4 := by
  unfold hop4WithStatic
  rw [routed_not_direct _ _ (Or.inr rfl)]
  decide

theorem routed_row_matches (row : routes.Route4) (now : Nat) (early : now < 18446744073709551615)
    (which : row = routedRowWide ∨ row = routedRowNarrow ∨ row = routedRowTwin) :
    routeMatches4 now routedPeer4.bv (toSpecRoute4 row) := by
  rcases which with rfl | rfl | rfl <;>
  · refine ⟨early, ?_, ?_, ?_⟩
    · simp [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin]
    · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedHopWide, routedHopNarrow,
        routedHopTwin]
      decide
    · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedPrefix4, routedPeer4]
      decide

/-- None of the installed rows is a default route. -/
theorem routed_rows_longer {r0 r1 : routes.Route4}
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin) :
    ∀ row ∈ [r0, r1], row.prefix_len ≠ 0#u8 := by
  rcases which0 with rfl | rfl | rfl <;> rcases which1 with rfl | rfl | rfl <;>
    simp [routedRowWide, routedRowNarrow, routedRowTwin]

theorem routed_off_table (r0 r1 : routes.Route4) (now : Nat)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin) :
    OrderedRoute4Match [r0, r1] routedOffTable4.bv now none := by
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have which : r = routedRowWide ∨ r = routedRowNarrow ∨ r = routedRowTwin := by
    rcases member with rfl | rfl
    · exact which0
    · exact which1
  intro matched
  have masked := matched.2.2.2
  revert masked
  rcases which with rfl | rfl | rfl <;>
  · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedPrefix4, routedOffTable4]
    decide

/-- `[/24 via .1, /25 via .2]`: the later, longer row wins. -/
theorem routed_overlap_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowWide, routedRowNarrow] routedPeer4.bv now (some routedHopNarrow) := by
  refine ⟨1, routedRowNarrow, ⟨by simp, rfl, routed_row_matches _ now early (Or.inr (Or.inl rfl)), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide, routedRowNarrow]
    | 1 => simp [routedRowNarrow]
    | n + 2 => simp at bound
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide, routedRowNarrow]

/-- `[/24 via .1, /24 via .3]`: equal prefixes, the earlier row wins. -/
theorem routed_tie_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowWide, routedRowTwin] routedPeer4.bv now (some routedHopWide) := by
  refine ⟨0, routedRowWide, ⟨by simp, rfl, routed_row_matches _ now early (Or.inl rfl), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide]
    | 1 => simp [routedRowWide, routedRowTwin]
    | n + 2 => simp at bound
  · intro j bound
    omega

/-- `[/24 via .3, /24 via .1]`: the same tie reversed, the earlier row wins. -/
theorem routed_tie_reversed_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowTwin, routedRowWide] routedPeer4.bv now (some routedHopTwin) := by
  refine ⟨0, routedRowTwin, ⟨by simp, rfl, routed_row_matches _ now early (Or.inr (Or.inr rfl)), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowTwin]
    | 1 => simp [routedRowWide, routedRowTwin]
    | n + 2 => simp at bound
  · intro j bound
    omega

end Hops

end StackGlue.Poll

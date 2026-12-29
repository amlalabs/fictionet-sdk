import LinkLayer.Top.Deps.CallFinish

/-! # Clock advancement on Ethernet with IPv6 (`TopRel`): `Link::advance`

The fused stack moves the link's clock with `Link::advance` alone
(`Stack::new`, `advance_link_now`, `advance_link_needs_drain`), not through a
`Takes`, `Layer` or API call. `advance` changes nothing but the clock, and
the link relation ties the clock to the log (`StateInv.clock_eq`), so the
call keeps `TopRel` with the log grown by the time passing (`Ev.tick`, none
if the clock does not move) at the call's clock, nothing crossed, and the log
as finishable as before. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

open LinkLayerTop

/-- **`TopRel`.** `Link::advance` keeps the relation: the log grows by
events at the call's clock that take nothing, and stays as finishable. -/
theorem advance_keeps_top {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (now : U64) (hrel : TopRel c s l h) :
    ∃ es, TopRel c (LinkEffect.advancedLink s now) (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, rel⟩ := hrel
  have clock := advance_now_val s now
  obtain ⟨q1, _, start⟩ := call_start rel.inv (clock ▸ le_max_left _ _)
  obtain ⟨es, _, post⟩ := finish_call rel start clock (xs := []) (.nil rfl) rfl rfl .nil .nil (by simp) start.inv
    (solicitAtInv_tick rel.solicit_at _) (rel.cap_fresh.1.frame rfl rfl le_rfl) id
  exact ⟨es, by rw [← List.append_nil h]; exact post.rel, post.at_time, post.on_time⟩

end LinkDriven

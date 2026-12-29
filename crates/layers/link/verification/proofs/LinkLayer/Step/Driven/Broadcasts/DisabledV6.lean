import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Step.DisabledV6Eth
import LinkLayer.Step.Driven.Broadcasts.Native

/-! # Configuration bridge on Ethernet with IPv6 disabled (`DisabledV6EthRel`): `Link::set_ipv4_broadcasts`

As for `TopRel`: from a link only configured so far, the call moves the
relation to the spec at the configuration with the broadcasts set, the log
and what crossed unchanged. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`set_ipv4_broadcasts`, `DisabledV6EthRel`.** -/
theorem set_broadcasts_keeps_disabled_v6 {c : _root_.Link.Calls.Config} {s s' : lm.State}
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
    (bs : Slice U32) (rel : DisabledV6EthRel c s l h) (calls : CallsOnly h)
    (unused : s.neighbours_used = 0#usize)
    (run : Link.set_ipv4_broadcasts lm.mem s bs = ok s') :
    DisabledV6EthRel (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4))
      s' l h := by
  obtain ⟨q, hrun, hkept, inv⟩ := rel
  have quiet := quiet_of_callsOnly hkept calls
  have agree := LinkLayerReceive.set_ipv4_broadcasts_agrees s s' (shadowCfg c).station bs run
  obtain ⟨places, len, due, -, rfl⟩ := set_broadcasts_unused lm.mem s s' bs unused run
  have empty : ∀ n ∈ s.neighbours.val, n.kept = .Empty := by
    intro n hn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
    have hlt : j < s.neighbours.val.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact this
    exact (inv.shadow.nb_used_bound.2 j
      (by show s.neighbours_used.val ≤ j; rw [unused]; exact Nat.zero_le _) hlt n hj).1
  refine ⟨q, runs_withBroadcasts _ quiet hrun, kept_withBroadcasts _ quiet hkept, ?_⟩
  exact { inv with
    nd_empty := { inv.nd_empty with }
    shadow := { inv.shadow with
      station_broadcasts := agree
      notice_places := ⟨inv.shadow.notice_places.most, inv.shadow.notice_places.room.same rfl rfl⟩
      arp_due_bound := fun _ n hn unresolved => by
        rw [empty n hn] at unresolved
        cases unresolved } }

end LinkDriven

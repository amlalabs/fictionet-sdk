import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Step.Driven.Broadcasts.Native
import LinkLayer.Top.Deps.Clock

/-! # Configuration bridge on Ethernet with IPv6 (`TopRel`): `Link::set_ipv4_broadcasts`

The link spec reads the directed broadcasts from its configuration, so the
call cannot keep `TopRel c`: after it the link sends to a directed broadcast
at the broadcast address with no ARP, which the spec at `c` (no such
broadcast) does not allow (`crates/layers/link/tests/driven_bridges.rs`,
`set_ipv4_broadcasts_changes_what_the_link_sends`). It moves the link to
`TopRel` at `c` with the broadcasts set (`withBroadcasts`), the log and what
crossed unchanged, when the link was only configured so far: only API calls
crossed (`CallsOnly`) and no IPv4 neighbour row is in use. That is the
link inside `Stack::configure` at the start (`Stack::new`, then `configure`):
`Link::new`, `advance`, `address4` and `request`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`set_ipv4_broadcasts`, `TopRel`.** -/
theorem set_broadcasts_keeps_top {c : _root_.Link.Calls.Config} {s s' : lm.State}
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
    (bs : Slice U32) (rel : TopRel c s l h) (calls : CallsOnly h)
    (unused : s.neighbours_used = 0#usize)
    (run : Link.set_ipv4_broadcasts lm.mem s bs = ok s') :
    TopRel (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)) s' l h := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := rel
  rw [linkReading_eq_core] at hkept
  have quiet := quiet_of_callsOnly hkept calls
  have agree := LinkLayerReceive.set_ipv4_broadcasts_agrees s s' c.station bs run
  obtain ⟨places, len, due, -, rfl⟩ := set_broadcasts_unused lm.mem s s' bs unused run
  have empty : ∀ n ∈ s.neighbours.val, n.kept = .Empty := by
    intro n hn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
    have hlt : j < s.neighbours.val.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      exact this
    exact (inv.nb_used_bound.2 j (by rw [unused]; exact Nat.zero_le _) hlt n hj).1
  have kept' := kept_withBroadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)
    quiet hkept
  rw [← linkReading_eq_core] at kept'
  refine ⟨q, runs_withBroadcasts _ quiet hrun, kept', ?_, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩
  exact { inv with
    station_broadcasts := agree
    notice_places := ⟨inv.notice_places.most, inv.notice_places.room.same rfl⟩
    arp_due_bound := fun _ n hn unresolved => by
      rw [empty n hn] at unresolved
      cases unresolved }

end LinkDriven

import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Step.Driven.Broadcasts.Native
import LinkLayer.Top.Broadcasts.Idle

/-! # Configuration bridge on a bare IP medium (`BareIpRel`): `Link::set_ipv4_broadcasts`

As for `TopRel`: from a link only configured so far, the call moves the
relation to the spec at the configuration with the broadcasts set, the log
and what crossed unchanged. On a bare IP medium the broadcasts change no
answer; the ARP timer stays unset. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **`set_ipv4_broadcasts`, `BareIpRel`.** -/
theorem set_broadcasts_keeps_bare {c : _root_.Link.Calls.Config} {s s' : lm.State}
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
    (bs : Slice U32) (rel : BareIpRel c s l h) (calls : CallsOnly h)
    (unused : s.neighbours_used = 0#usize)
    (run : Link.set_ipv4_broadcasts lm.mem s bs = ok s') :
    BareIpRel (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4))
      s' l h := by
  obtain ⟨q, hrun, hkept, inv⟩ := rel
  have quiet := quiet_of_callsOnly hkept calls
  have agree := LinkLayerReceive.set_ipv4_broadcasts_agrees s s' c.station bs run
  obtain ⟨places, len, due, rearm, rfl⟩ := set_broadcasts_unused lm.mem s s' bs unused run
  obtain rfl := (LinkLayerArp.ArpRearmed.of_run (by exact inv.enough_places.neighbour) rearm).idle fun n member =>
    ⟨(inv.nb_idle n member).1, (inv.nb_idle n member).2.2⟩
  exact ⟨q, runs_withBroadcasts _ quiet hrun, kept_withBroadcasts _ quiet hkept,
    { inv with arp_due_max := rfl, station_broadcasts := agree, enough_places := inv.enough_places.same rfl }⟩

end LinkDriven

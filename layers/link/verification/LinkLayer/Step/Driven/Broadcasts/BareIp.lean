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

/-- **`set_ipv4_broadcasts`, `BareIpRel`.** -/
theorem set_broadcasts_keeps_bare {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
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
    (run : Link.set_ipv4_broadcasts Mem s bs = ok s') :
    BareIpRel (withBroadcasts c ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4))
      s' l h := by
  obtain ⟨q, hrun, hkept, inv⟩ := rel
  have quiet := quiet_of_callsOnly hkept calls
  have agree := LinkLayerReceive.set_ipv4_broadcasts_agrees s s' c.station bs run
  obtain ⟨places, len, due, nextArp, rfl⟩ := set_broadcasts_unused Mem s s' bs unused run
  obtain rfl := Library.ok_inj (nextArp.symm.trans (LinkLayerTop.next_arp_idle
    (s := { s with ipv4_broadcasts := places, broadcasts_len := len }) inv.nb_idle))
  exact ⟨q, runs_withBroadcasts _ quiet hrun, kept_withBroadcasts _ quiet hkept,
    { inv with arp_due_max := rfl, station_broadcasts := agree }⟩

end LinkDriven

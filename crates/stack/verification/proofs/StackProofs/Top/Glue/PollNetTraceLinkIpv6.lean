import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollNativeUnifiedIpOrigin
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability
import StackProofs.Top.Glue.PollNetTraceReached
import LayerIpAcceptance.Runs.Ipv6Link

/-! # Link hands IP nothing of IPv6 at an interface made below 1280

"IPv6 requires that every link in the Internet have an MTU of 1280 octets or greater" (RFC 8200 5).
The rules on IP ask for this as an open condition, `Ipv6OnlyFrom1280`. The stack keeps it. -/

open Aeneas.Std
open FictionetSpec.Ip.Host
open Machines.Calls
open IpLayerAcceptance.Runs

set_option autoImplicit false

namespace StackGlue.Poll

/-- Whatever Link handed IP up to a state that public calls reach, taken or refused, keeps
`Ipv6OnlyFrom1280`: an IPv6 packet, news of an IPv6 address or the parameters of the link came only at
an interface made with an MTU of 1280 or more.

The MTU is the one the interface was made with, which IP's configuration holds. It is not the MTU the
link has at the moment.

This is about what Link hands IP. It does not speak of `configure6`, by which the stack gives IP the
list of addresses directly, at any MTU. -/
theorem link_hands_ipv6_only_from_1280 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {b : fictionet_interface_packets.ToIp (Slice U8)}
    (handed : .record b ∈ came m.ipEvents) : Ipv6OnlyFrom1280 m.base.ipCfg.mtu b := by
  obtain ⟨link, rel⟩ : ∃ link, m.base.link.Rel₁ link m.linkLog m.linkEvents :=
    reached.lower.lower.elim (fun staged => ⟨_, m.base.linkClock.at_target staged.link⟩) fun ingress => ⟨_, ingress.link⟩
  have up := StackJoinParts.handed_up_of_came reached.crossed.lower.linked handed
  intro six
  rw [m.base.ipMtu]
  by_contra small
  have packet := m.base.link.handsV6 (Nat.lt_of_not_ge small) link _ b ⟨_, rel⟩ up
  have notice := configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium m.base.linkMtu link _ b
    ⟨_, m.base.linkRel ▸ rel⟩ up
  rcases b with (_ | ⟨bytes, group⟩ | _) | _ | _ | _
  · exact six
  · exact small (packet bytes group rfl)
  · exact six
  · exact small notice
  · exact six
  · exact small notice

/-- At a state that public calls reach, the record of IP has an event about an IPv6 packet that came, or
about the end of an IPv6 reassembly, only when the interface was made with an MTU of 1280 or more. So no
fragment is left out for the room of a slot made for a smaller link: IP never sees one there. -/
theorem ipv6_events_only_from_1280 {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {e : IpLayerTop.IpNativeRoutedEv} (logged : e ∈ m.ipLog) {ev : Whole.Ev}
    (whole : StackAccept.wholeEvent e = some ev) (six : IpLayerTop.aboutSix ev = true) :
    1280 ≤ m.base.ipCfg.mtu.val := by
  obtain ⟨bytes, group, below⟩ | large :=
    ipNativeRouted_kept_six_from_below reached.crossed.ip reached.ipRel.1.crossed logged whole six
  swap
  · exact large
  exact link_hands_ipv6_only_from_1280 reached (List.mem_filterMap.mpr ⟨_, below, rfl⟩) trivial

end StackGlue.Poll

#print axioms StackGlue.Poll.link_hands_ipv6_only_from_1280

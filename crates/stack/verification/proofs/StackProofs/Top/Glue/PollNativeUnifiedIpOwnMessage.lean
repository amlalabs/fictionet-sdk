import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Runs.OwnMessage
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare

/-! # A long message that IP offers comes from a packet

IP's own messages, with no packet from the link, have at most 76 octets. A longer one that `prepare` offers
says that the link gave IP a packet, or that the layer above refused a datagram though IP had handed up none. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeUnifiedRel_long_offer {im : IpMemory} {c₀ : fictionet_layer_ip.Config}
    {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s s' : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    {now : U64} {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ Machines.callTime now)
    (run : (ipTakes im).LayerInst.prepare s now = ok (some unit, s')) (long : 76 < unit.len.val) :
    (∃ p, .below (.Packet p) ∈ h) ∨
      (∃ r, .above (.refusal r) ∈ h ∧ RefusesDatagram r) ∧ ∀ x, .up (.record x) ∉ h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨_, _, _, st', ran, next, _⟩ := ipNativeUnifiedAt_prepare_spec_quiet now atSt clock
  cases Library.ok_inj (ran.symm.trans run)
  have front := ip_prepare_some_front run
  obtain ⟨_, read, none_, some_⟩ := front_spec (ipMem im) s'.host.icmp st'.q.owed next.inv.owed
  cases Library.ok_inj (read.symm.trans front)
  cases owed : st'.q.owed with
  | nil => cases none_ owed
  | cons f rest =>
    obtain ⟨_, same, length, _⟩ := some_ f rest owed
    cases same
    exact packet_of_long_owed next.runsInit next.kept (owed ▸ List.mem_cons_self) (length ▸ long)

end StackGlue.Poll

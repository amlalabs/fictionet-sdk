import IpLayer.Top.Routed.Sends
import IpLayer.Top.Runs.OwnMessage
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import IpLayer.Top.Settings.Goes
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted

/-! # A long message that IP offers comes from a packet

IP's own messages have at most 76 octets, so a longer one that `prepare` offers says that the link gave IP a packet. -/

open Aeneas Aeneas.Std Result Machines Machines.Calls
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem tookBelow_packet {h : List IpEv} {i : StackBoundary.IpInput (List UInt8)} : ∀ {done : List IpEv},
    .input i ∈ tookBelow RfcFormIpReading.ipReading done h → ∃ p, .below (.Packet p) ∈ h := by
  induction h with
  | nil => intro _ member; cases member
  | cons e rest ih =>
    intro done member
    rcases List.mem_append.mp member with first | later
    · cases e with
      | below b =>
        cases b with
        | Packet p => exact ⟨p, List.mem_cons_self⟩
        | _ => simp [RfcFormIpReading.ipReading] at first
      | _ => simp [RfcFormIpReading.ipReading] at first
    · obtain ⟨p, inside⟩ := ih later
      exact ⟨p, List.mem_cons_of_mem _ inside⟩

theorem ipNativeUnifiedRel_long_offer {im : IpMemory} {c₀ : fictionet_layer_ip.Config}
    {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {ctor : Whole.State → Prop} {s s' : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    {now : U64} {unit : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (run : (ipTakes im).LayerInst.prepare s now = ok (some unit, s')) (long : 76 < unit.len.val) :
    ∃ p, .below (.Packet p) ∈ h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨_, _, _, _, ran, -, -, -, -, ready, -⟩ := atSt.prepares (apart := True) now
  cases Library.ok_inj (ran.symm.trans run)
  obtain ⟨-, _, _, _, _, next, here, -, offered, -⟩ := ready unit rfl
  obtain ⟨f, asked, -, owed⟩ := here.offers offered
  obtain ⟨_, came⟩ | own := next.control.own
  · exact tookBelow_packet (next.kept.below ▸ came)
  · obtain inside | ⟨_, -, -, short⟩ := owed
    · exact (own.owed f inside).elim
    · have := asked.len
      omega

end StackGlue.Poll

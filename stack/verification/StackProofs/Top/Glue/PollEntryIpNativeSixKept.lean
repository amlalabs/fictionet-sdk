import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Driven.Call
import StackProofs.Effect.Tx.LinkIpChain
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Top.Arrive.Packet

/-! What arrives leaves the IPv6 address table of the IP host alone, but for the link's reports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section SixKept

variable {R MB : Usize}

/-- Only the link's report on an address and its parameters change the table. -/
theorem ip_arrive_keeps_six {s s' : StackDriven.IpState R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (other : match below with | .Address _ | .Parameters _ => False | _ => True)
    (run : (ipTakes R MB).arrive s now below = ok (a, s')) : s'.host.six = s.host.six := by
  cases below with
  | Address _ => exact other.elim
  | Parameters _ => exact other.elim
  | Packet _ => exact (IpLayerTop.arrive_packet StackDriven.ipMem_laws run).2
  | Unreachable _ =>
    dsimp only [ipTakes] at run
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive at run
    obtain ⟨clock, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨dropped, drop, run⟩ := Library.bind_ok_inv run
    obtain ⟨cleared, lower, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact (IpLayerMoves.ip_lower_progress_moves (now := now) (learns := False) lower).kept.2.trans
      (IpLayerMoves.ip_unreachable_moves (now := now) drop).kept.2

end SixKept

#print axioms ip_arrive_keeps_six

end StackGlue.Poll

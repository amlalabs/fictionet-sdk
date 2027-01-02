import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.LookupRetry
import StackProofs.Top.Glue.TcpPrepare
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Stack.SyncLinkDue
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone

/-! # Preparing a UDP send on either pair turn

The pair takes UDP's offer directly on UDP's turn and after TCP's idle
writeback on TCP's turn. These equations generalize UDP's ready, wait, and
refusal cases across both turns, general Link header writebacks, and
post-retry lower preparation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes networkTakes ipLayer ipTakes ipLearns linkTold)
open StackEffect.Tx (ipMem)

variable {T B G C O X U P D A : Type}

/-- TCP state kept after pair turn preference when UDP supplies the offer. -/
def tcp_after_preference (turn : layer.Turn) (t idle : fictionet_layer_tcp.Tcp T B G C O) :
    fictionet_layer_tcp.Tcp T B G C O :=
  match turn with
  | .First => idle
  | .Second => t

variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- The ready UDP offer selects UDP and retains TCP's idle writeback when TCP went first. -/
theorem pair_prepare_udp_ready (t tIdle : fictionet_layer_tcp.Tcp T B G C O)
    (u next : fictionet_layer_udp.Udp X U P D A) (turn chosen holder : layer.Turn) (now : U64)
    (offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading))
    (udpReady : (udpLayer udp).prepare u now = ok (some offer, next))
    (tcpIdle : turn = .First → (tcpLayer tcp).prepare t now = ok (none, tIdle)) :
    (transportsTakes tcp udp).LayerInst.prepare
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩ now =
      ok (some offer, ⟨tcp_after_preference turn t tIdle, fictionet_layer_tcp.PROTOCOL,
        next, fictionet_layer_udp.PROTOCOL, turn, .Second, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
    udp u now = _ at udpReady
  cases turn
  · have idle := tcpIdle rfl
    change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      tcp t now = _ at idle
    simp only [idle, udpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, tcp_after_preference]
  · simp only [udpReady, bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, tcp_after_preference]

#print axioms pair_prepare_udp_ready
end StackGlue

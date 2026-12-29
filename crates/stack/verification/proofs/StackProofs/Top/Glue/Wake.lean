import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.States
import StackProofs.Top.Driven.IfaceChain
import StackProofs.Effect.Stack.LowerWake

/-! # Wake of the hand-written stack and the four-layer join -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

variable {im : IpMemory} {T B G C O X U P D A : Type}

/-- Reading the glue's lower deadline and both transport deadlines gives
exactly the deadline of the four-layer joined state. -/
theorem wake_of_layers_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (udp : fictionet_layer_udp.memory.Memory X U P D A)
    (s : stackOn! lm im) (u : StackDriven.Transports T X B G C O U P D A)
    (holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)) :
    (do
      let lower ← Stack.lower_wake lm.mem im.mem s
      let tcpWake ← fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp u.tcp
      let udpWake ← fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake udp u.udp
      let upper := if tcpWake < udpWake then tcpWake else udpWake
      ok (if lower < upper then lower else upper)) =
      layer.Chain.Insts.Fictionet_coreLayerLayer.wake
        (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
        (networkTakes lm im) (networkTold lm im) (transportsLearns tcp udp)
        ⟨⟨s.link, s.ip, inner⟩,
          ⟨u.tcp, fictionet_layer_tcp.PROTOCOL, u.udp, fictionet_layer_udp.PROTOCOL, s.turn, holder⟩,
          outer⟩ := by
  have network : (networkTakes lm im).LayerInst.wake ⟨s.link, s.ip, inner⟩ = Stack.lower_wake lm.mem im.mem s := rfl
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.wake
  rw [network]
  congr 1
  funext lower
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake
  simp only [Std.bind_assoc]
  congr 1
  funext tcpWake
  congr 1
  funext udpWake
  split <;> simp only [bind_ok] <;> split <;> rfl

#print axioms wake_of_layers_eq

end StackGlue

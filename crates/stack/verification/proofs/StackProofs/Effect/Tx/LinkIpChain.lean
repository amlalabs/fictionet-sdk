import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.Memory
import FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_forward_refusal
import FictionetLayerLink.Groups.arrive_ip
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerToldNoLesson_told
import FictionetLayerIp.Groups.cast6
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLearnsNoLesson_learned
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple_arrive
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_f4d41eff4a1c01bb

/-! # The Link and IP layers as core's `Chain`, with the stack's memory -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_core

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDriven.Prepare

open StackEffect.Tx (ipMem)

/-- IP as a translated `Takes`. -/
abbrev ipTakes (im : IpMemory) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (ipMem im)

/-- IP as a translated `Layer`. -/
abbrev ipLayer (im : IpMemory) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal (ipMem im)

/-- What the link tells the layer above. -/
abbrev linkTold :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerToldNoLesson lm.mem

/-- What IP learns from the link. -/
abbrev ipLearns (im : IpMemory) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson (ipMem im)

/-- Core's `Chain` preparation of IP over the link. -/
abbrev chainPrepare (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    (ipTakes im) (ipLayer im) lm.takes linkTold (ipLearns im)

/-- Core's `Chain` wake of IP over the link. -/
abbrev chainWake (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.wake
    (ipTakes im) (ipLayer im) lm.takes linkTold (ipLearns im)

end StackDriven.Prepare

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
open fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackDriven.Prepare

open StackEffect.Tx (linkMem ipMem)

/-- The link as a translated `Takes`. -/
abbrev linkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    linkMem

/-- IP as a translated `Takes`. -/
abbrev ipTakes (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    (ipMem R MB)

/-- IP as a translated `Layer`. -/
abbrev ipLayer (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal (ipMem R MB)

/-- What the link tells the layer above. -/
abbrev linkTold :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerToldNoLesson linkMem

/-- What IP learns from the link. -/
abbrev ipLearns (R MB : Usize) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson (ipMem R MB)

/-- Core's `Chain` preparation of IP over the link. -/
abbrev chainPrepare (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.prepare
    (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)

/-- Core's `Chain` wake of IP over the link. -/
abbrev chainWake (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.wake
    (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)

end StackDriven.Prepare

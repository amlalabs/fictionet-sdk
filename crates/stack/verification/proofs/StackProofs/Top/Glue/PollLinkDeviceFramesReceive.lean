import StackProofs.Top.Glue.PollNativeRouteCacheCleanRel
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink
import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicReceive

/-! # Exact device RX frames in the reached Link history

A Link frame entry is taken or explicitly offered. In either case the
receive loop releases the actual device frame and appends its entry before
the next reception. Link never returns a held device input.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The frame boundary of Link, in native order: the frames, and each time Link was told
that the device refused one. Internal events and notices carry no device frame. -/
inductive LinkDeviceFrame where
  | received (bytes : List U8)
  | transmitted (bytes : List U8)
  | refused

def linkDeviceFrame (event : PollLinkEv) : Option LinkDeviceFrame :=
  match event with
  | .below frame | .offered frame => some (.received frame.bytes.val)
  | .down (.unit _ frame) => some (.transmitted frame)
  | .unsent _ => some .refused
  | _ => none

def linkDeviceFrames (history : List PollLinkEv) : List LinkDeviceFrame :=
  history.filterMap linkDeviceFrame

@[simp] theorem linkDeviceFrames_append (first next : List PollLinkEv) :
    linkDeviceFrames (first ++ next) = linkDeviceFrames first ++ linkDeviceFrames next :=
  List.filterMap_append

#print axioms linkDeviceFrames_append
end StackGlue.Poll

import StackProofs.Top.Glue.PollNativeIpAdmissionReading
import StackProofs.Top.Glue.PollNativeIpAdmissionStages
import IpLayer.Lemmas.Reroute

/-! What a reading of the host's settings says of an owed message: whether its source is
allowed, and its next hop. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The source of an owed message is one the host sends from. Its family is that of its next hop. -/
def _root_.IpLayerTop.IpAdmissionView.admits (view : IpAdmissionView) (frame : StackBoundary.Frame) : Prop :=
  if frame.nextHop.length = 4 then view.admits4 frame.bytes else view.admits6 frame.bytes

/-- The next hop, in octets, that the reading gives an owed message at `clock`. -/
def _root_.IpLayerTop.IpAdmissionView.hop (view : IpAdmissionView) (clock : U64) (frame : StackBoundary.Frame) :
    Option (List UInt8) :=
  if frame.nextHop.length = 4 then (view.hop4 clock frame.bytes).map fun hop => natBytes 4 hop.val
  else (view.hop6 clock frame.bytes).map fun hop => natBytes 16 hop.val

instance : DecidableEq reasm.Version := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun same => nomatch same)

end StackGlue.Poll

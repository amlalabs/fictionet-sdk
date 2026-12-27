import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Echo.V4Echo

/-! A static router changes neither which ICMPv4 messages a host takes, nor its own addresses, nor its size limit. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4EchoEvolved

variable {R MB : Usize}

/-- `IcmpAccepted4` is invariant under static-route gateway override `hostConfigWithStatic`. -/
theorem icmpAccepted4_hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : List UInt8) (link : StackBoundary.LinkCast) :
    IcmpAccepted4 (hostConfigWithStatic cfg sg4 sg6) p link ↔ IcmpAccepted4 cfg p link := Iff.rfl

/-- `SpecDest` for IPv4 is invariant under `hostConfigWithStatic`. -/
theorem specDest4_hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (d : List UInt8) (spec : Option (List UInt8)) :
    SpecDest (hostConfigWithStatic cfg sg4 sg6) false d spec ↔ SpecDest cfg false d spec := Iff.rfl

/-- `sendLimit` for IPv4 is invariant under `hostConfigWithStatic`. -/
theorem sendLimit4_hostConfigWithStatic (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (st : HostPaths) (k : PathKey) :
    st.sendLimit (hostConfigWithStatic cfg sg4 sg6) k = st.sendLimit cfg k := rfl

end V4EchoEvolved

end StackGlue.Poll

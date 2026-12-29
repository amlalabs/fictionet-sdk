import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerRefusal
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollConfiguredEvolvingUdpSync
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReceive

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

variable {E : Type} {linkBase : lm.State} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

/-- The reached lower-layer state, including the clock admission for the
next frame of this exact native receive loop. -/
structure ColdWildcardIngressLower (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix) (ctor : Whole.State → Prop)
    (stack : stackOn! lm R MB) (linkLog : List E) (linkHistory : List PollLinkEv)
    (ipLog : List IpNativeRoutedEv) (ipHistory : List IpEv) : Prop where
  link : pack.Rel₁ stack.link linkLog linkHistory
  ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor stack.ip ipLog ipHistory
  clock : stack.ip.host.now.val ≤ callTime stack.last_now

end StackGlue.Poll

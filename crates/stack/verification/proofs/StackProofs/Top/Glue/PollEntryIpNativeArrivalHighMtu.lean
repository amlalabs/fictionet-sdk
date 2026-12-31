import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeOwedHop6
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.V6.Reasm.V6Held
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedApply6
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollReassemblyDrop
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Error4.Whole
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.SpecFields.StepArrive
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeLowerQuietCache

/-! The MTU that a host on record was configured with, and when it has no IPv4 route. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalHighMtu

variable {im : IpMemory}

theorem IpNativeEvolvedAt.mtu_eq_base
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    s.host.config.mtu = c₀.mtu := by
  rw [atSt.inv.cfgEq, atSt.cfgBase]

theorem IpNativeEvolvedRel.mtu_eq_base
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.config.mtu = c₀.mtu := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.mtu_eq_base

theorem liveRoutes4_eq_nil_iff_len_zero
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    liveRoutes4 s = [] ↔ s.host.routes4_len = 0#usize := by
  have hlen : (liveRoutes4 s).length = s.host.routes4_len.val := by
    unfold liveRoutes4
    rw [List.length_take]
    have h8 : s.host.routes4.val.length = 8 := by simp
    have hle := hinv.routes4Len
    omega
  constructor
  · intro hnil
    have hz : s.host.routes4_len.val = 0 := by rw [← hlen, hnil]; rfl
    exact UScalar.eq_of_val_eq hz
  · intro hz
    apply List.eq_nil_of_length_eq_zero
    rw [hlen, hz]; rfl

end NativeArrivalHighMtu

#print axioms IpNativeEvolvedAt.mtu_eq_base
#print axioms IpNativeEvolvedRel.mtu_eq_base
#print axioms liveRoutes4_eq_nil_iff_len_zero

end StackGlue.Poll

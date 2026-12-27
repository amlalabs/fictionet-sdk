import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import IpLayer.Effect.V4.DeliverIcmp
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Top.Report4
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Echo
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.HostRules
import StackProofs.Top.Glue.RedirectLowGateway
import IpLayer.Top.Routed.StaticHop4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragHeldSpec
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Echo.V4Echo
import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Settle
import IpLayer.Lemmas.V4.Reasm.V4Reassembled
import IpLayer.Top.LaterClock

/-! The routed native invariant with another reassembly table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect IpLayerFrontFitting IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedReassembledV4Redirect

variable {R MB : Usize}

theorem IpNativeRoutedInv.with_reasm_eq {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig} (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max) (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20 ∧ (1280 ≤ c.mtu.val → 1460 ≤ r1.data_max.val); rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

end RoutedReassembledV4Redirect

#print axioms IpNativeRoutedInv.with_reasm_eq

end StackGlue.Poll

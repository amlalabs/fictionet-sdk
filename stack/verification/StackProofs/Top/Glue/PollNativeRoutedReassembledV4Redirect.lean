import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalSettle
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Icmp
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4IcmpEntry
import StackProofs.Top.Glue.PollEntryIpNativeArrivalV4Redirect
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV4FragReasm
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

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

theorem IpNativeRoutedInv.with_reasm_eq {times : IpTimes} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig} {life : Key → Nat} (r1 : IpReasmLowV6 R MB) (qr1 : List (Key × Reassembly))
    (own : ∀ k r, (k, r) ∈ qr1 → life k = times.life k r.first)
    (hrinv : ReasmInv (life := life) (ipMem R MB) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max) (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    slots := ⟨rCfg, life, own, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20; rw [hdm]; exact hinv.dataRoom
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

end RoutedReassembledV4Redirect

#print axioms IpNativeRoutedInv.with_reasm_eq

end StackGlue.Poll

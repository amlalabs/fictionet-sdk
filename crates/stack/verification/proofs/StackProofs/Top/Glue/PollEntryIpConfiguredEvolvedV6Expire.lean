import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import IpLayer.Lemmas.V6.Reasm.V6Held
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.Cut
import IpLayer.Top.NoneDue
import StackProofs.Top.Glue.PollNativeOwedHop6
import StackProofs.Top.Glue.PollEntryIpNativeRouted

/-! Evolved IPv6 reassembly expiry (`v6.timed_out`, `Ip.end_slot`, `Ip.expire_key`)
directly on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`, producing
exact `Whole.Step (hostConfigWithStatic ... none sg6)` witnesses for
`IpEvolvedStep.routed` (or `.normal`) while preserving retained legacy IPv4
reassemblies and owed frames. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpReasmV6X (im : IpMemory) :=
  reasm.Reassembly im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6ExpireEvolved

variable {im : IpMemory}

/-- Update `s.reasm` and `q.reasm` inside `IpEvolvedInv` when `count`, `data_max`,
and `holding` are preserved and every surviving entry keeps `sound` and `v4Live`. -/
theorem IpEvolvedInv.with_reasm_eq
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (r1 : IpReasmV6X im) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (StackEffect.Tx.ipMem im) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl, routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
    reasm := ⟨rCfg, hrinv⟩, slotsFrozen := by show q.slots = r1.count.val; rw [hcnt]; exact hinv.slotsFrozen
    dataRoom := by show FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ r1.data_max.val + 20 ∧ (1280 ≤ c.mtu.val → 1460 ≤ r1.data_max.val); rw [hdm]; exact hinv.dataRoom
    icmpSizeData := by show s.host.icmp.size.val = r1.data_max.val + 40; rw [hdm]; exact hinv.icmpSizeData
    reassemblyData4 := by show q.reassembly_data4 = some r1.data_max.val; rw [hdm]; exact hinv.reassemblyData4
    sound := hsound, v4Live := hv4, holdNone := by show r1.holding = r1.count; rw [hhold, hcnt]; exact hinv.holdNone }

end V6ExpireEvolved

#print axioms IpEvolvedInv.with_reasm_eq
end StackGlue.Poll

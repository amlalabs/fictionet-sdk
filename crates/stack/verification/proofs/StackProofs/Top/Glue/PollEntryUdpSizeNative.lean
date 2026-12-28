import UdpLayer.Top.Join.ReportPullForm
import Link.Facts.WireFormat
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_aaff7ea56bd54ceb
import UdpLayer.Effect.Unsendable
import UdpLayer.Top.ResolutionRemove
import UdpLayer.Top.ResolutionFailed

/-! # UDP with sizes that change

A sync gives UDP new sizes while datagrams wait. The static `Udp.Host.Facts` fix one size, so
`udpSizeForm` records each new pair of sizes as an event of its own, with no boundary I/O, and
checks every other event under the facts in force when it happened. `UdpSizeNormalBody` is what
the native state means at the sizes in force; new sizes keep it, whatever is queued. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section MinimalCounterexamples

/-- Minimal counterexample to static `Udp.Host.Facts` across a `set_sizes` limit
decrease: no single `facts : Udp.Host.Facts` can satisfy `Ev.Factual facts` for
both a pre-sync `.take` (under `mmsS = 1200`) and a post-sync `.failSend` (under
`mmsS = 500`) on the same queued datagram request. -/
theorem static_facts_blocks_size_change
    (req : Udp.Host.SendRequest) (rep : Option Udp.Host.Address)
    (fPre fPost : Udp.Host.SendFacts) (qPre qPost : Udp.Host.Run)
    (hPorts : qPost.host.ports = qPre.host.ports)
    (hBoot : qPost.host.bootstrap = qPre.host.bootstrap)
    (hPreMms : fPre.mmsS = 1200) (hPostMms : fPost.mmsS = 500)
    (facts : Udp.Host.Facts)
    (hTake : Udp.Host.Ev.Factual (Message := Msg) facts qPre (.take fPre req rep))
    (hFail : Udp.Host.Ev.Factual (Message := Msg) facts qPost (.failSend fPost req rep .doesNotFit)) :
    False := by
  change fPre = facts.sendFacts qPre.host.ports qPre.host.bootstrap req at hTake
  change fPost = facts.sendFacts qPost.host.ports qPost.host.bootstrap req at hFail
  rw [hPorts, hBoot, ← hTake] at hFail
  have hEq : fPost.mmsS = fPre.mmsS := congrArg Udp.Host.SendFacts.mmsS hFail
  omega

end MinimalCounterexamples

section DynamicSizesForm

/-- Update only `mmsS` / `GET_MAXSIZES` in `Udp.Host.Facts`, leaving addresses,
buffers, tunnel ports, and ephemeral port configuration fixed. -/
def factsWithSizes (facts : Udp.Host.Facts) (z4 z6 : Usize) : Udp.Host.Facts :=
  { facts with
    host := { facts.host with
      services := { facts.host.services with
        getMaxSizes := fun src dst tos =>
          ((facts.host.services.getMaxSizes src dst tos).1, if dst.isV4 then z4.val else z6.val) } }
    sendFacts := fun ports boots req =>
      { facts.sendFacts ports boots req with
        mmsS := if req.destination.isV4 then z4.val else z6.val } }

def effectiveFacts (facts₀ : Udp.Host.Facts) : Option (Usize × Usize) → Udp.Host.Facts
  | none => facts₀
  | some (z4, z6) => factsWithSizes facts₀ z4 z6

def cfgWithSizes (c₀ : Cfg) : Option (Usize × Usize) → Cfg
  | none => c₀
  | some (z4, z6) => { c₀ with z4 := z4, z6 := z6 }

theorem factsWithSizes_coherent {facts : Udp.Host.Facts} (z4 z6 : Usize)
    (hc : facts.Coherent) : (factsWithSizes facts z4 z6).Coherent := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ports boots req => ?_⟩
  obtain ⟨a, b, c, d, e, f, g, h, i, _⟩ := h8 ports boots req
  exact ⟨a, b, c, d, e, f, g, h, i, fun _ _ => rfl⟩

theorem factsWithSizes_sendFacts {facts : Udp.Host.Facts} {c : Cfg} (z4 z6 : Usize)
    (h : facts.sendFacts = sendFactsOf c) :
    (factsWithSizes facts z4 z6).sendFacts = sendFactsOf { c with z4 := z4, z6 := z6 } := by
  funext ports boots req
  simp only [factsWithSizes, h, sendFactsOf, hostAddressesOf, listedAddressesOf]

theorem effectiveFacts_coherent {facts₀ : Udp.Host.Facts} (sz : Option (Usize × Usize))
    (hc : facts₀.Coherent) : (effectiveFacts facts₀ sz).Coherent := by
  cases sz with
  | none => exact hc
  | some p => exact factsWithSizes_coherent p.1 p.2 hc

theorem effectiveFacts_sendFacts {facts₀ : Udp.Host.Facts} {c₀ : Cfg} (sz : Option (Usize × Usize))
    (h : facts₀.sendFacts = sendFactsOf c₀) :
    (effectiveFacts facts₀ sz).sendFacts = sendFactsOf (cfgWithSizes c₀ sz) := by
  cases sz with
  | none => exact h
  | some p => exact factsWithSizes_sendFacts p.1 p.2 h

/-- Host state for dynamic UDP size changes: records the applied `(size4_max,
size6_max)` pair alongside `RunWithResolution`. -/
structure RunWithSizes where
  res : Udp.Host.RunWithResolution
  appliedSizes : Option (Usize × Usize) := none

/-- Events of the narrow dynamic-sizes UDP RFC form: ordinary `UdpPullEvent`s
plus internal `.setSizes z4 z6` limit updates (zero boundary I/O). -/
inductive UdpSizeEvent where
  | pull (event : UdpPullEvent)
  | setSizes (size4_max size6_max : Usize)

def UdpSizeEvent.step (facts₀ : Udp.Host.Facts) (before : RunWithSizes)
    (ev : UdpSizeEvent) (after : RunWithSizes) : Prop :=
  match ev with
  | .pull (.base e) =>
      after.appliedSizes = before.appliedSizes ∧
      Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveFacts facts₀ before.appliedSizes) before.res e after.res
  | .pull (.reportPull _) => after = before
  | .setSizes z4 z6 => after = { before with appliedSizes := some (z4, z6) }

end DynamicSizesForm

section NormalBody

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Non-log simulation payload of `ResolutionCallRel` at effective configuration `c`. -/
structure UdpSizeNormalBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  sim : Sim mem c s q.udp ups n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  heads : ResolutionHeads mem s.rows n (fun i => (pendingAtRow i tagged).head?)
  fifo : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      c q.udp ups i sock ((pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
  tailsReady : ∀ i packet, packet ∈ (pendingAtRow i tagged).drop 1 → packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

end NormalBody

#print axioms static_facts_blocks_size_change
#print axioms factsWithSizes_coherent
#print axioms factsWithSizes_sendFacts
#print axioms effectiveFacts_coherent
#print axioms effectiveFacts_sendFacts
end StackGlue.Poll

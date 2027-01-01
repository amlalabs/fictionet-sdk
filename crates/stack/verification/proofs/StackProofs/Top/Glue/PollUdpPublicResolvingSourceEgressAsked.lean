import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpEgressRuns
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinarySelected

/-! # The run when IP is asked for an ordinary SEND

The same event comes first whether IP sent it or refused it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Asked

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The run after the ordinary `packet` left it, and its first event. -/
theorem PublicSourceState.ordinary_asked {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (noErrors : q.res.udp.errors = [])
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs sent unit) :
    RetainedUdpEvent.step facts₀ c₀ q (.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent)
      (udpRunSent q (earlier ++ later)) ∧
    (∀ p ∈ (earlier ++ later).map Prod.snd, p ∈ q.res.pending) := by
  have pending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, selected.split, List.map_append, List.map_cons]
  refine ⟨⟨rfl, st.body.agrees, rfl, by rw [effectiveConfigFacts_sendFacts q.live sendFacts],
    earlier.map Prod.snd, packet, later.map Prod.snd, pending, selected.source, selected.live, selected.notFailed,
    selected.allowed, List.map_append, by simp [noErrors]⟩, fun p hp => ?_⟩
  rw [pending]
  rw [List.map_append] at hp
  exact (List.mem_append.mp hp).elim (List.mem_append_left _)
    fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- Items that tell the application nothing leave every handle's port. -/
theorem handlePort_layer_quiet (h : List PublicUdpHistoryItem) {step : List UdpPullHistoryItem}
    (quiet : ups (projectUdpHistory step) = []) (i : Usize) :
    handlePort (publicUdpPortHistory (h ++ step.map PublicUdpHistoryItem.layerEvent)) i =
      handlePort (publicUdpPortHistory h) i := by
  rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, quiet, List.append_nil,
    ← publicUdpPortHistory_eq]

end Asked

end StackGlue.Poll

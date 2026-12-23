import StackProofs.Top.Glue.PollUdpRetainedSourceCompletion
import StackProofs.Top.Glue.PollEntryUdpSizeReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The history of one pull that refuses the queued datagram `packet` for its size: the pull is
read, the datagram leaves the queue, and the refusal is reported to the socket `at_`. -/
theorem retained_history_of_size_refusal
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {q : RunWithConfig}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {pre post : List Udp.Host.PendingSend} {packet : Udp.Host.PendingSend}
    {at_ : Usize} {remote : fictionet_core.addresses.Address}
    (facts : facts₀.sendFacts = sendFactsOf c₀)
    (split : q.res.pending = pre ++ packet :: post) (notFailed : packet.resolution.isFailed = false)
    (unfit : ¬ Udp.Host.SendFits
      (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request) packet.request)
    (agrees : q.res.agrees)
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) :
    let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request
    let refusal := RetainedUdpEvent.retainedRefuse f packet.request packet.taken.source packet.taken.ended .doesNotFit
    let events := [.configured (.pull (.reportPull none)), refusal]
    let report : Ab := .Unsent at_ .DoesNotFit remote
    let next : RunWithConfig := { q with res :=
      { udp := { q.res.udp with sending := (pre ++ post).map Udp.Host.PendingSend.taken }, pending := pre ++ post } }
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events) next ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events) (h ++ pullHistoryOfReports [report]) ∧
    next.res.pending.length + 1 = q.res.pending.length := by
  intro f refusal events report next
  have allowed : RetainedSendAllowed f packet.taken (.refused .doesNotFit) := by
    unfold RetainedSendAllowed
    change ¬ Udp.Host.SendFits (heldFacts f packet.taken.ended) (committedReq packet.taken.req packet.taken.source)
    rw [sendFits_committedReq]
    cases ended : packet.taken.ended <;> exact unfit
  have refuseStep : RetainedUdpEvent.step facts₀ c₀ q refusal next := by
    refine ⟨rfl, agrees, rfl, ?_, pre, packet, post, split, rfl, rfl, notFailed, allowed, rfl, rfl⟩
    rw [effectiveConfigFacts_sendFacts q.live facts]
  have pullStep : RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q := rfl
  have nextRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events) next := by
    simpa only [events, List.append_assoc, List.singleton_append] using
      Rfc.Runs.snoc (Rfc.Runs.snoc run pullStep) refuseStep
  let boundary := pullHistoryOfReports [report]
  have boundaryBelow : events.flatMap (retainedUdpForm facts₀ c₀).below =
      tookBelow udpPullReading h boundary := rfl
  have boundaryAbove : events.flatMap (retainedUdpForm facts₀ c₀).above =
      tookAbove udpPullReading h boundary := rfl
  have boundaryUp : List.Forall₂ udpPullReading.up (ups boundary)
      ((retainedUdpForm facts₀ c₀).madeUp events) :=
    .cons udpPullReading_up_doesNotFit .nil
  have boundaryDown : List.Forall₂ udpPullReading.down (downs boundary)
      ((retainedUdpForm facts₀ c₀).madeDown events) := .nil
  refine ⟨nextRun, ⟨⟨_, nextRun⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.flatMap_append, kept.below, boundaryBelow]
    simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h boundary).symm
  · rw [List.flatMap_append, kept.above, boundaryAbove]
    simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h boundary).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]
    exact forall₂_append kept.up boundaryUp
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]
    exact forall₂_append kept.down boundaryDown
  · rw [split]
    simp [next]; omega

#print axioms retained_history_of_size_refusal

end StackGlue.Poll

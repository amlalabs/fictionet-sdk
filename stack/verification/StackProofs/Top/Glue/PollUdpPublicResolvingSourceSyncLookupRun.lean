import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked
import StackProofs.Top.Glue.PollUdpRetainedSizeReport

/-! # The ordinary run when a report is handed up, a lookup fails, or a size changes

Each lemma adds the events of one native step to the run and the public history.
No table is used. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The run and the public history say the same. -/
structure PublicSourceRunKept (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (l : List RetainedUdpEvent)
    (h : List PublicUdpHistoryItem) (q : RunWithConfig) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) publicUdpReading l h

/-- The run with the ordinary packets `rest` still queued. -/
abbrev publicSourceRunLeft (q : RunWithConfig) (rest : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { q with res :=
    { udp := { q.res.udp with sending := (rest.map Prod.snd).map Udp.Host.PendingSend.taken }
      pending := rest.map Prod.snd } }

/-- A packet whose lookup had failed left, and its report was handed up. -/
theorem publicSourceRunLeft_of_lookup {q : RunWithConfig} (errors : q.res.udp.errors = [])
    (rest : List (Usize × Udp.Host.PendingSend)) :
    coldWildcardDelivered (coldWildcardLookupRefused q rest) = publicSourceRunLeft q rest := by
  obtain ⟨⟨⟨host, sending, errs, binds⟩, pending⟩, live⟩ := q
  obtain rfl : errs = [] := errors
  rfl

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
variable {q : RunWithConfig}

/-- A report names no port. -/
theorem handlePort_report (h : List PublicUdpHistoryItem) (report : Ab) (i : Usize) :
    handlePort (publicUdpPortHistory (h ++ (pullHistoryOfReports [report]).map PublicUdpHistoryItem.layerEvent)) i =
      handlePort (publicUdpPortHistory h) i := by
  rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
  exact handlePort_append _ _ _

/-- The pull hands up the report the run owed. -/
theorem PublicSourceRunKept.deliver (old : PublicSourceRunKept c₀ facts₀ l h q) (agrees : q.res.agrees)
    {why : fictionet_interface_datagrams.SendRefusal} (errors : q.res.udp.errors = [ipSendRefusalOf why])
    (sent : 0 < q.res.udp.host.sent) (at_ : Usize) :
    PublicSourceRunKept c₀ facts₀
      (l ++ [.configured (.pull (.reportPull none)), coldWildcardDeliverEvent (ipSendRefusalOf why)])
      (h ++ (pullHistoryOfReports [.IpResult (some at_) (.Refused why)]).map PublicUdpHistoryItem.layerEvent)
      (coldWildcardDelivered q) := by
  have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp (.deliverError (ipSendRefusalOf why))
      (coldWildcardDelivered q).res.udp :=
    Udp.Host.runStep_deliverError_iff.mpr
      { held := ⟨[], [], errors, rfl⟩, step := ⟨sent, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl }
  have ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.configured (.pull (.reportPull none)), coldWildcardDeliverEvent (ipSendRefusalOf why)])
      (coldWildcardDelivered q) := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc old.run
      (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
      (show RetainedUdpEvent.step facts₀ c₀ q (coldWildcardDeliverEvent (ipSendRefusalOf why))
        (coldWildcardDelivered q) from ⟨rfl, agrees, agrees, trivial, delivered, rfl⟩)
  have reads : udpPullReading.up (.answer (.inr (.Up (.IpResult (some at_) (.Refused why)))))
      (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
  exact ⟨ran, publicUdpReading_append_layer old.kept ⟨_, ran⟩ rfl rfl (.cons reads .nil) .nil⟩

/-- `packet`, whose lookup had failed, leaves the run, and its report is owed. -/
theorem PublicSourceRunKept.refill (old : PublicSourceRunKept c₀ facts₀ l h q) (agrees : q.res.agrees)
    {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend} {i : Usize} {token : Nat}
    (pending : (earlier ++ (i, packet) :: later).map Prod.snd = q.res.pending)
    (failed : packet.resolution = .failed token) (errors : q.res.udp.errors = []) :
    PublicSourceRunKept c₀ facts₀ (l ++ [coldWildcardRefillEvent]) h
      (coldWildcardLookupRefused q (earlier ++ later)) := by
  rw [List.map_append, List.map_cons] at pending
  have step : RetainedUdpEvent.step facts₀ c₀ q coldWildcardRefillEvent
      (coldWildcardLookupRefused q (earlier ++ later)) := by
    refine ⟨rfl, agrees, rfl, ?_⟩
    change Udp.Host.QueueResolutionError q.res.udp q.res.pending _ _
    have sends : q.res.udp.sending =
        (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
      rw [← agrees, ← pending]
    rw [← pending]
    simpa only [coldWildcardLookupRefused, coldWildcardRunWith, List.map_append] using
      Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
        (later.map Prod.snd) token failed errors sends
  have ran := Rfc.Runs.snoc old.run step
  refine ⟨ran, ?_⟩
  simpa only [List.map_nil, List.append_nil] using
    publicUdpReading_append_layer (step := []) old.kept ⟨_, ran⟩ rfl rfl .nil .nil

/-- `packet`, which no longer fits, leaves the run by the pull that reports it. -/
theorem PublicSourceRunKept.unfit (old : PublicSourceRunKept c₀ facts₀ l h q) (agrees : q.res.agrees)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend} {i : Usize}
    (pending : (earlier ++ (i, packet) :: later).map Prod.snd = q.res.pending)
    (notFailed : packet.resolution.isFailed = false)
    (over : ¬ Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap packet.request) packet.request) :
    PublicSourceRunKept c₀ facts₀
      (l ++ [.configured (.pull (.reportPull none)), coldWildcardOrdinaryRefusal c₀ q packet .doesNotFit])
      (h ++ (pullHistoryOfReports [.Sent (.Refused .DoesNotFit)]).map PublicUdpHistoryItem.layerEvent)
      (publicSourceRunLeft q (earlier ++ later)) := by
  rw [List.map_append, List.map_cons] at pending
  have allowed : RetainedSendAllowed (sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports
      q.res.udp.host.bootstrap packet.request) packet.taken (.refused .doesNotFit) := by
    unfold RetainedSendAllowed
    change ¬ Udp.Host.SendFits (heldFacts _ packet.taken.ended) (committedReq packet.taken.req packet.taken.source)
    rw [sendFits_committedReq]
    cases packet.taken.ended <;> exact over
  have step : RetainedUdpEvent.step facts₀ c₀ q (coldWildcardOrdinaryRefusal c₀ q packet .doesNotFit)
      (publicSourceRunLeft q (earlier ++ later)) := by
    refine ⟨rfl, agrees, rfl, ?_, earlier.map Prod.snd, packet, later.map Prod.snd, pending.symm, rfl, rfl,
      notFailed, allowed, ?_, ?_⟩
    · rw [effectiveConfigFacts_sendFacts q.live sendFacts]
    · simp
    · simp
  have ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.configured (.pull (.reportPull none)), coldWildcardOrdinaryRefusal c₀ q packet .doesNotFit])
      (publicSourceRunLeft q (earlier ++ later)) := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc old.run
      (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl)) step
  exact ⟨ran, publicUdpReading_append_layer old.kept ⟨_, ran⟩ rfl rfl
    (.cons udpPullReading_up_doesNotFit .nil) .nil⟩

/-- The notice that a lookup failed. -/
theorem PublicSourceRunKept.lookupFailed (old : PublicSourceRunKept c₀ facts₀ l h q) (agrees : q.res.agrees)
    (token : U64) :
    PublicSourceRunKept c₀ facts₀ (l ++ [retainedFailedV6 token])
      (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
      { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } } := by
  have step := Udp.Host.ResolutionStep.failed q.res.pending token.val
  have ran := Rfc.Runs.snoc old.run (show RetainedUdpEvent.step facts₀ c₀ q (retainedFailedV6 token)
    { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } } from
      ⟨rfl, agrees, step.keeps_taken.trans agrees, rfl, step⟩)
  exact ⟨ran, publicUdpReading_append_layer (step := [.failed token.val]) old.kept ⟨_, ran⟩ rfl rfl .nil .nil⟩

/-- The new sources and addresses, or the source the check fills in. Nothing crosses a side. -/
theorem PublicSourceRunKept.told (old : PublicSourceRunKept c₀ facts₀ l h q) (live : UdpLiveCfg) :
    PublicSourceRunKept c₀ facts₀ (l ++ [.refresh live]) h { q with live := some live } := by
  have ran := Rfc.Runs.snoc old.run (show RetainedUdpEvent.step facts₀ c₀ q (.refresh live)
    { q with live := some live } from rfl)
  refine ⟨ran, ?_⟩
  simpa only [List.map_nil, List.append_nil] using
    publicUdpReading_append_layer (step := []) old.kept ⟨_, ran⟩ rfl rfl .nil .nil

/-- New size limits. Every other part of the configuration stays. -/
theorem PublicSourceRunKept.configured (old : PublicSourceRunKept c₀ facts₀ l h q) (live : UdpLiveCfg) :
    PublicSourceRunKept c₀ facts₀ (l ++ [.configured (.configure live)]) h { q with live := some live } := by
  have ran := Rfc.Runs.snoc old.run (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.configure live))
    { q with live := some live } from rfl)
  refine ⟨ran, ?_⟩
  simpa only [List.map_nil, List.append_nil] using
    publicUdpReading_append_layer (step := []) old.kept ⟨_, ran⟩ rfl rfl .nil .nil

end StackGlue.Poll

import StackProofs.Top.Glue.PollUdpColdWildcardArrival
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPullRun
import StackProofs.Top.Glue.PollUdpColdWildcardSync
import StackProofs.Top.Glue.PollUdpRetainedBundleSync
import StackProofs.Top.Glue.PollUdpRetainedBundleArrive

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpUnblock" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem

/-- After a native sync the tracked wildcard is still queued, with one event for its
new check, and the pull history is the old one. -/
theorem ColdWildcardSyncOutcome.pulled_state
    {mem : memory.Memory UM U P Rows Addr}
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {occ : ColdWildcardOccurrence}
    {pos : Nat} {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent}
    {live : UdpLiveCfg}
    (sync : ColdWildcardSyncOutcome mem cfg facts n u l h occ pos phase wcLog live)
    (idle : u.send_error = none) :
    ∃ events wildcard,
      ColdWildcardPulledState mem cfg facts n occ (wcLog ++ [wildcard]) u (l ++ events) h false := by
  cases sync with
  | promotedHeld events _ state =>
    obtain ⟨_, _, queued⟩ := state
    exact ⟨events, _, .queued queued (Or.inr rfl) idle⟩
  | stayedUnchecked events _ _ state =>
    obtain ⟨_, _, queued⟩ := state
    exact ⟨events, _, .queued queued (Or.inl rfl) idle⟩
  | lostFallbackToUnchecked events _ _ state =>
    obtain ⟨_, _, queued⟩ := state
    exact ⟨events, _, .queued queued (Or.inl rfl) idle⟩

/-- Read a native arrival at the actual returned UDP state in either stage. -/
theorem ColdWildcardPulledState.arrive
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} (layerFacts : LayerFactsOf cfg facts)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {marked : Bool} {now : U64} {b : Bl} {a : UdpEffect.TakeArrival}
    (state : ColdWildcardPulledState mem cfg facts n occ wcLog u l h marked)
    (evidence : Udp.Host.udpArrivalEvidence b)
    (native : (UdpTakes mem).arrive u now b = ok (a, u')) :
    ∃ events, a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      ColdWildcardPulledState mem cfg facts n occ wcLog u'
        (l ++ events) (h ++ .below b :: answer a) marked := by
  cases state with
  | queued state phaseReady idle =>
    obtain ⟨ev, _, _, _, _, _, _, _, noHold, hands, read, _, out⟩ :=
      coldWildcardAdmission_arrive_of_run storage layerFacts phaseReady state evidence native
    exact ⟨_, noHold, hands, .queued out phaseReady (read.sendError.1.trans idle)⟩
  | refused state =>
    obtain ⟨a₁, u₁, _, events, returned, noHold, hands, out, _⟩ :=
      state.arrive (Lawful.of_chain storage.metas) (Lawful.of_chain storage.payload)
        (udpRowsOkOfLawful storage.rows) layerFacts now b evidence
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (returned.symm.trans native))
    exact ⟨events, noHold, hands, .refused out⟩

/-- The native unblock write only clears deferrals and retains the current
ordinary and wildcard observations. -/
theorem ColdWildcardPulledState.unblocked
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts}
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {marked : Bool}
    (state : ColdWildcardPulledState mem cfg facts n occ wcLog u l h marked)
    (native : (UdpUnblock mem) u = ok u') :
    ColdWildcardPulledState mem cfg facts n occ wcLog u' l h marked := by
  cases state with
  | queued state phaseReady idle =>
    obtain ⟨_, returned, out, sendError⟩ := state.unblocked_step storage.rows phaseReady
    cases Library.ok_inj (returned.symm.trans native)
    exact .queued out phaseReady (sendError.trans idle)
  | refused state =>
    obtain ⟨_, returned, out, _⟩ := state.unblocked_step (udpRowsOkOfLawful storage.rows)
    cases Library.ok_inj (returned.symm.trans native)
    exact .refused out

#print axioms ColdWildcardSyncOutcome.pulled_state
#print axioms ColdWildcardPulledState.arrive
#print axioms ColdWildcardPulledState.unblocked

end StackGlue.Poll

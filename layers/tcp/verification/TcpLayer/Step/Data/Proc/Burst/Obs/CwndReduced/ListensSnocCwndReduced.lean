import RttSpec
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.LastCall
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.RecReadsSnocLastCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

theorem cwndReduced_endpoint_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (signal : congestionSignal a tr = true) :
    dupAcks a (tr ++ [.wire (.cwndReduced t)]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.wire (.cwndReduced t)]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.wire (.cwndReduced t)]) = lossEpisode a tr ∧
    sackedBlocksSinceRto a (tr ++ [.wire (.cwndReduced t)]) = sackedBlocksSinceRto a tr ∧
    congestionNow (tr ++ [.wire (.cwndReduced t)]) = congestionNow tr ∧
    sendStream (tr ++ [.wire (.cwndReduced t)]) = sendStream tr ∧
    written (tr ++ [.wire (.cwndReduced t)]) = written tr ∧
    sentNew a (tr ++ [.wire (.cwndReduced t)]) = sentNew a tr ∧
    receivedStream (tr ++ [.wire (.cwndReduced t)]) = receivedStream tr ∧
    lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = some (sentNew a tr) ∧
    reducedThisWindow a (tr ++ [.wire (.cwndReduced t)]) = true ∧
    nagleOn cfg (tr ++ [.wire (.cwndReduced t)]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.wire (.cwndReduced t)]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.wire (.cwndReduced t)]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.wire (.cwndReduced t)]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.wire (.cwndReduced t)]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.wire (.cwndReduced t)]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.wire (.cwndReduced t)]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.wire (.cwndReduced t)]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.wire (.cwndReduced t)]) = openedPassively tr ∧
    listening (tr ++ [.wire (.cwndReduced t)]) = listening tr ∧
    (tr ++ [Entry.wire (.cwndReduced t)]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.wire (.cwndReduced t)]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [.wire (.cwndReduced t)]) reopened = connectionLive a tr reopened := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.wire (.cwndReduced t)]) f = lastCall tr f :=
    fun f => lastCall_snoc_of_none tr _ f trivial
  have hsn : sentNew a (tr ++ [.wire (.cwndReduced t)]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  have hss : sendStream (tr ++ [.wire (.cwndReduced t)]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = some (sentNew a tr) := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, signal, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, hss, ?_, hsn, ?_, hlro, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl
  · rw [sackedBlocksSinceRto_snoc]; rfl
  · unfold congestionNow; simp
  · unfold written; rw [hss]
  · unfold receivedStream; rw [List.filterMap_append]; simp
  · unfold reducedThisWindow; rw [hlro, hsn]; simp
  · simp only [nagleOn, settingsNow, hlc]
  · simp only [cubicOn, Settings.read, hlc]
  · simp only [r2Now, settingsNow, hlc]
  · simp only [userTimeoutNow, Settings.read, hlc]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening
    rw [hlc, proj_snoc_cwndReduced, ended_snoc_cwndReduced, peerSyn_snoc_cwndReduced, ourSyns_snoc_cwndReduced]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]
  · unfold connectionLive
    rw [List.any_append, proj_snoc_cwndReduced, ended_snoc_cwndReduced, phase_snoc_cwndReduced]
    simp [Entry.openCall]

theorem listens_snoc_cwndReduced (l : List (Ev Message)) (t : Nat) :
    listens (l ++ [.entry (.wire (.cwndReduced t))]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_of_none _ _ _ trivial]

#print axioms cwndReduced_endpoint_obs

#print axioms listens_snoc_cwndReduced

end TcpLayerTopDataProcBurstObs

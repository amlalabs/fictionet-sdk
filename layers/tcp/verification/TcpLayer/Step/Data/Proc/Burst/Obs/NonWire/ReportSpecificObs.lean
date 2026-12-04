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
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

/-! # TcpLayerTopDataProcBurstObs: observers for the non-wire reaction entries (.rtt, .congestion, .report) -/

/-! ## Non-wire reaction entries (`IsNonWireReactEntry`: `.rtt`, `.congestion`, `.report`) -/

theorem nonWireReact_common_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (e : Entry Message)
    (he : IsNonWireReactEntry e) :
    proj (tr ++ [e]) = proj tr ∧
    dupAcks a (tr ++ [e]) = dupAcks a tr ∧
    lossEpisode a (tr ++ [e]) = lossEpisode a tr ∧
    sackedBlocksSinceRto a (tr ++ [e]) = sackedBlocksSinceRto a tr ∧
    sendStream (tr ++ [e]) = sendStream tr ∧
    written (tr ++ [e]) = written tr ∧
    sentNew a (tr ++ [e]) = sentNew a tr ∧
    receivedStream (tr ++ [e]) = receivedStream tr ∧
    nagleOn cfg (tr ++ [e]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [e]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [e]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [e]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [e]) = openedPassively tr ∧
    listening (tr ++ [e]) = listening tr ∧
    (tr ++ [e]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [e]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [e]) reopened = connectionLive a tr reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isNonWireReact_event?_none he)
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [e]) f = lastCall tr f := fun f =>
    lastCall_snoc_of_none tr e f (by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
  have hss : sendStream (tr ++ [e]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have hsn : sentNew a (tr ++ [e]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hproj, ?_, ?_, ?_, hss, ?_, hsn, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rw [sackedBlocksSinceRto_snoc]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · unfold written; rw [hss]
  · unfold receivedStream; rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · simp only [nagleOn, settingsNow, hlc]
  · simp only [cubicOn, Settings.read, hlc]
  · simp only [r2Now, settingsNow, hlc]
  · simp only [userTimeoutNow, Settings.read, hlc]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening; rw [hlc, hproj]
  · rw [List.any_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.closeCall]
  · rw [List.any_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.abortCall]
  · unfold connectionLive; rw [List.any_append, hproj]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.openCall]

theorem rtt_specific_obs (a : Agreed) (tr : List (Entry Message)) (t r : Nat) :
    congestionNow (tr ++ [.rtt t r]) = congestionNow tr ∧
    inRecovery a (tr ++ [.rtt t r]) = inRecovery a tr ∧
    lastReductionOffset a (tr ++ [.rtt t r]) = lastReductionOffset a tr ∧
    reducedThisWindow a (tr ++ [.rtt t r]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.rtt t r]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  have hproj : proj (tr ++ [.rtt t r]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.rtt t r]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  refine ⟨by unfold congestionNow; simp, by unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl,
    hlro, ?_⟩
  unfold reducedThisWindow; rw [hlro, hproj, hsn]

theorem report_specific_obs (a : Agreed) (tr : List (Entry Message)) (t : Nat) (rep : Report) :
    congestionNow (tr ++ [.report t rep]) = congestionNow tr ∧
    inRecovery a (tr ++ [.report t rep]) = inRecovery a tr ∧
    lastReductionOffset a (tr ++ [.report t rep]) = lastReductionOffset a tr ∧
    reducedThisWindow a (tr ++ [.report t rep]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.report t rep]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  have hproj : proj (tr ++ [.report t rep]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.report t rep]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  refine ⟨by unfold congestionNow; simp, by unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl,
    hlro, ?_⟩
  unfold reducedThisWindow; rw [hlro, hproj, hsn]

#print axioms nonWireReact_common_obs

#print axioms rtt_specific_obs

#print axioms report_specific_obs

end TcpLayerTopDataProcBurstObs

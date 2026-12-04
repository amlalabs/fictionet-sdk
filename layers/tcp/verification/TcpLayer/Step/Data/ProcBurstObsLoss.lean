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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopDataProcBurstObs: observers for .lossDetected -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

/-! ## `.lossDetected t y` observers -/

theorem lossDetected_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (t : Nat) (y : UInt32) :
    proj (tr ++ [.lossDetected t y]) = proj tr ∧
    dupAcks a (tr ++ [.lossDetected t y]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.lossDetected t y]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.lossDetected t y]) =
      (match (lossEpisode a tr).1 with
       | some _ => lossEpisode a tr
       | none =>
         let st := sndState a (proj tr)
         (some { recover := st.nxt, segments := outstandingSegments a tr,
                 flight := if st.iss.isSome then (st.nxt - st.una).toNat else 0 },
          (lossEpisode a tr).2)) ∧
    sackedBlocksSinceRto a (tr ++ [.lossDetected t y]) = sackedBlocksSinceRto a tr ∧
    congestionNow (tr ++ [.lossDetected t y]) = congestionNow tr ∧
    sendStream (tr ++ [.lossDetected t y]) = sendStream tr ∧
    written (tr ++ [.lossDetected t y]) = written tr ∧
    sentNew a (tr ++ [.lossDetected t y]) = sentNew a tr ∧
    receivedStream (tr ++ [.lossDetected t y]) = receivedStream tr ∧
    lastReductionOffset a (tr ++ [.lossDetected t y]) = some (sentNew a tr) ∧
    reducedThisWindow a (tr ++ [.lossDetected t y]) = true ∧
    nagleOn cfg (tr ++ [.lossDetected t y]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.lossDetected t y]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.lossDetected t y]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.lossDetected t y]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.lossDetected t y]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.lossDetected t y]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.lossDetected t y]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.lossDetected t y]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.lossDetected t y]) = openedPassively tr ∧
    listening (tr ++ [.lossDetected t y]) = listening tr ∧
    (tr ++ [Entry.lossDetected t y]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.lossDetected t y]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [.lossDetected t y]) reopened = connectionLive a tr reopened := by
  have hproj : proj (tr ++ [.lossDetected t y]) = proj tr := proj_snoc_none tr _ rfl
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.lossDetected t y]) f = lastCall tr f :=
    fun f => lastCall_snoc_of_none tr _ f trivial
  have hss : sendStream (tr ++ [.lossDetected t y]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  have hsn : sentNew a (tr ++ [.lossDetected t y]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.lossDetected t y]) = some (sentNew a tr) := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  refine ⟨hproj, ?_, ?_, ?_, ?_, ?_, hss, ?_, hsn, ?_, hlro, ?_,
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
  · unfold listening; rw [hlc, hproj]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]
  · unfold connectionLive; rw [List.any_append, hproj]; simp [Entry.openCall]

theorem listens_snoc_lossDetected (l : List (Ev Message)) (t : Nat) (y : UInt32) :
    listens (l ++ [.entry (.lossDetected t y)]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_of_none _ _ _ trivial]

#print axioms lossDetected_obs

#print axioms listens_snoc_lossDetected

end TcpLayerTopDataProcBurstObs

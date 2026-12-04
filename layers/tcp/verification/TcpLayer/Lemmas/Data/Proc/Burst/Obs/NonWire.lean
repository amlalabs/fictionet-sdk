import TcpLayer.Lemmas.Data.Rfc.Loss.Host
import TcpLayer.Lemmas.Data.Rfc.Tick
import TcpLayer.Lemmas.Data.Proc.Snd
import RttSpec
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.LastCall
/-! # TcpLayerTopDataProcBurstObs: observers for the non-wire reaction entries (.rtt, .congestion, .report) -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost TcpLayerTopDataRfcTick
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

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

theorem congestion_specific_obs (a : Agreed) (tr : List (Entry Message)) (t : Nat) (c : CongestionVars) :
    congestionNow (tr ++ [.congestion t c]) = some c ∧
    inRecovery a (tr ++ [.congestion t c]) = (inRecovery a tr || fastRetransmitRecord a tr) ∧
    lastReductionOffset a (tr ++ [.congestion t c]) =
      (match congestionNow tr with
       | some pc =>
         let strictDrop := decide (c.cwnd < pc.cwnd) && !isRecoveryDeflation a tr && congestionSignal a tr
         let floorEce := decide (c.cwnd ≤ c.smss) &&
           (match lastTrigger tr with
            | some (j, .received x _) =>
              x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (tr.take j)) &&
                (match lastReductionOffset a tr with
                 | some off => !(decide (ackedStreamOffset a (proj (tr.take j)) < off ∨
                     sentNew a (tr.take j) ≤ off))
                 | none => true)
            | some (_, .timerExpired _) => true
            | _ => false)
         if strictDrop || floorEce then some (sentNew a tr) else lastReductionOffset a tr
       | none => lastReductionOffset a tr) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold congestionNow; simp
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl

theorem reducedThisWindow_snoc_congestion_of_unchanged (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (c : CongestionVars)
    (hunch : lastReductionOffset a (tr ++ [.congestion t c]) = lastReductionOffset a tr) :
    reducedThisWindow a (tr ++ [.congestion t c]) = reducedThisWindow a tr := by
  have hproj : proj (tr ++ [.congestion t c]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.congestion t c]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  unfold reducedThisWindow; rw [hunch, hproj, hsn]

theorem reducedThisWindow_snoc_congestion_of_set (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (c : CongestionVars)
    (hset : lastReductionOffset a (tr ++ [.congestion t c]) = some (sentNew a tr)) :
    reducedThisWindow a (tr ++ [.congestion t c]) = true := by
  have hsn : sentNew a (tr ++ [.congestion t c]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  unfold reducedThisWindow; rw [hset, hsn]; simp

#print axioms nonWireReact_common_obs

#print axioms rtt_specific_obs

#print axioms report_specific_obs

#print axioms congestion_specific_obs

#print axioms reducedThisWindow_snoc_congestion_of_unchanged

#print axioms reducedThisWindow_snoc_congestion_of_set

end TcpLayerTopDataProcBurstObs

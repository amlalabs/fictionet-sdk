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
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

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
            | some (j, .timerExpired _) => !onlyZeroWindowProbeOutstanding a (proj (tr.take j))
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

#print axioms congestion_specific_obs

#print axioms reducedThisWindow_snoc_congestion_of_unchanged

#print axioms reducedThisWindow_snoc_congestion_of_set

end TcpLayerTopDataProcBurstObs

import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataProcRetransObs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTickBurst

variable {Message : Type}

theorem userTimeoutExpiredAt_snoc_timerExpired (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    userTimeoutExpiredAt a (tr ++ [.timerExpired t]) t = userTimeoutExpiredAt a tr t := by
  unfold userTimeoutExpiredAt
  have hproj : proj (tr ++ [.timerExpired t]) = proj tr := proj_snoc_none tr _ rfl
  have hut : userTimeoutNow (tr ++ [.timerExpired t]) = userTimeoutNow tr := by
    unfold userTimeoutNow
    rw [Settings.read_append]
    rfl
  have hobs := retrans_obs_snoc_timerExpired a tr t
  rw [hproj, hut]
  cases userTimeoutNow tr with
  | none => rfl
  | some ms =>
    cases he : earliestOutstanding a (proj tr) with
    | none => rfl
    | some y =>
      dsimp only
      have hout := earliestOutstanding_outstanding a (proj tr) y he
      rw [hobs.2.1 y, hout]
      simp

theorem reactionEnd_timerExpired_lt (tr : List (Entry Message)) (t : Nat)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.timerExpired t]) j < (tr ++ [Entry.timerExpired t]).length := by
  rw [reactionEnd_snoc_nonReaction tr (Entry.timerExpired t) j hj rfl]
  have hle := reactionEnd_le_length tr j hj
  simp; omega

#print axioms userTimeoutExpiredAt_snoc_timerExpired
end TcpLayerTopDataTickBurst

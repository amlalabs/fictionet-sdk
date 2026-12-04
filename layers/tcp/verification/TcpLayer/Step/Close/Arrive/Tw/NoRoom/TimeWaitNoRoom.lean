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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.ArrivePhase3TimeWaitLiveRecords
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopFrame (Fld Obs Part RxQuiet TxQuiet appendOwn_agreed appendOwn_start)
open TcpLayerTopHandshakeSynRecvEndNextResumed (restoredRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwNoRoom

private theorem getElem?_snoc2_lt {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k < l.length) :
    (l ++ [a] ++ [b])[k]? = l[k]? := by
  rw [List.append_assoc, List.getElem?_append_left hk]

private theorem take_snoc2_of_le {α : Type} {l : List α} {a b : α} {k : Nat} (hk : k ≤ l.length) :
    (l ++ [a] ++ [b]).take k = l.take k := by
  rw [List.append_assoc, List.take_append_of_le_length hk]

private theorem lt_of_snoc2 {α : Type} {l : List α} {a b y : α} {k : Nat}
    (hk : (l ++ [a] ++ [b])[k]? = some y) (ha : a ≠ y) (hb : b ≠ y) : k < l.length := by
  have hlt : k < (l ++ [a] ++ [b]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge k l.length with h | h
  · exact h
  · exfalso
    rcases Nat.lt_or_ge k (l.length + 1) with h1 | h1
    · have hk' : k = l.length := by omega
      subst hk'
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)] at hk
      simp at hk
      exact ha hk
    · have hk' : k = l.length + 1 := by omega
      subst hk'
      rw [List.getElem?_append_right (by simp)] at hk
      simp at hk
      exact hb hk

end TcpLayerTopCloseArriveTwNoRoom

namespace TcpLayerTopCloseArriveTwNoRoom

section top
open TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTimeWait

variable {M Bf Rn Rw Ow : Type}

/-- The `time_wait_no_room` input of `TcpLayerTopCloseArrivalRoute.CloseArrivalInputs`
(hole `twNoRoom` of `TcpLayerTopAssemblyDischarges.closeInputs_live`): a selected live
TIME-WAIT row, its deadline not reached, room in the reset ring, and a fresh SYN that
leaves no send room. The native group discard is `arrive_close_transport`'s; the user
timeout is off in TIME-WAIT (`idle_deadlines_exact`), the retransmission timer is clear
(`tw_retransmit_clear`) and the Timestamps offer follows the log (`settings_reads`). -/
theorem time_wait_no_room
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    (phase : IsPhase3Arrival mem s b) :
    ∀ i row hasFin,
      TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → ¬ TcpLayerTopCloseArrivalRoute.TimeWaitArrivalDue s row now →
      s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw row seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0) →
      ArriveObl mem laws config key s l h now b := by
  intro i row hasFin selected state due room noRoom
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel phase (fun unicast => ?_)
  obtain ⟨_, _, _, _, notBefore, _, active⟩ := selected.active
  have timeout : row.user_timeout_at = seq.FAR := by
    have deadlines := notBefore.idle_deadlines_exact i row active.1
    have off : userTimeoutDeadline row = seq.FAR.val := by
      unfold userTimeoutDeadline
      simp [state]
    cases idle : row.idle
    · exact (deadlines.2.2.1 idle).2.1
    · exact UScalar.eq_of_val_eq ((deadlines.2.2.2.1 idle).2.trans off)
  exact arrive_phase3_timeWait_noRoom mem laws config key now b rel selected.target state
    (Bool.eq_false_of_not_eq_true due)
    (by rw [timeout]; exact fun expired => Nat.lt_irrefl _ expired.1)
    unicast (active.2.2.2.tw_retransmit_clear state) noRoom room
    (fun _ _ act => act.2.2.2.settings_reads.1)

#print axioms time_wait_no_room

end top
end TcpLayerTopCloseArriveTwNoRoom

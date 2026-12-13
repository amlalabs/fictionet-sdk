import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Write
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # The congestion history after a size refusal that cuts the path limit

A `pathLimited` event (IP's MMS_S fell, RFC 9293 section 3.7.1) appends IP's
refusal `.sizeRefusal t limit` and `.wire (.pathMtuReduced t limit)` to the
connection's log, and the SMSS the native write leaves is recorded right after
them by `.congestion t current`.
These lemmas carry the row's congestion facts over that suffix: the loss
episode and the loss, ACK and timeout counters read as before
(`size_reduction_loss_episode`, `size_reduction_congestion_counters`), the
congestion history (`size_reduction_congestion_history`) and the row's
`cong_sync` clause (`size_reduction_cong_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopRecoverable
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerSizeRefusal
open TcpLayerScoreboard (ok_inj)

private theorem size_reduction_loss_episode {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) 
    (current : CongestionVars) :
    lossEpisode a (tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit),
      .congestion t current]) = lossEpisode a tr := by
  rw [show tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current] =
      ((tr ++ [.sizeRefusal t limit]) ++ [.wire (.pathMtuReduced t limit)]) ++
        [.congestion t current] by
    simp only [List.append_assoc, List.cons_append, List.nil_append]]
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

/-- Path feedback records no avoidance growth. A strictly smaller window ends
the repair budget, and an unchanged window carries the previous budget. -/
theorem size_reduction_congestion_history {B E : Type}
    {row after : conn.Conn B E} {old next : Inc Msg} {t limit : Nat}
    {previous current : CongestionVars}
    (history : rowCongestionHistory row old)
    (log : entries next.log = entries old.log ++
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current])
    (agreement : next.agreed = old.agreed)
    (oldRecord : congestionNow (entries old.log) = some previous)
    (oldWindow : previous.cwnd = row.congestion.cwnd.val)
    (newWindow : current.cwnd = after.congestion.cwnd.val)
    (window : after.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (threshold : after.congestion.ssthresh.val ≤ row.congestion.ssthresh.val)
    (send : after.send = row.send) (state : after.state = row.state)
    (round : after.congestion.round_end = row.congestion.round_end)
    (lossStart : after.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (lossEnd : after.send_cold.prev_loss_end = row.send_cold.prev_loss_end) :
    rowCongestionHistory after next := by
  obtain ⟨oldLoss, avoidance, repair⟩ := history
  let suffix : List (Entry Msg) :=
    [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current]
  let trace := entries old.log
  let refused := trace ++ [Entry.sizeRefusal t limit]
  let feedback := refused ++ [Entry.wire (.pathMtuReduced t limit)]
  have whole : trace ++ suffix = feedback ++ [.congestion t current] := by
    simp only [feedback, refused, suffix, List.append_assoc, List.cons_append, List.nil_append]
  have previousRead : congestionNow feedback = some previous := by
    unfold feedback refused
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact oldRecord
  have beforeCongestion : (trace ++ suffix).take (trace.length + 2) = feedback := by
    have index : trace.length + 2 = feedback.length := by simp [feedback, refused]
    rw [whole, index, List.take_left' rfl]
  have nonincrease : current.cwnd ≤ previous.cwnd := by
    rwa [newWindow, oldWindow]
  refine ⟨?_, ?_, ?_⟩
  · unfold rowPreviousLoss
    rw [agreement, log, size_reduction_loss_episode, send, lossStart, lossEnd]
    exact oldLoss
  · unfold rowAvoidanceHistory at avoidance ⊢
    simp only [agreement, log, ← show suffix =
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current] from rfl,
      send, round]
    intro i tx more _ sent stream y lower upper occupied hstay
    have oldIndex : i < trace.length := by
      by_contra outside
      change ¬ i < (entries old.log).length at outside
      rw [List.getElem?_append_right (by omega)] at sent
      have mem := List.mem_of_getElem? sent
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h <;> cases h
    rw [List.getElem?_append_left oldIndex] at sent
    rw [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] at stream
    have bound := avoidance i tx more oldIndex sent stream y lower upper occupied (stay_of_prefix (by simp) hstay)
    dsimp only at bound ⊢
    constructor <;> intro h
    all_goals
      first
      | refine Eq.trans ?_ (bound.1 h)
      | refine Nat.le_trans ?_ ((bound.2 h).trans
          (TcpLayerTopTimersTickRtoRmiLog.maxSmssInRange_append_ge trace suffix i))
        apply Nat.le_of_eq
      simp only [List.length_append]
      apply repairHist_sum_append
      · intro k before
        rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
      · intro k lower upper
        change trace.length ≤ k at lower
        change k < trace.length + suffix.length at upper
        rw [List.getElem?_append_right lower]
        have short : suffix.length = 3 := rfl
        have index : k - trace.length = 0 ∨ k - trace.length = 1 ∨ k - trace.length = 2 := by
          omega
        rcases index with first | second | last
        · rw [first]
          rfl
        · rw [second]
          rfl
        · have atCongestion : k = trace.length + 2 := by omega
          rw [last, atCongestion, beforeCongestion, previousRead]
          change (if _ then current.cwnd - previous.cwnd else 0) = 0
          rw [Nat.sub_eq_zero_of_le nonincrease, ite_self]
  · have noRepair (j : Nat) (x : Rx) (m : RecvMore) (found : suffix[j]? = some (.received x m)) :
        repairs old.agreed ((trace ++ suffix).take (trace.length + j)) x = false := by
      have mem := List.mem_of_getElem? found
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h <;> cases h
    by_cases cut : current.cwnd < previous.cwnd
    · exact rowRepairHistory_of_cut suffix log agreement (.sizeRefusal t limit) rfl rfl 2 t current previous rfl
        (beforeCongestion.symm ▸ previousRead) cut noRepair
    · refine rowRepairHistory_append suffix repair log agreement threshold ?_ (Or.inl (congrArg UScalar.val round))
        (by rw [send]) (by rw [send]) (by rw [state]; exact id) noRepair ?_
      · rw [← oldWindow, ← newWindow]
        exact Nat.le_of_not_gt cut
      · intro j time cv pc found prior
        match j with
        | 0 => simp [suffix] at found
        | 1 => simp [suffix] at found
        | 2 =>
          simp only [suffix, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Entry.congestion.injEq] at found
          obtain ⟨_, rfl⟩ := found
          rw [beforeCongestion, previousRead] at prior
          obtain rfl := Option.some.inj prior
          exact nonincrease
        | j + 3 => simp [suffix] at found


/-- Pure feedback and its congestion record leave the loss, ACK and timeout
counters alone. The path event is itself a non-reaction trigger. -/
private theorem size_reduction_congestion_counters {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) 
    (current : CongestionVars) :
    let after := tr ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current]
    dupAcks a after = dupAcks a tr ∧
      inRecovery a after = inRecovery a tr ∧
      rtoRecoveryPoint a after = rtoRecoveryPoint a tr := by
  let path : Entry M := .wire (.pathMtuReduced t limit)
  let refused := tr ++ [Entry.sizeRefusal t limit]
  let feedback := refused ++ [path]
  have whole : tr ++ [.sizeRefusal t limit, path, .congestion t current] =
      feedback ++ [.congestion t current] := by
    simp only [feedback, refused, List.append_assoc, List.cons_append, List.nil_append]
  have notFast : fastRetransmitRecord a feedback = false := by
    have trigger := lastTrigger_of_getLast
      (tr := feedback) (e := path) (by simp [feedback]) (show path.isReaction = false from rfl)
    unfold fastRetransmitRecord
    rw [trigger]
  dsimp only
  change dupAcks a (tr ++ [.sizeRefusal t limit, path, .congestion t current]) = _ ∧
    inRecovery a (tr ++ [.sizeRefusal t limit, path, .congestion t current]) = _ ∧
    rtoRecoveryPoint a (tr ++ [.sizeRefusal t limit, path, .congestion t current]) = _
  rw [whole]
  refine ⟨?_, ?_, ?_⟩
  · unfold dupAcks feedback refused
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion, notFast, Bool.or_false]
    unfold inRecovery feedback refused
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · unfold rtoRecoveryPoint feedback refused
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl

/-- The native path write changes only path and segment limits, the congestion
window, and readiness. Its log appends the selected path event and the exact
congestion record while retaining the earlier loss and send history. -/
theorem size_reduction_cong_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat} {current : CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool} {stored : flight.Flight E}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row old)
    (shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss },
      flight := stored })
    (log : entries next.log = entries old.log ++
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current])
    (agreement : next.agreed = old.agreed)
    (record : current.cwnd = after.congestion.cwnd.val ∧
      current.ssthresh = after.congestion.ssthresh.val ∧ current.smss = after.congestion.mss.val)
    (window : after.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (segment : after.congestion.mss.val ≤ row.congestion.mss.val)
    (fits : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      after.agreed.send_mss.val ≤ after.congestion.mss.val) :
    TcpLayerTopFrame.Fld.holds deviceMtu lwB lwE l' nm after next .cong_sync := by
  change HasFourTuple after.state → established next.agreed next.proto = true → _
  intro four connected
  have oldFour : HasFourTuple row.state := by simpa only [shape] using four
  have quiet : TcpProtoSpec.Progress.Quiet (.pathMtuReduced t limit) := ⟨rfl, rfl⟩
  have protocol : next.proto = old.proto ++ [.pathMtuReduced t limit] := by
    change proj (entries next.log) = proj (entries old.log) ++ _
    rw [log, TcpLayerTopDataRfc.proj_append]
    rfl
  have oldConnected : established old.agreed old.proto = true := by
    rw [agreement, protocol] at connected
    unfold established at connected
    rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet] at connected
    exact connected
  obtain ⟨⟨previous, prior, previousWindow, _, _⟩, oldFits, oldLimit, dupLarge, dupSmall,
    recovery, recoveryEpisode, episode, rtoPoint, ackWindow, ackValue, history⟩ :=
    matched.cong_sync oldFour oldConnected
  let suffix : List (Entry Msg) :=
    [.sizeRefusal t limit, .wire (.pathMtuReduced t limit), .congestion t current]
  have noSent : ∀ e ∈ suffix, ∀ tx more, e ≠ .sent tx more := by
    intro e mem tx more found
    subst e
    simp [suffix] at mem
  have counters := size_reduction_congestion_counters old.agreed (entries old.log) t limit current
  have loss := size_reduction_loss_episode old.agreed (entries old.log) t limit current
  have receives : rxs next.proto = rxs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.rxs_quiet quiet _
  have currentRead : congestionNow (entries next.log) = some current := by
    rw [log, show entries old.log ++ suffix =
        (entries old.log ++ [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]) ++
          [.congestion t current] by
      simp only [suffix, List.append_assoc, List.cons_append, List.nil_append]]
    exact TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _
  refine ⟨⟨current, currentRead, record⟩, fits oldFits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have network : after.ends = row.ends := by rw [shape]
    have stamped : after.agreed.stamps = row.agreed.stamps := by rw [shape]
    rw [agreement, network, stamped]
    exact Nat.le_trans segment oldLimit
  · simpa only [shape, agreement, log, counters.1] using dupLarge
  · simpa only [shape, agreement, log, counters.1] using dupSmall
  · simpa only [shape, agreement, log, counters.2.1, loss] using recovery
  · simpa only [agreement, log, counters.2.1, loss] using recoveryEpisode
  · intro ep found
    rw [agreement, log, loss] at found
    obtain ⟨recover, flight, una, maximum, budget, last, count⟩ := episode ep found
    rw [shape, agreement, log]
    exact ⟨recover, flight, una, maximum, budget, round_part_append (es := suffix) noSent
      last count (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  · simpa only [shape, agreement, log, counters.2.2] using rtoPoint
  · simpa only [shape, receives] using ackWindow
  · simpa only [shape, receives] using ackValue
  · exact size_reduction_congestion_history history log agreement prior previousWindow record.1 window
      (by rw [shape]) (by rw [shape]) (by rw [shape])
      (by rw [shape]) (by rw [shape]) (by rw [shape])


end TcpLayerSizeRefusal

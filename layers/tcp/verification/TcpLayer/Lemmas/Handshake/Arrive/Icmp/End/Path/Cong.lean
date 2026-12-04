import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Quoted
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.MatchedQuiet
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.ReportOn
import TcpLayer.Step.Handshake.ArriveIcmp.PathMtu
import TcpLayer.Lemmas.Close.Pull.Step
import TcpLayer.Lemmas.Data.Reclaim
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Blocked
import TcpLayer.Lemmas.Handshake.SynRecv.Close.Step
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.NoReduce
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Data.HostBurst
import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared
/-! # TcpLayerTopHandshakeArriveIcmpEnd: loss episode, congestion history and counters, cong_sync and CUBIC bounds after the path reduction -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

private theorem path_reduction_loss_episode {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : CongestionVars) :
    lossEpisode a (tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]) =
      lossEpisode a tr := by
  rw [show tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current] =
      ((tr ++ [.icmp t error]) ++ [.wire (.pathMtuReduced t limit)]) ++ [.congestion t current] by
    simp only [List.append_assoc, List.cons_append, List.nil_append]]
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

/-- Path feedback records no avoidance growth. A strictly smaller window ends
the repair budget, and an unchanged window carries the previous budget. -/
theorem path_reduction_congestion_history {B E : Type}
    {row after : conn.Conn B E} {old next : Inc Msg} {t limit : Nat}
    {error : IcmpError Msg} {previous current : CongestionVars}
    (history : rowCongestionHistory row old)
    (log : entries next.log = entries old.log ++
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current])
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
    [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
  let trace := entries old.log
  let feedback := (trace ++ [Entry.icmp t error]) ++ [Entry.wire (.pathMtuReduced t limit)]
  have whole : trace ++ suffix = feedback ++ [.congestion t current] := by
    simp only [feedback, suffix, List.append_assoc, List.cons_append, List.nil_append]
  have previousRead : congestionNow feedback = some previous := by
    unfold feedback
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]
    exact oldRecord
  have beforeCongestion : (trace ++ suffix).take (trace.length + 2) = feedback := by
    have index : trace.length + 2 = feedback.length := by simp [feedback]
    rw [whole, index, List.take_left' rfl]
  have nonincrease : current.cwnd ≤ previous.cwnd := by
    rwa [newWindow, oldWindow]
  refine ⟨?_, ?_, ?_⟩
  · unfold rowPreviousLoss
    rw [agreement, log, path_reduction_loss_episode, send, lossStart, lossEnd]
    exact oldLoss
  · unfold rowAvoidanceHistory at avoidance ⊢
    simp only [agreement, log, ← show suffix =
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current] from rfl, send, round]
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
        have index : k - trace.length = 0 ∨ k - trace.length = 1 ∨ k - trace.length = 2 := by omega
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
    · exact rowRepairHistory_of_cut suffix log agreement (.icmp t error) rfl rfl 2 t current previous rfl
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

#print axioms path_reduction_congestion_history

/-- Pure feedback and its congestion record leave the loss, ACK and timeout
counters alone. The path event is itself a non-reaction trigger. -/
private theorem path_reduction_congestion_counters {M : Type}
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (error : IcmpError M)
    (current : CongestionVars) :
    let after := tr ++ [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
    dupAcks a after = dupAcks a tr ∧
      inRecovery a after = inRecovery a tr ∧
      rtoRecoveryPoint a after = rtoRecoveryPoint a tr := by
  let path : Entry M := .wire (.pathMtuReduced t limit)
  let feedback := (tr ++ [Entry.icmp t error]) ++ [path]
  have whole : tr ++ [.icmp t error, path, .congestion t current] = feedback ++ [.congestion t current] := by
    simp only [feedback, List.append_assoc, List.cons_append, List.nil_append]
  have notFast : fastRetransmitRecord a feedback = false := by
    have trigger := lastTrigger_of_getLast
      (tr := feedback) (e := path) (by simp [feedback]) (show path.isReaction = false from rfl)
    unfold fastRetransmitRecord
    rw [trigger]
  dsimp only
  change dupAcks a (tr ++ [.icmp t error, path, .congestion t current]) = _ ∧
    inRecovery a (tr ++ [.icmp t error, path, .congestion t current]) = _ ∧
    rtoRecoveryPoint a (tr ++ [.icmp t error, path, .congestion t current]) = _
  rw [whole]
  refine ⟨?_, ?_, ?_⟩
  · unfold dupAcks feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion, notFast, Bool.or_false]
    unfold inRecovery feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · unfold rtoRecoveryPoint feedback
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl

/-- The native path write changes only path and segment limits, the congestion
window, and readiness. Its log appends the selected path event and the exact
congestion record while retaining the earlier loss and send history. -/
theorem path_reduction_cong_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {old next : Inc Msg}
    {error : IcmpError Msg} {t limit : Nat} {current : CongestionVars}
    {pathMss sendMss congestionMss congestionWindow : U64} {owes : Bool}
    (matched : RowMatchesInc lwB lwE l nm row old)
    (shape : after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := sendMss },
      incarnation.send_cold := { row.send_cold with path_mss := pathMss },
      incarnation.congestion := { row.congestion with cwnd := congestionWindow, mss := congestionMss } })
    (log : entries next.log = entries old.log ++
      [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current])
    (agreement : next.agreed = old.agreed)
    (record : current.cwnd = after.congestion.cwnd.val ∧
      current.ssthresh = after.congestion.ssthresh.val ∧ current.smss = after.congestion.mss.val)
    (window : after.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (segment : after.congestion.mss.val ≤ row.congestion.mss.val)
    (fits : row.agreed.send_mss.val ≤ row.congestion.mss.val →
      after.agreed.send_mss.val ≤ after.congestion.mss.val) :
    TcpLayerTopFrame.Fld.holds lwB lwE l' nm after next .cong_sync := by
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
    [.icmp t error, .wire (.pathMtuReduced t limit), .congestion t current]
  have noSent : ∀ e ∈ suffix, ∀ tx more, e ≠ .sent tx more := by
    intro e mem tx more found
    subst e
    simp [suffix] at mem
  have counters := path_reduction_congestion_counters old.agreed (entries old.log) t limit error current
  have loss := path_reduction_loss_episode old.agreed (entries old.log) t limit error current
  have receives : rxs next.proto = rxs old.proto := by
    rw [protocol]
    exact TcpProtoSpec.Progress.rxs_quiet quiet _
  have currentRead : congestionNow (entries next.log) = some current := by
    rw [log, show entries old.log ++ suffix =
        (entries old.log ++ [.icmp t error, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current] by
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
  · exact path_reduction_congestion_history history log agreement prior previousWindow record.1 window
      (by rw [shape]) (by rw [shape]) (by rw [shape])
      (by rw [shape]) (by rw [shape]) (by rw [shape])

#print axioms path_reduction_cong_sync

theorem cubic_bounds_after_path_report {M : Type}
    (a : Agreed) (tr : List (Entry M)) (icmpAt reportAt : Nat) (err : IcmpError M)
    (path : Event) (prior recorded : CongestionVars)
    (read : congestionNow tr = some prior) (cwnd : recorded.cwnd = prior.cwnd) :
    cubicCaBounds a (((tr ++ [.icmp icmpAt err]) ++ [.wire path]) ++
      [.congestion reportAt recorded]) = cubicCaBounds a tr := by
  have pathRead : congestionNow ((tr ++ [.icmp icmpAt err]) ++ [.wire path]) = some prior := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong
        (tr ++ [.icmp icmpAt err]) (.wire path) (fun _ _ => nofun) (fun _ _ => nofun),
      TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong
        tr (.icmp icmpAt err) (fun _ _ => nofun) (fun _ _ => nofun)]
    exact read
  have reportKept : cubicCaBounds a (((tr ++ [.icmp icmpAt err]) ++ [.wire path]) ++
      [.congestion reportAt recorded]) = cubicCaBounds a ((tr ++ [.icmp icmpAt err]) ++ [.wire path]) := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [pathRead, cwnd, Nat.lt_irrefl, ↓reduceIte]
  rw [reportKept, cubicCaBounds_snoc_quiet a (tr ++ [.icmp icmpAt err]) (.wire path)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun),
    cubicCaBounds_snoc_quiet a tr (.icmp icmpAt err)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)]

end TcpLayerTopHandshakeArriveIcmpEnd

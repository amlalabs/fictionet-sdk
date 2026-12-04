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
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.RouteFree
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Shared
/-! # TcpLayerTopHandshakeArriveIcmpEnd: the native effect of a selected TooBig and the congestion record after the path reduction -/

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

/-- Read the selected native PMTU write and separate it from the optional congestion window rescale. -/
theorem selected_too_big_native_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row reduced after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced)
    (capped : if reduced.congestion.mss < row.congestion.mss ∧
        reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
        ∃ cwnd : U64,
          cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
            after = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
        else after = reduced) :
    (reduced = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
      PathMtuWrite row reduced reported.val
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
        (match row.agreed.stamps with | .Off => 0 | .On => 12)) ∧
    after.reports = row.reports ∧ after.state = row.state ∧ after.ends = row.ends ∧
    after.send = row.send ∧ after.soft_error = row.soft_error ∧
    after.agreed = reduced.agreed ∧ after.send_cold = reduced.send_cold ∧
    after.congestion.mss = reduced.congestion.mss ∧ (row.owes = true → after.owes = true) ∧
    (row.state ≠ .SynReceived → after.congestion.cwnd.val ≤ row.congestion.cwnd.val) ∧
    after.congestion.ssthresh = row.congestion.ssthresh ∧
    after.congestion.mss.val ≤ row.congestion.mss.val := by
  obtain ⟨computed, run, observed⟩ := path_mtu_exact_spec bR bM eR eM row mtu total ihl
  have same := ok_inj (run.symm.trans path)
  subst computed
  have stable : reduced.reports = row.reports ∧ reduced.state = row.state ∧
      reduced.ends = row.ends ∧ reduced.send = row.send ∧ reduced.soft_error = row.soft_error ∧
      (row.owes = true → reduced.owes = true) ∧
      reduced.congestion.cwnd.val ≤ row.congestion.cwnd.val ∧
      reduced.congestion.ssthresh = row.congestion.ssthresh ∧
      reduced.congestion.mss.val ≤ row.congestion.mss.val := by
    rcases observed with rfl | ⟨_, _, write⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, id, Nat.le_refl _, rfl, Nat.le_refl _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, mssBound, _, _, keepOwed, window, shape⟩ := write
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, window.cwnd_le, ?_, ?_⟩ <;> rw [shape]
      · exact keepOwed
      · exact mssBound
  obtain ⟨reports, state, ends, send, soft, owes, window, threshold, mssBound⟩ := stable
  refine ⟨observed, ?_⟩
  split at capped
  · rename_i adjusted
    obtain ⟨cwnd, scaled, rfl⟩ := capped
    have smaller : reduced.congestion.mss.val < row.congestion.mss.val := adjusted.1
    have positive : 0 < row.congestion.mss.val := Nat.zero_lt_of_lt smaller
    have shrunk (_notSyn : row.state ≠ .SynReceived) : cwnd.val ≤ row.congestion.cwnd.val := by
      calc
        cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val /
            row.congestion.mss.val := scaled
        _ ≤ reduced.congestion.cwnd.val * row.congestion.mss.val /
            row.congestion.mss.val :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt smaller))
        _ ≤ row.congestion.cwnd.val := by
          rwa [Nat.mul_comm, Nat.mul_div_cancel_left _ positive]
    exact ⟨reports, state, ends, send, soft, rfl, rfl, rfl, owes, shrunk, threshold, mssBound⟩
  · subst after
    exact ⟨reports, state, ends, send, soft, rfl, rfl, rfl, owes,
      (fun _ => window), threshold, mssBound⟩

theorem path_reduction_no_congestion_before_established {M Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {t limit : Nat} {ie : IcmpError M}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (preEstablished : established a (proj tr) ≠ true) :
    congestionNow (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) = none := by
  have pending : established a (proj tr) = false := Bool.eq_false_iff.mpr preEstablished
  have noneBefore := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
    trace.congestion_records pending tr.length
  rw [List.take_length] at noneBefore
  rw [show tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] =
    (tr ++ [.icmp t ie]) ++ [.wire (.pathMtuReduced t limit)] by simp [List.append_assoc]]
  rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h),
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intros; intro h; cases h)
      (by intros; intro h; cases h)]
  exact noneBefore

#print axioms path_reduction_no_congestion_before_established

theorem congestion_record_after_path_reduction {M : Type}
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M))
    (t limit : Nat) (ie : IcmpError M) (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd) (threshold : current.ssthresh ≤ previous.ssthresh)
    (smssCapOk : current.smss ≤ smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]))
    (smss : current.smss ≤ previous.smss) :
    CongestionRecordOk cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) current := by
  let afterIcmp := tr ++ [Entry.icmp t ie]
  let reduction : Entry M := .wire (.pathMtuReduced t limit)
  have shape : tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] = afterIcmp ++ [reduction] := by
    simp [afterIcmp, reduction, List.append_assoc]
  have previousAt : congestionNow (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) = some previous := by
    rw [shape, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.congestion time fields at h
        cases h)
      (fun time fields h => by
        change Entry.wire (.pathMtuReduced t limit) = Entry.idleRestart time fields at h
        cases h)]
    exact (TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong tr (.icmp t ie)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans before
  have trigger : lastTrigger (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) =
      some (afterIcmp.length, reduction) := by
    rw [shape]
    exact TcpLayerTopDataProcTail.lastTrigger_append_head_react afterIcmp reduction [] rfl
      (fun _ h => by cases h)
  have tail : (tr ++ [Entry.icmp t ie, Entry.wire (.pathMtuReduced t limit)]).drop
      (afterIcmp.length + 1) = [] := by
    rw [shape]
    exact TcpLayerTopDataProcTail.drop_append_head_react afterIcmp reduction []
  refine ⟨?_, smssCapOk, ?_⟩
  · unfold CongestionStepOk
    rw [previousAt]
    refine ⟨Or.inl threshold, ?_⟩
    rw [trigger]
    dsimp only
    rw [tail]
    exact ⟨window, threshold⟩
  · intro old known
    have same := Option.some.inj (known.symm.trans previousAt)
    subst old
    exact Or.inl smss

theorem path_reduction_congestion_trace {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (t limit : Nat) (ie : IcmpError M)
    (previous current : CongestionVars)
    (before : congestionNow tr = some previous)
    (window : current.cwnd ≤ previous.cwnd)
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (record : CongestionRecordOk (cfgOf secret) net a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) current)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened)
    (pending : NoPendingEndpointObligations cfg a
      (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) reopened) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      ((tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened ∧
    NoPendingEndpointObligations cfg a
      ((tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) ++ [.congestion t current]) reopened := by
  let path : List (Entry M) := tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]
  have pathLength : path.length = tr.length + 2 := by simp [path]
  have afterIcmp : path = (tr ++ [.icmp t ie]) ++ [.wire (.pathMtuReduced t limit)] := by
    simp [path, List.append_assoc]
  have lastWire : path[tr.length + 1]? = some (.wire (.pathMtuReduced t limit)) := by
    rw [afterIcmp, List.getElem?_append_right (by simp)]
    simp
  have earlierBurst (j : Nat) (x : Rx) (m : RecvMore)
      (received : path[j]? = some (.received x m)) : reactionEnd path j < path.length := by
    have index := (List.getElem?_eq_some_iff.mp received).1
    have earlier : j < tr.length + 1 := by
      by_contra late
      have same : j = tr.length + 1 := by omega
      rw [same, lastWire] at received
      cases received
    have stop := TcpLayerTopDataRfcReactTrace.reactionEnd_le_of_nonReaction earlier lastWire rfl
    omega
  have prior : congestionNow path = some previous := by
    rw [afterIcmp, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
      (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)]
    exact (TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong tr (.icmp t ie)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)).trans before
  refine ⟨?_, TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction pending rfl⟩
  rcases pending with ⟨reset, close, _, report, closeCall, r2, _, _, _, _, userTo, _⟩
  apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
    (e := .congestion t current)
  · exact Or.inr (Or.inl ⟨t, current, rfl⟩)
  · exact trace
  · intro entry member
    change entry ∈ path at member
    rcases List.mem_append.mp member with member | member
    · exact time entry member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> exact Nat.le_refl _
  · intro i last
    exact ⟨fun x m found action => False.elim (by have := reset i x m found action; omega),
      fun time cause found finished => False.elim (by have := close i time cause found finished; omega)⟩
  · intro i time ic last found soft flight enabled
    have := report i time ic found soft flight enabled
    omega
  · intro i time last found y earliest retries bound reached unanswered
    have := r2 i time found y earliest retries bound reached unanswered
    omega
  · exact closeCall
  · exact userTo
  · intro i time last found _
    have pathClosed : path[i]? = some (.wire (.closed time .timeout)) := found
    change i + 1 = path.length at last
    have tailIndex : i = tr.length + 1 := by omega
    rw [tailIndex, lastWire] at pathClosed
    cases pathClosed
  · intro time sample impossible
    cases impossible
  · intro time vars same
    cases same
    exact record
  · intro time vars same i j seg more rx info _ _ _ found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j rx info found) endAt)
  · intro time vars same i x m _ _ _ _ _ _ old known
    cases same
    have eq := Option.some.inj (known.symm.trans prior)
    subst old
    exact Nat.le_trans window (Nat.le_add_right _ _)
  · intro time vars same i j seg more rx info _ _ _ k _ _ _ _ _ x m found endAt _ _
    exact False.elim (Nat.ne_of_lt (earlierBurst j x m found) endAt)
  · intro time ipv6 kind code impossible
    cases impossible
  · intro time kind impossible
    cases impossible

theorem path_reduction_protocol_fields {M : Type}
    (a : Agreed) (tr tail : List (Entry M)) (t limit : Nat) (ie : IcmpError M)
    (neutral : proj tail = []) :
    let p := proj tr
    let q := proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)] ++ tail)
    sndState a q = sndState a p ∧
      receiveState a q = receiveState a p ∧
      ourSyns q = ourSyns p ∧ peerSyns q = peerSyns p ∧
      ourFinAcked a q = ourFinAcked a p ∧ peerFinSeq a q = peerFinSeq a p ∧
      lastAck a q = lastAck a p ∧ timeWait a q = timeWait a p ∧
      ended q = ended p ∧ owedReplies a q = owedReplies a p ∧ pendingAbort a q = false ∧
      phase a q = phase a p := by
  let event : Event := .pathMtuReduced t limit
  have projection : proj (tr ++ [.icmp t ie, .wire event] ++ tail) = proj tr ++ [event] := by
    change tail.filterMap Entry.event? = [] at neutral
    unfold proj
    rw [List.filterMap_append, List.filterMap_append, neutral, List.append_nil]
    rfl
  have quiet : TcpProtoSpec.Progress.Quiet event := ⟨rfl, rfl⟩
  dsimp only
  rw [projection]
  refine ⟨TcpProtoSpec.Progress.sndState_quiet quiet _ _,
    TcpProtoSpec.Progress.receiveState_quiet quiet _ _,
    TcpProtoSpec.Progress.ourSyns_quiet quiet _, TcpProtoSpec.Progress.peerSyns_quiet quiet _,
    TcpProtoSpec.Progress.ourFinAcked_quiet quiet _ _, TcpProtoSpec.Progress.peerFinSeq_quiet quiet _ _,
    TcpProtoSpec.Progress.lastAck_quiet quiet _ _, TcpProtoSpec.Progress.timeWait_quiet quiet _ _,
    ?_, ?_, TcpProtoSpec.SendStream.pendingAbort_notSent _ event rfl, ?_⟩
  · rw [TcpProtoSpec.ResetProgress.ended_append]
    exact Bool.or_false _
  · rw [TcpProtoSpec.ResetProgress.owedReplies_append]
    rfl
  · unfold phase established
    rw [TcpProtoSpec.Progress.peerSyn_quiet quiet, TcpProtoSpec.Progress.sndState_quiet quiet,
      TcpProtoSpec.Progress.ourFinSeq_quiet quiet, TcpProtoSpec.Progress.ourSyns_quiet quiet]

end TcpLayerTopHandshakeArriveIcmpEnd

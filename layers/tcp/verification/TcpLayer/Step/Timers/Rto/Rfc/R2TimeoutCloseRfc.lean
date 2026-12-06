import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickRow
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersTickRfc
open TcpLayerTopTimersCloseRfc (TimerCloseKind TimerCloseCond)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  endpointTraceUntimed_and_noPending_snoc_aux validTraceUntimed_snoc_cwndReduced)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRtoRfc

variable {Message : Type}

/-! # Phase 4 RTO R2-close & backoff-burst RFC proofs (`TcpLayerTopTimersRtoRfc`)

Pure-RFC + `RowMatchesInc` bridge for `output.Conn.retransmit_timeout`:
* `sndState_wnd_isSome_of_synAcked`: pure-RFC proof that `synAcked = true → wnd.isSome = true`.
* `thresholds_of_row`: matches the three-expiry R1 policy and the native elapsed R2 settings.
* `reached_of_row`: matches the elapsed component of `Endpoint.reached` to
  `since < FAR ∧ ms ≤ now - since` for all `now : U64`.
* `r2_timeout_close_rfc`: proves `CloseOk ... .timeout` and `TimerCloseCond ... .r2Timeout`
  on Branch 3 (R2 close).
* `rto_backoff_burst_rfc`: composes `TcpLayerTopTimersAuxRfc` over the 1–5 step RTO backoff
  burst (`[.timerExpired] ++ opt[.congestion] ++ opt[.cwndReduced] ++ opt[.negativeAdvice] ++ opt[.reportR1]`)
  to preserve `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `ValidTraceUntimed`.
-/

/-- The actual arming decision reads the physical send range and the retained
handoff marker before choosing a new logical origin for the matched record. -/
theorem first_deferred_origin_of_row {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (issUna : row.send.iss.val ≤ row.send.una.val)
    (plan : output.Plan) (ready : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true)
    (origin : row.send.una = row.send.max → row.retrans.first_handoff = .None →
      deferredRtoOrigin inc.agreed (entries inc.log) = none) :
    earliestOutstanding inc.agreed inc.proto = none ∧
      deferredRtoOrigin inc.agreed (entries inc.log) = none := by
  obtain ⟨same, unused⟩ := TcpLayerTopTimersChosen.canArmDeferredFirst_origin row plan ready
  have bounded : row.send.max.val - row.send.una.val ≤ 1073741826 := by rw [same]; simp
  have unaMax : row.send.una.val ≤ row.send.max.val := by rw [same]
  have wire := earliestOutstanding_of_row matched four issUna unaMax bounded
  have noFlight : ¬ row.send.una.val < row.send.max.val := by rw [same]; exact Nat.lt_irrefl _
  exact ⟨wire.trans (ite_eq_right noFlight), origin same unused⟩

/-- A receive cannot create a lower-layer handoff. An ACK that drains
the outstanding wire range also ends an older handoff for that range. -/
theorem deferredOrigin_after_idle_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (before : deferredRtoOrigin a tr = none ∨
      (earliestOutstanding a (proj tr)).isSome = true)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none) :
    deferredRtoOrigin a (tr ++ [.received x m]) = none := by
  conv_lhs =>
    unfold deferredRtoOrigin
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  dsimp only
  rcases before with missing | wire
  · unfold deferredRtoOrigin at missing
    rw [missing]
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  · cases prior : earliestOutstanding a (proj tr) with
    | none => simp [prior] at wire
    | some y =>
      have different : ((none : Option UInt32) != some y) = true := rfl
      simp only [prior, after, Option.isSome_some, Bool.true_and, different, ↓reduceIte]

/-- Exact history producer for the idle ECN branch when the prior receive
either had no handoff to carry or acknowledged the last outstanding range. -/
theorem earliestRetry_after_idle_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore)
    (before : deferredRtoOrigin a tr = none ∨
      (earliestOutstanding a (proj tr)).isSome = true)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none) :
    earliestRtoPosition a (tr ++ [.received x m]) = none := by
  simp only [earliestRtoPosition, after, deferredOrigin_after_idle_receive a tr x m before after]
  rfl

#print axioms earliestRetry_after_idle_receive

/-- A receive that leaves the send window open and has no wire flight
keeps the pending lower handoff, its original retry clock and its count. -/
theorem deferred_retry_after_open_window_receive (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (origin : DeferredSend)
    (waiting : deferredRtoOrigin a tr = some origin)
    (before : earliestOutstanding a (proj tr) = none)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none)
    (openBefore : zeroWindowRegime a (proj tr) = false)
    (openAfter : zeroWindowRegime a (proj (tr ++ [.received x m])) = false) :
    let history := tr ++ [.received x m]
    deferredRtoOrigin a history = some origin ∧
    earliestRtoPosition a history = some origin.seq ∧
    ordinaryRtoStallSince a history origin.seq = some origin.time ∧
    retransmissionTimeouts a history origin.seq = retransmissionTimeouts a tr origin.seq := by
  dsimp only
  have retains : deferredRtoOrigin a (tr ++ [.received x m]) = some origin := by
    unfold deferredRtoOrigin at waiting ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
      waiting]
    dsimp only
    simp [before, openBefore, openAfter]
  have position : earliestRtoPosition a (tr ++ [.received x m]) = some origin.seq := by
    simp [earliestRtoPosition, after, retains]
  refine ⟨retains, position, ?_, ?_⟩
  · simp [ordinaryRtoStallSince, retains]
  · simp [retransmissionTimeouts_snoc_received, position, openBefore, openAfter]

#print axioms deferred_retry_after_open_window_receive

/-- A processed zero-window boundary ACK with no wire flight renews the
waiting handoff at the same position and clears its timeout count. -/
theorem deferred_retry_after_window_ack (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (origin : DeferredSend)
    (waiting : deferredRtoOrigin a tr = some origin)
    (before : earliestOutstanding a (proj tr) = none)
    (after : earliestOutstanding a (proj (tr ++ [.received x m])) = none)
    (ack : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (boundary : (zeroWindowRegime a (proj tr) ||
      zeroWindowRegime a (proj (tr ++ [.received x m]))) = true) :
    let history := tr ++ [.received x m]
    deferredRtoOrigin a history = some { origin with time := x.t, probe := none } ∧
    earliestRtoPosition a history = some origin.seq ∧
    ordinaryRtoStallSince a history origin.seq = some x.t ∧
    retransmissionTimeouts a history origin.seq = 0 := by
  dsimp only
  have renewed : deferredRtoOrigin a (tr ++ [.received x m]) =
      some { origin with time := x.t, probe := none } := by
    unfold deferredRtoOrigin at waiting ⊢
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, waiting]
    dsimp only
    simp [before, ack, processed, boundary]
  have position : earliestRtoPosition a (tr ++ [.received x m]) = some origin.seq := by
    simp [earliestRtoPosition, after, renewed]
  refine ⟨renewed, position, ?_, ?_⟩
  · simp [ordinaryRtoStallSince, renewed]
  · simp [retransmissionTimeouts_snoc_received, position, ack, processed, boundary]

#print axioms deferred_retry_after_window_ack

private theorem deferredOrigin_after_same_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (noReset : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  dsimp only
  simp [sameWire, noReset]

/-- An ignored receive retains the deferred origin, including its absence
before the first handoff. -/
theorem deferredOrigin_after_nonprocess_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore)
    (action : x.d.action ≠ .process)
    (send : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr)) :
    deferredRtoOrigin a (tr ++ [.received x m]) = deferredRtoOrigin a tr :=
  deferredOrigin_after_same_receive a tr x m (by simp [action])
    (by unfold earliestOutstanding; rw [send])

private theorem syn_retry_history_after_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (noReset : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = false)
    (sameUna : (sndState a (proj (tr ++ [.received x m]))).una = (sndState a (proj tr)).una)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y := by
  dsimp only
  have origin := deferredOrigin_after_same_receive a tr x m noReset sameWire
  have kept : earliestRtoPosition a (tr ++ [.received x m]) = some y := by
    simpa only [earliestRtoPosition, sameWire, origin] using selected
  refine ⟨kept, ?_, ?_⟩
  · unfold ordinaryRtoStallSince
    rw [origin]
    cases physical : earliestOutstanding a (proj tr) with
    | none =>
      cases stored : deferredRtoOrigin a tr with
      | none => simp [earliestRtoPosition, physical, stored] at selected
      | some deferred =>
        have position : deferred.seq = y := by
          simpa [earliestRtoPosition, physical, stored] using selected
        simp [Option.filter_some, position]
    | some first =>
      have position : first = y := by simpa [earliestRtoPosition, physical] using selected
      subst first
      have afterWire : earliestOutstanding a (proj (tr ++ [.received x m])) = some y :=
        sameWire.trans physical
      have outstanding := TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding afterWire
      have clocks : stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
        unfold stalledSince
        rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [outstanding, sameUna]
        simp [noReset]
      rw [clocks]
  · rw [retransmissionTimeouts_snoc_received, kept]
    simp [noReset]

/-- Receiving a segment that leaves the SYN unacknowledged at the same send
position keeps the ordinary retry clock and count, even before first emission. -/
theorem syn_retry_history_after_nonadvancing_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (unacked : (sndState a (proj tr)).synAcked = false)
    (unackedAfter : (sndState a (proj (tr ++ [.received x m]))).synAcked = false)
    (sameUna : (sndState a (proj (tr ++ [.received x m]))).una = (sndState a (proj tr)).una)
    (sameWire : earliestOutstanding a (proj (tr ++ [.received x m])) = earliestOutstanding a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y := by
  have openBefore : zeroWindowRegime a (proj tr) = false := by
    simp [zeroWindowRegime, unacked]
  have openAfter : zeroWindowRegime a (proj (tr ++ [.received x m])) = false := by
    simp [zeroWindowRegime, unackedAfter]
  exact syn_retry_history_after_receive a tr x m y (by simp [openBefore, openAfter])
    sameUna sameWire selected

/-- An ignored receive preserves the ordinary retry history when the sender is unchanged. -/
theorem syn_retry_history_after_nonprocess_receive {M : Type}
    (a : Agreed) (tr : List (Entry M)) (x : Rx) (m : RecvMore) (y : UInt32)
    (action : x.d.action ≠ .process)
    (send : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr))
    (selected : earliestRtoPosition a tr = some y) :
    let history := tr ++ [.received x m]
    earliestRtoPosition a history = some y ∧
      ordinaryRtoStallSince a history y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a history y = retransmissionTimeouts a tr y :=
  syn_retry_history_after_receive a tr x m y (by simp [action])
    (congrArg (·.una) send) (by unfold earliestOutstanding; rw [send]) selected

/-- Before our SYN is acknowledged, SND.UNA is our ISS (or nothing is sent
yet and no window is known), and the adopted width is the literal SND.WND:
`sndStep` adopts every window before its first SND.UNA advance. -/
def PreSyn (st : SndState) : Prop :=
  st.synAcked = false →
    (st.iss = none ∧ st.wnd = none) ∨
      (st.iss = some st.una ∧ ∀ w, st.wnd = some w → st.effWnd = w.2.2)

theorem sndStep_preSyn (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : PreSyn st) : PreSyn (sndStep a st pe) := by
  obtain ⟨pre, e⟩ := pe
  intro hs
  cases e with
  | sent t =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
    · simp only [hc, ↓reduceIte] at hs ⊢; exact h hs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      cases hi : st.iss with
      | none =>
        simp only [hi] at hs ⊢
        by_cases hsy : t.seg.isSyn = true
        · simp only [hsy, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · right; exact ⟨by simp, fun w hw' => by rw [hw] at hw'; cases hw'⟩
          · rw [hi] at hi'; cases hi'
        · simp only [hsy, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          rcases h hs with ⟨-, hw⟩ | ⟨hi', -⟩
          · left; exact ⟨hi, hw⟩
          · rw [hi] at hi'; cases hi'
      | some i =>
        simp only [hi] at hs ⊢
        rcases h hs with ⟨hi', -⟩ | ⟨hi', hw⟩
        · rw [hi] at hi'; cases hi'
        · right; exact ⟨hi ▸ hi', hw⟩
  | received r =>
    unfold sndStep at hs ⊢
    dsimp only at hs ⊢
    by_cases hc : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
    · simp only [hc, ↓reduceIte] at hs ⊢
      simp only [Bool.or_eq_false_iff] at hs
      obtain ⟨hs0, hadv⟩ := hs
      rcases h hs0 with ⟨hi, -⟩ | ⟨hi, hw⟩
      · simp [hi] at hc
      · have hadvf : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
          rw [hi] at hadv
          simpa using hadv
        right
        simp only [hadvf, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hi, fun w hw' => ?_⟩
        split at hw' <;>
          (split <;> rename_i hcond <;> simp only [hcond, ↓reduceIte] at hw' <;>
            first | (cases hw'; rfl) | exact hw w hw')
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      by_cases hc2 : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true
      · simp only [hc2, ↓reduceIte] at hs ⊢
        rcases h hs with ⟨hi, -⟩ | ⟨hi, -⟩
        · simp [hi] at hc2
        · right; exact ⟨hi, fun w hw' => by cases hw'; rfl⟩
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        exact h hs
  | _ => exact h hs

theorem preSyn_sndState (a : Agreed) (p : List Event) : PreSyn (sndState a p) := by
  have hfold : ∀ (xs : List (List Event × Event)) (st : SndState),
      PreSyn st → PreSyn (xs.foldl (sndStep a) st) := by
    intro xs; induction xs with
    | nil => intro st hst; exact hst
    | cons pe rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      exact ih _ (sndStep_preSyn a st pe hst)
  unfold sndState
  exact hfold _ _ (fun _ => Or.inl ⟨rfl, rfl⟩)

/-- Before our SYN is acknowledged the adopted width is the literal SND.WND,
so the effective zero test is the literal one. -/
theorem adoptedZero_of_not_synAcked (a : Agreed) (p : List Event)
    (h : (sndState a p).synAcked = false) :
    adoptedZero a p = (match peerAckWindow a p with | some (_, 0) => true | _ => false) := by
  unfold adoptedZero effectiveWindow peerAckWindow
  dsimp only
  rcases preSyn_sndState a p h with ⟨-, hw⟩ | ⟨-, hw⟩
  · rw [hw]; rfl
  · cases hwv : (sndState a p).wnd with
    | none => rfl
    | some w =>
      rw [hw w hwv]
      simp only [Option.map_some, Option.any_some]
      cases w.2.2 <;> rfl

/-- An unsent local SYN has introduced no ECN marking in any prefix. -/
private theorem no_ecn_mark_before_first_syn (tr : List (Entry Message))
    (noSyn : ourSyns (proj tr) = []) (i : Nat) :
    ecnMayMark (proj (tr.take i)) = false := by
  unfold ecnMayMark
  have noSetup : ((txs (proj (tr.take i))).any (·.seg.isEcnSetup)) = false := by
    apply Bool.eq_false_iff.mpr
    intro setup
    obtain ⟨x, pref, marked⟩ := List.any_eq_true.mp setup
    have hasSyn : x.seg.isSyn = true := by
      unfold Segment.isEcnSetup Segment.isEcnSetupSyn Segment.isEcnSetupSynAck
        Segment.isInitialSyn Segment.isSynAck at marked
      by_cases flag : x.seg.header.flags.syn = true
      · exact flag
      · simp [Bool.eq_false_iff.mpr flag] at marked
    have whole : x ∈ txs (proj tr) := by
      obtain ⟨ev, hEv, hTx⟩ := List.mem_filterMap.mp pref
      obtain ⟨entry, hEntry, hProj⟩ := List.mem_filterMap.mp hEv
      exact List.mem_filterMap.mpr ⟨ev, List.mem_filterMap.mpr
        ⟨entry, List.mem_of_mem_take hEntry, hProj⟩, hTx⟩
    have sent : x.seg ∈ ourSyns (proj tr) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem whole, hasSyn⟩
    exact (List.not_mem_nil (noSyn ▸ sent)).elim
  simp [noSetup]

theorem reached_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64) (ms : Nat)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hretry_since_le : row.retrans.retry_since.val ≤ now.val)
    (hprobe_since_le : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ now.val)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (logicalClock : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val)
    (hfinite :
      (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
        then row.retrans.probe_since else row.retrans.retry_since).val < seq.FAR.val ∨ 0 < ms) :
    let syn : Bool := decide (row.send.una = row.send.iss)
    let zwp : Bool := !syn && (row.send.window == 0#u64)
    let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
    reached inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) now.val (.elapsed ms) =
      decide (since.val < seq.FAR.val ∧ ms ≤ now.val - since.val) := by
  dsimp only
  have hss := hrm.snd_sync hft (by omega)
  have hrs := hrm.retrans_sync hft hmax
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have hpr := hrs.2.2.1
  have hnow_le : now.val ≤ seq.FAR.val := by
    have hb := now.hBounds
    rw [seq.FAR_val]
    dsimp only [UScalar.max, UScalarTy.numBits] at hb
    omega
  have haux : ∀ s : U64, s.val ≤ now.val → (s.val < seq.FAR.val ∨ 0 < ms) →
      decide (s.val + ms ≤ now.val) = decide (s.val < seq.FAR.val ∧ ms ≤ now.val - s.val) := by
    intro s hsle hfinite
    apply decide_eq_decide.mpr
    constructor
    · intro h; exact ⟨by rcases hfinite with h | h <;> omega, by omega⟩
    · rintro ⟨_, h2⟩; omega
  simp only [reached, rtoStallSince]
  rw [hproto]
  by_cases hsyn : row.send.una = row.send.iss
  · have hsa_f := hsyn_acked.mpr hsyn
    simp only [zeroWindowRegime, hsa_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hsyn, decide_true, Bool.not_true]
    rw [← hsyn, logicalClock]
    simp only [Option.any_some]
    exact haux row.retrans.retry_since hretry_since_le (by simpa [hsyn] using hfinite)
  · have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
      cases hs : (sndState inc.agreed inc.proto).synAcked with
      | true => rfl
      | false => exact absurd (hsyn_acked.mp hs) hsyn
    simp only [zeroWindowRegime, hsa_t, Bool.true_and]
    have hwnd_some := sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
    cases hw : (sndState inc.agreed inc.proto).wnd with
    | none => rw [hw] at hwnd_some; cases hwnd_some
    | some w =>
      obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
      have hadz : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
        unfold adoptedZero effectiveWindow
        dsimp only
        rw [hw]
        simp only [Option.map_some, Option.any_some]
        rw [hw_eq]
      rw [hadz]
      by_cases hwz : row.send.window = 0#u64
      · have hwzv : row.send.window.val = 0 := by rw [hwz]; rfl
        simp only [hsyn, decide_false, Bool.not_false, hwz, beq_self_eq_true, Bool.and_true,
          ↓reduceIte, hwzv]
        rw [hpr hwz]
        by_cases hpf : row.retrans.probe_since = seq.FAR
        · simp [hpf]
        · simp only [hpf, ↓reduceIte, Option.any_some]
          have hple : row.retrans.probe_since.val ≤ now.val := by
            rcases hprobe_since_le with h | h
            · exact absurd h hpf
            · exact h
          exact haux row.retrans.probe_since hple (by simpa [hsyn, hwz] using hfinite)
      · have hwzn : row.send.window.val ≠ 0 := fun h => hwz (UScalar.eq_of_val_eq h)
        have hbz : (row.send.window == 0#u64) = false := by simp [hwz]
        simp only [hsyn, decide_false, Bool.not_false, hbz, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        have hb0 : (row.send.window.val == 0) = false := by simp [hwzn]
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, logicalClock, Option.any_some]
        exact haux row.retrans.retry_since hretry_since_le (by simpa [hwz] using hfinite)

/-- The unacknowledged SYN's source stall clock is its first transmission. -/
theorem first_transmission_eq_una_since_of_syn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hmax : row.send.una.val < row.send.max.val) (hsyn : row.send.una = row.send.iss) :
    (transmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
      some row.retrans.una_since.val := by
  have hss := hrm.snd_sync hft (by rw [← hsyn]; exact hmax)
  have hsa : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
    change (sndState inc.agreed inc.proto).synAcked = false
    rw [hss.2.2.2.1, hsyn]
    simp
  exact (TcpProtoSpec.SendStream.stalledSince_eq_transmissions_of_syn_unacked
    inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) hsa).symm.trans
      (hrm.retrans_sync hft hmax).1

theorem r2_timeout_close_rfc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (now : U64)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ conn.State.TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (times : ∀ e ∈ entries inc.log, e.time ≤ now.val)
    (hr2s : row.retrans.r2_syn_ms = 180000#u64)
    (hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss)
    (hsyn_no_pa : row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false)

    (hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false)
    (hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) → x.d.action = .process →
      x.seg.header.flags.ece = true → ecnMayMark (proj ((entries inc.log).take i)) = true →
      reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
      ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
      (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
        (e'.ecnHoldExpiry? = none)) →
      (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤ (now.val : Rat))
    (noDeferred : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (sameClock : row.retrans.retry_since = row.retrans.una_since)
    (hcount : 4 ≤ retransmissionTimeouts inc.agreed
      (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val))
    (hr2_hit :
      let syn : Bool := decide (row.send.una = row.send.iss)
      let zwp : Bool := !syn && (row.send.window == 0#u64)
      let since : U64 := if zwp then row.retrans.probe_since else row.retrans.retry_since
      let r2 : U64 := if syn then row.retrans.r2_syn_ms else row.settings.r2_ms
      since.val < seq.FAR.val ∧ r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
      ¬ (row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    CloseOk inc.agreed inc.proto now.val .timeout ∧
    TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val .r2Timeout := by
  apply r2_timeout_close_of_logical_clock now hrm hft hnot_tw hiss hmax hdiff hr2s hsyn_acked
    hsyn_no_pa hut_false hece_ok times ?_ hcount hr2_hit
  have hss := hrm.snd_sync hft (by omega)
  have hrs := hrm.retrans_sync hft hmax
  have projected : proj (entries inc.log) = inc.proto := rfl
  have hpr : row.send.window = 0#u64 →
      (probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).2 =
        (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val) :=
    fun hw => by
      have h := hrs.2.2.1 hw
      simp only [rtoProbeSince, noDeferred, Option.filter_none, Option.bind_none,
        Option.none_or] at h
      exact h
  unfold rtoStallSince
  simp only [ordinaryRtoStallSince, rtoProbeSince, noDeferred,
    Option.filter_none, Option.map_none, Option.bind_none, Option.none_or]
  rw [projected]
  by_cases syn : row.send.una = row.send.iss
  · have notAcked := hsyn_acked.mpr syn
    simp only [zeroWindowRegime, notAcked, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      syn, ne_eq, not_true_eq_false, false_and]
    rw [← syn]
    simpa [sameClock] using hrs.1
  · have acked : (sndState inc.agreed inc.proto).synAcked = true := by
      cases result : (sndState inc.agreed inc.proto).synAcked
      · exact absurd (hsyn_acked.mp result) syn
      · rfl
    simp only [zeroWindowRegime, acked, Bool.true_and]
    have window := sndState_wnd_isSome_of_synAcked inc.agreed inc.proto acked
    cases read : (sndState inc.agreed inc.proto).wnd with
    | none => rw [read] at window; cases window
    | some w =>
      obtain ⟨_, _, equal⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 read
      have zero : adoptedZero inc.agreed inc.proto = (row.send.window.val == 0) := by
        unfold adoptedZero effectiveWindow
        dsimp only
        rw [read]
        simp only [Option.map_some, Option.any_some]
        rw [equal]
      rw [zero]
      by_cases noWindow : row.send.window = 0#u64
      · have nativeZero : row.send.window.val = 0 := by rw [noWindow]; rfl
        have armed : row.retrans.probe_since ≠ seq.FAR := by
          intro far
          have finite := hr2_hit.1
          simp [syn, noWindow, far] at finite
        rw [nativeZero]
        have uZero : (0#u64).val = 0 := rfl
        simp [uZero, syn, noWindow, hpr noWindow, armed]
      · have positive : row.send.window.val ≠ 0 := fun eq => noWindow (UScalar.eq_of_val_eq eq)
        simp [positive, noWindow, sameClock, hrs.1]

/-- Below the native counted R2 limit, the waiting first SYN records a
timer expiry on its retained handoff clock. No wire transmission has started
the physical user timeout or the ECN reaction clock. -/
theorem deferred_syn_backoff_cond {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (net : Network) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.send.una = row.send.iss)
    (noSyn : ourSyns (proj tr) = [])
    (noFlight : earliestOutstanding a (proj tr) = none)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.retrans.retry_since.val, UInt32.ofNat row.send.una.val, true, none⟩)
    (finite : row.retrans.retry_since.val < seq.FAR.val)
    (count : row.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.send.una.val)) U8.max)
    (belowR2 : ¬ (4 ≤ (rtoExpiryCount row).val ∧ row.retrans.retry_since.val + 180000 ≤ now.val))
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000)) :
    TimerAuxCond net cfg a tr now.val .timerExpired := by
  let pos := UInt32.ofNat row.send.una.val
  have oldest : earliestRtoPosition a tr = some pos := by
    simp [earliestRtoPosition, noFlight, origin, pos]
  obtain ⟨threshold, decision⟩ :=
    deferred_syn_r2_readback row cfg a tr now syn unacknowledged origin oldest finite count r1 r2
  refine ⟨by simp [userTimeoutExpiredAt, noFlight], ?_, ?_⟩
  · intro y selected limit thresholdRead reached
    have same := Option.some.inj (selected.symm.trans oldest)
    subst y
    rw [threshold] at thresholdRead
    obtain rfl := Option.some.inj thresholdRead
    rw [decision] at reached
    exact (belowR2 (of_decide_eq_true reached)).elim
  · intro i x m _ _ _ _ marked
    rw [no_ecn_mark_before_first_syn tr noSyn i] at marked
    cases marked

#print axioms deferred_syn_backoff_cond

/-- A counted expiry can close the waiting first SYN before any wire
transmission. The handshake minimum has no physical first send to check. -/
theorem deferred_syn_close_cond {B E : Type} (row : conn.Conn B E)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (now : U64)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (noSyn : ourSyns (proj tr) = [])
    (noFlight : earliestOutstanding a (proj tr) = none)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (origin : deferredRtoOrigin a tr =
      some ⟨row.incarnation.retrans.retry_since.val,
        UInt32.ofNat row.incarnation.send.una.val, true, none⟩)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (hit : 4 ≤ (rtoExpiryCount row).val ∧
      row.incarnation.retrans.retry_since.val + 180000 ≤ now.val)
    (r1 : cfg.r1Syn = .timeouts 3) (r2 : cfg.r2Syn = some (.elapsed 180000)) :
    TimerCloseCond cfg a tr now.val .r2Timeout := by
  let pos := UInt32.ofNat row.incarnation.send.una.val
  have oldest : earliestRtoPosition a tr = some pos := by
    simp [earliestRtoPosition, noFlight, origin, pos]
  obtain ⟨threshold, decision⟩ := deferred_syn_r2_readback row cfg a tr now syn
    unacknowledged origin oldest finite count r1 r2
  have noIss := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := a) (proj tr) noSyn
  have reachedR2 : reached a (tr ++ [.timerExpired now.val]) pos now.val
      (.timeoutsAndElapsed 4 180000) = true :=
    decision.trans (decide_eq_true hit)
  refine ⟨?_, ⟨{
    sequence := pos, threshold := .timeoutsAndElapsed 4 180000
    probes_unanswered := ?_, selected_position := oldest, selected_threshold := threshold
    threshold_reached := reachedR2, syn_floor := ?_
  }⟩, ?_⟩
  · simp [userTimeoutExpiredAt, noFlight]
  · simp [probesAnswered, adoptedZero, effectiveWindow, unacknowledged,
      show (sndState a (proj tr)).wnd = none from by
        rcases preSyn_sndState a (proj tr) unacknowledged with own | ⟨other, _⟩
        · exact own.2
        · rw [noIss] at other; cases other]
  · simp [awaitingSynAck, noIss]
  · intro i x m _ _ _ marked
    rw [no_ecn_mark_before_first_syn tr noSyn i] at marked
    cases marked

#print axioms deferred_syn_close_cond

/-- A user call leaves the selected ordinary retry history at the same position. -/
theorem syn_retry_history_after_user {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (call : UserCall)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.user t call]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.user t call]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.user t call]) y = retransmissionTimeouts a tr y := by
  apply syn_retry_history_after_quiet_entry a tr y t (.user t call) (Or.inl ⟨call, rfl⟩) _ selected
  rw [TcpLayerTopDataRfc.proj_append]
  cases call <;> try exact congrArg (sndState a) (List.append_nil _)
  exact TcpLayerTopTimersUserTimeout.sndState_snoc_nonTxRx a (proj tr) _
    (by intro _ h; cases h) (by intro _ h; cases h)

/-- Refusing a user call leaves the selected ordinary retry history at the same position. -/
theorem syn_retry_history_after_refused {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (t : Nat) (call : UserCall) (reason : CallError)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.refused t call reason]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.refused t call reason]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.refused t call reason]) y = retransmissionTimeouts a tr y := by
  apply syn_retry_history_after_quiet_entry a tr y t (.refused t call reason)
    (Or.inr (Or.inl ⟨call, reason, rfl⟩)) _ selected
  rw [TcpLayerTopDataRfc.proj_append]
  exact congrArg (sndState a) (List.append_nil _)

/-- A sent reply outside the stream leaves the selected ordinary retry history unchanged. -/
theorem syn_retry_history_after_quiet_send {M : Type}
    (a : Agreed) (tr : List (Entry M)) (y : UInt32) (x : Tx) (m : SendMore)
    (send : sndState a (proj (tr ++ [.sent x m])) = sndState a (proj tr))
    (quiet : streamSend a (proj tr) x.seg = false)
    (selected : earliestRtoPosition a tr = some y) :
    earliestRtoPosition a (tr ++ [.sent x m]) = some y ∧
      ordinaryRtoStallSince a (tr ++ [.sent x m]) y = ordinaryRtoStallSince a tr y ∧
      retransmissionTimeouts a (tr ++ [.sent x m]) y = retransmissionTimeouts a tr y := by
  have origin : deferredRtoOrigin a (tr ++ [.sent x m]) = deferredRtoOrigin a tr := by
    unfold deferredRtoOrigin
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have position : earliestRtoPosition a (tr ++ [.sent x m]) = some y := by
    simpa only [earliestRtoPosition, earliestOutstanding, send, origin] using selected
  have clock : stalledSince a (tr ++ [.sent x m]) y = stalledSince a tr y := by
    unfold stalledSince
    rw [prefixes_snoc_local, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    simp [quiet]
  refine ⟨position, by simp only [ordinaryRtoStallSince, origin, clock], ?_⟩
  rw [retransmissionTimeouts_snoc_other _ _ _ _ (by intro _ h; cases h)
    (by intro _ _ h; cases h), position]
  simp

/-- An unacknowledged SYN's timer backoff can advise IP and report R1 without
changing the retry position, expiry count, or ordinary clock again. -/
theorem syn_retry_readback_after_backoff {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (tr : List (Entry Message)) (t : Nat) (advise report : Bool)
    (syn : row.incarnation.send.una = row.incarnation.send.iss)
    (unacknowledged : (sndState a (proj tr)).synAcked = false)
    (finite : row.incarnation.retrans.retry_since.val < seq.FAR.val)
    (position : earliestRtoPosition a tr = some (UInt32.ofNat row.incarnation.send.una.val))
    (clock : ordinaryRtoStallSince a tr (UInt32.ofNat row.incarnation.send.una.val) =
      some row.incarnation.retrans.retry_since.val)
    (count : row.incarnation.retrans.retransmissions.val =
      min (retransmissionTimeouts a tr (UInt32.ofNat row.incarnation.send.una.val)) U8.max)
    (unaKept : after.incarnation.send.una = row.incarnation.send.una)
    (clockKept : after.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (nativeCount : after.incarnation.retrans.retransmissions = rtoExpiryCount row) :
    let history := tr ++ rtoBackoffEntries t none false advise report
    let y := UInt32.ofNat after.incarnation.send.una.val
    ordinaryRtoStallSince a history y = some after.incarnation.retrans.retry_since.val ∧
    after.incarnation.retrans.retransmissions.val = min (retransmissionTimeouts a history y) U8.max :=
  (syn_retry_history_after_backoff row after a tr t none false advise report syn unacknowledged finite
    position clock count unaKept clockKept nativeCount).2

end TcpLayerTopTimersRtoRfc

#print axioms TcpLayerTopTimersRtoRfc.first_transmission_eq_una_since_of_syn

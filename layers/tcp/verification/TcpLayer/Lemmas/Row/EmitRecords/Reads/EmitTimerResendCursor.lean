import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Reads.FinMaskTestBit
import TcpLayer.Lemmas.Row.EmitRecords.Reads.TimeoutPlan
import TcpLayer.Lemmas.Row.EmitRecords.Unsent
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe
  DeferredOriginRowInv UnaSinceFar FlightCover ResentSync)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopRowEmitRecordsReads: `RowReads` of the changed row across a row emit -/

/-- A SYN-RECEIVED log with no SYN of ours and an ECN-setup peer SYN: every peer SYN is
ECN-setup (the first processed initial SYN is the only one). -/
theorem peerSyns_unsent_synRecv {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (hph : phase a p = .synReceived)
    (hsyns : ourSyns p = []) (hset : (peerSyns p).any Segment.isEcnSetupSyn = true) :
    (peerSyns p).any (·.isEcnSetup) = true ∧ (peerSyns p).any (·.isNonEcnSetup) = false := by
  have hfin := ourFinSeq_none_of_phase_synReceived hph
  have heq : peerSyns p =
      (((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)).toList :=
    peerSyns_unsent hEvs hsyns hfin
  rw [heq] at hset ⊢
  revert hset
  cases ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)) with
  | none => simp
  | some r =>
    intro hs
    simp at hs
    simp [Segment.isNonEcnSetup, Segment.isEcnSetup, hs]

/-- No keep-alive is counted on a log whose SYN is unacknowledged (`keepAliveForm` needs our SYN
acknowledged). -/
theorem keepAlivesUnanswered_of_synAcked_false (a : Agreed) (p : List Event)
    (hacked : (sndState a p).synAcked = false) :
    keepAlivesUnanswered a p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p e ih =>
    have before : (sndState a p).synAcked = false := by
      cases h : (sndState a p).synAcked
      · rfl
      · rw [SendStream.sndState_synAcked_append a p [e] h] at hacked
        contradiction
    unfold keepAlivesUnanswered at ih ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, ih before]
    cases e <;> simp [keepAliveForm, before]

/-- A segment sent that is not a non-ECN-setup SYN keeps `ecnMayMark`. -/
theorem ecnMayMark_snoc_setup (p : List Event) (t : Tx) (hn : t.seg.isNonEcnSetup = false)
    (h : ecnMayMark p = true) : ecnMayMark (p ++ [.sent t]) = true := by
  unfold ecnMayMark at h ⊢
  have htx : txs (p ++ [.sent t]) = txs p ++ [t] := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, htx, List.any_append, List.any_append]
  simp only [List.any_cons, List.any_nil, hn, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  simp_all

/-- The first segment sent is an ECN-setup SYN: with every peer SYN ECN-setup and one of
them so, ECT marking is allowed (RFC 3168 section 6.1.1). -/
theorem ecnMayMark_first_setup (p : List Event) (t : Tx) (hset : t.seg.isEcnSetup = true)
    (hsyns : ourSyns p = []) (hpeer : (peerSyns p).any (·.isEcnSetup) = true)
    (hpeerNo : (peerSyns p).any (·.isNonEcnSetup) = false) :
    ecnMayMark (p ++ [.sent t]) = true := by
  have hn : t.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, hset]
  have htxno : (txs p).any (·.seg.isNonEcnSetup) = false := by
    rw [List.any_eq_false]
    intro y hy hny
    have hs : y.seg.isSyn = true := by
      simp only [Segment.isNonEcnSetup, Bool.and_eq_true] at hny; exact hny.1
    have hmem : y.seg ∈ ourSyns p := by
      unfold ourSyns
      simp only [List.mem_filter, List.mem_map]
      exact ⟨⟨y, hy, rfl⟩, hs⟩
    rw [hsyns] at hmem
    cases hmem
  unfold ecnMayMark
  have htx : txs (p ++ [.sent t]) = txs p ++ [t] := by
    simp [txs, List.filterMap_append, Event.tx?]
  rw [TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, htx, List.any_append, List.any_append]
  simp [hn, hset, htxno, hpeer, hpeerNo]

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowReads.timer_resend_cursor` across the emit** (`TcpLayerTopTimersTickRtoOk.timer_resend_cursor_sent`): the
segment starts at SND.NXT, or it repairs the path with SND.NXT = SND.MAX. -/
theorem emit_timer_resend_cursor (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    TcpLayerTopRowReads.TimeoutResendCursor row' := by
  intro _ active
  have timeout : row.incarnation.congestion.recovery = .Timeout := C.hcur.recovery.symm.trans active
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    _ _ _ _ s'.clock row row' s'.built (C.hRowsP.1.cold_mask_sound at_ row C.hslot) C.hsent
  obtain rfl : endSeq = end1 := UScalar.eq_of_val_eq (by rw [cursor.end_val, C.hcur.end_val])
  have reads := C.hRowsP.reads (inc := inc) C.hslot (by rw [C.hcs_nm]; simp)
  have ends := emit_end_val C
  refine TcpLayerTopTimersTickRtoOk.timer_resend_cursor_sent s'.built.plan.seq endSeq
    (s'.built.plan.flags &&& arrive.SYN) (reads.timer_resend_cursor C.hfour) cursor.recovery ?_ cursor.una
    C.hcore.send_iss_eq ?_ cursor.next_val cursor.max_val C.ready.plan_facts.seq_le_max (by omega)
    (fun occ => (timeout_plan_start C timeout (cursor.end_ne.mp occ)).imp_right (·.atMax))
    (fun occ => timeout_plan_permitted C timeout (cursor.end_ne.mp occ)) frontier active
  · -- the resend stays owed only by an empty segment
    by_cases none : row'.resend = .No
    · exact .inl none
    · obtain ⟨same, ⟨flags, text⟩ | ⟨lost, -⟩⟩ := cursor.resend_kept none
      · refine .inr ⟨same, UScalar.eq_of_val_eq ?_⟩
        rw [ends, flags, text, arrive.ACK_val]
        rfl
      · rcases (reads.timer_resend_cursor C.hfour timeout).1 with owed | ⟨owed, -⟩ <;>
          exact nomatch owed.symm.trans lost
  · -- `rxt` moves with text only
    rcases TcpLayerTopTimersBurstSent.sent_rxt_frame _ _ _ _ s'.clock row row' s'.built C.hsent C.ready.rto_ge with
      ⟨same, -⟩ | ⟨moved, -, text, -⟩
    · exact .inl same
    · refine .inr ⟨cursor.end_ne.mpr (.inl (Nat.pos_of_ne_zero fun zero => text (UScalar.eq_of_val_eq zero))), ?_⟩
      change row'.incarnation.send_cold.rxt.val ≤ _
      omega

/-- A TOS byte with its two ECN bits clear carries no ECT codepoint. -/
theorem tos_and_252_mod4 (x : U8) : (x &&& 252#u8).val % 4 = 0 := by
  rw [UScalar.val_and]
  show (x.val &&& 252) % 2 ^ 2 = 0
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.land_assoc]
  have h0 : (252 : Nat) &&& (2 ^ 2 - 1) = 0 := by decide
  rw [h0, Nat.and_zero]

theorem tos_and3_mod4 (x : U8) (h : (x &&& 3#u8) = 0#u8) : x.val % 4 = 0 := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and] at hv
  have h3 : (3#u8 : U8).val = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod] at hv
  exact hv

theorem emit_cwnd_floor
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (old : RowReads deviceMtu row inc) : TcpLayerTopRowReads.CwndFloor row' := by
  -- a repeated SYN,ACK caps the window at one SMSS, which keeps a floor of one SMSS
  have mssEq : row'.congestion.mss = row.congestion.mss := C.hpost.mss_eq
  have ssEq : row'.congestion.ssthresh = row.congestion.ssthresh := C.hpost.ssthresh_eq
  have recEq : row'.congestion.recovery = row.congestion.recovery := C.hpost.recovery_eq
  have floorKept : row.congestion.mss.val ≤ row.congestion.cwnd.val →
      row'.congestion.mss.val ≤ row'.congestion.cwnd.val := C.hpost.mss_le_cwnd
  have una : row'.send.una = row.send.una := C.hcore.send_una_eq
  have iss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  rcases C.hpost.probe_at_sent.1 with kept | ⟨_, _, idle, _, text, _, probe⟩
  · intro four'
    obtain ⟨threshold, window, order⟩ := old.cwnd_floor (C.hcore.hasFourTuple_iff.mp four')
    refine ⟨by rw [mssEq, ssEq]; exact threshold, fun cond => floorKept (window ?_), ?_⟩
    · rw [recEq, kept, una] at cond
      exact cond
    · rw [kept, una, iss]
      exact order
  · have idle : row.send.max = row.send.una := idle
    have issLe := C.ready.iss_una
    have acked : row.send.iss.val < row.send.una.val := by
      by_contra notAcked
      have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by omega)
      have textVal : s'.built.plan.text.val = 1 := by rw [text]; rfl
      have noText (empty : row.send_buffer.len = 0#usize) : False := by
        obtain ⟨_, span, _⟩ := C.hspan (show 0 < s'.built.plan.text.val by omega)
        have len : row.send_buffer.len.val = 0 := by rw [empty]; rfl
        omega
      have states := (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot C.hfour).2 same
      rcases states with st | st | st | st
      · have empty := (C.hplan.1.synSent_only st).1
        rw [text] at empty
        cases empty
      · have empty := C.hplan.1.synRecv_no_text st
        rw [text] at empty
        cases empty
      · exact noText (C.hrm0.syn_unacked_no_text C.hfour same st)
      · exact noText (old.closing_no_text st same)
    have notFast : row.congestion.recovery ≠ .Fast := by
      intro fast
      have maxGt : row.send.iss.val < row.send.max.val := by rwa [idle]
      have recovery : RowRecovery row inc := C.hRowsP.recovery C.hslot (by rw [C.hcs_nm]; simp)
      obtain ⟨someEnd, noEnd⟩ := recovery.newreno_sync C.hfour maxGt
      have lower := old.fast_una_le C.hfour fast
      cases endRead : newRenoRecoveryEnd inc.agreed (entries inc.log) with
      | none =>
        have above := noEnd endRead
        omega
      | some e =>
        obtain ⟨_, _, bound | ⟨_, _, excluded⟩⟩ := someEnd e endRead
        · rw [idle] at bound
          omega
        · exact excluded fast
    obtain ⟨threshold, window, _⟩ := old.cwnd_floor C.hfour
    refine TcpLayerTopRowReads.cwndFloor_of_bounds (by rw [mssEq, ssEq]; exact threshold)
      (fun _ => floorKept (window (Or.inl notFast))) ?_
    refine Or.inr ⟨by rwa [iss, una], ?_⟩
    change row'.incarnation.retrans.probe_at.val ≤ row'.send.una.val
    rw [probe, una, idle]

end Emit
end TcpLayerTopRowEmitRecords

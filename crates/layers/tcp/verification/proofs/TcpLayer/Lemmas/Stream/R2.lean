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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.ResendGate
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamR2: R2 is not reached at a stream send

A stream send of SND.UNA with data outstanding passed `check_retrans_r1_r2` at the prepared clock
(`TcpLayerTopStreamResendGate.prepare_resend_gate_owes`), which is the send's time. Read through the
row's records (the R1 count `RowRecovery.retrans_origin_sync`, the stall and probe clocks
`RowMatchesInc.retrans_sync`, the answered probe `RowMatchesInc.alive_sync`, the thresholds
`thresholds_of_row`), the gate says R2 is not reached (RFC 9293 section 3.8.3 (c)) or the
zero-window probes were answered (section 3.8.6.1). Every other outstanding position has no R1
count (`retransmissionTimeouts_of_no_position`), so its R2 is not reached either.

`row_r2_new` reads only the row's own facts at the emit, so the row-emit assembly
(`rowEmitStepResidual_of_minimal`) uses it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmitResidual (HeldBelow)
open TcpLayerTopStreamResendGate (R2Blocked ResendGate)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamR2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {built : output.Built} {len : Usize} {end1 : U64} {now : U64}

/-- The R2 thresholds of this host are R1's three timeouts plus an elapsed time. -/
theorem r2_shape (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) (r2 : Threshold)
    (settings : ∃ o, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr) = o ∧
      ∀ t, o = some t → ∃ ms, t = .timeoutsAndElapsed 4 ms)
    (h : (thresholds tcpEndpointConfig a tr y).2 = some r2) :
    ∃ ms, r2 = .timeoutsAndElapsed 4 ms := by
  obtain ⟨o, ho, hshape⟩ := settings
  unfold thresholds at h
  dsimp only at h
  split at h
  · simp only [tcpEndpointConfig, r2AboveR1, Option.some.injEq] at h
    exact ⟨_, h.symm⟩
  · rw [ho] at h
    exact hshape r2 h

/-- No R1 count, no R2. -/
theorem reached_r2_of_count (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) (now ms : Nat)
    (h : retransmissionTimeouts a tr y < 4) :
    reached a tr y now (.timeoutsAndElapsed 4 ms) = false := by
  simp only [reached, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
  exact Or.inl h

/-- The native gate denying the pending SYN reads the same position, timeout
count, and stall clock as the endpoint log. -/
theorem syn_retry_threshold_of_denial {nm : Nat}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (recovery : RowRecovery row inc)
    (matchRow : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (syn : row.send.una = row.send.iss) (flight : row.send.una.val < row.send.max.val)
    (denial : TcpLayerTopTimersBurstHost.DeniedRetransmission mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row) :
    let tr := entries inc.log
    let y := UInt32.ofNat row.send.una.val
    let threshold := Threshold.timeoutsAndElapsed 4 row.retrans.r2_syn_ms.val
    (sndState inc.agreed inc.proto).iss = some y ∧ earliestRtoPosition inc.agreed tr = some y ∧
      (thresholds tcpEndpointConfig inc.agreed tr y).2 = some threshold ∧
      reached inc.agreed tr y row.now.val threshold = true ∧ probesAnswered inc.agreed inc.proto = false := by
  dsimp only
  have blocked := TcpLayerTopStreamResendGate.r2Blocked_of_denied denial
  have limit := rows.retrans_limits_wf at_ row slot
  have issLe : row.send.iss.val ≤ row.send.una.val := by rw [syn]
  have notAcked := TcpLayerTopTimersTickRtoCond.synAcked_false_iff matchRow four issLe flight
  have selection := TcpLayerTopTimersRtoRfc.thresholds_of_row matchRow four issLe flight limit notAcked
  obtain ⟨oldest, clock, count⟩ := recovery.retrans_origin_sync four flight
  obtain ⟨_, _, finite, elapsed, enough⟩ := blocked
  simp only [syn, decide_true, Bool.not_true, Bool.false_and, ↓reduceIte] at finite elapsed
  have finite' : row.retrans.r2_syn_ms ≠ seq.FAR :=
    fun eq => Nat.lt_irrefl _ (eq ▸ finite)
  have time : row.retrans.retry_since.val + row.retrans.r2_syn_ms.val ≤ row.now.val := by
    change row.retrans.r2_syn_ms.val ≤ row.now.val - row.retrans.retry_since.val at elapsed
    rw [limit] at elapsed ⊢
    change conn.r2SynMs.val ≤ _ at elapsed
    have := conn.r2SynMs_val
    omega
  have iss := (matchRow.snd_sync four (issLe.trans_lt flight)).1
  refine ⟨by rwa [syn], oldest, ?_, ?_, ?_⟩
  · rw [selection]
    simp [syn, finite']
  · rw [reached_timeoutsAndElapsed, reached_elapsed_of_syn_unacked _ _ _ _ _ (notAcked.mpr syn), clock]
    simp only [reached, Bool.and_eq_true, Option.any_some, decide_eq_true_eq]
    refine ⟨?_, time⟩
    rw [conn.R1_RETRANSMISSIONS_val] at enough
    change 3 < row.retrans.retransmissions.val at enough
    rw [count] at enough
    exact enough.trans_le (Nat.min_le_left _ _)
  · cases answered : probesAnswered inc.agreed inc.proto
    · rfl
    · have live : row.state ≠ .TimeWait := fun tw => (Nat.ne_of_lt flight) (congrArg UScalar.val (matchRow.tw_una_max tw))
      have marked := (((matchRow.alive_sync four).2.2.1 live).mpr answered).2
      rw [matchRow.syn_probe_unanswered four syn] at marked
      cases marked

/-- A bare ACK serving a later debt at the SYN cursor came from the checked
retransmission gate on the prepared native row. -/
theorem row_retry_ack_threshold {nm : Nat} {x : Tx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (recovery : RowRecovery row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (flags : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (clock : x.t = row.now.val) :
    RetryAckThresholdOk tcpEndpointConfig inc.agreed (entries inc.log) x := by
  dsimp only [RetryAckThresholdOk]
  intro form
  change retryAckForm inc.agreed inc.proto x.seg (owedReplies inc.agreed inc.proto) = true at form
  cases queue : owedReplies inc.agreed inc.proto with
  | nil => rw [queue] at form; cases form
  | cons head rest =>
    rw [queue] at form
    obtain ⟨rfl, bare, prior, _⟩ := Replies.retryAckForm_cons.mp form
    have member : Reply.synAck ∈ owedReplies inc.agreed inc.proto := by simp [queue]
    obtain ⟨_, impossible, _⟩ | ⟨impossible, _⟩ | ⟨_, cursor⟩ := matched.owed_sync four .synAck member
    · cases impossible
    · cases impossible
    have bounds := (rows.slot_wf at_ row slot).connected four
    have una : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      exact Nat.le_antisymm (cursor ▸ bounds.una_le_next) ready.iss_una
    have flight : row.send.una.val < row.send.max.val := by
      rw [una]
      by_contra! stopped
      have equal := Nat.le_antisymm stopped (ready.iss_next.trans ready.next_max)
      rw [(matched.unsent_syn_no_syns four equal).1] at prior
      cases prior
    have live : row.state ≠ .TimeWait := fun tw =>
      (Nat.ne_of_lt flight) (congrArg UScalar.val (matched.tw_una_max tw))
    simp only [bareAck, Bool.and_eq_true, Bool.not_eq_true', and_assoc] at bare
    obtain ⟨_, noSyn, _⟩ := bare
    have rejected := ready.denied_of_syn_cursor cursor live (flags ▸ noSyn)
    rw [clock]
    exact ⟨_, _, syn_retry_threshold_of_denial rows slot four recovery matched una flight rejected⟩

/-- **`EmitStreamOblResidual.r2_new` at the emit**, from the row's facts. -/
theorem row_r2_new {nm : Nat} {x : Tx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state) (h : RowRecovery row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (held : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built.plan)
    (hcur : SentCursor row built.plan row' end1)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (gate : ResendGate row now built.plan)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (reads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row built.plan)
    (hseq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : x.seg.data.length = built.plan.text.val)
    (hsyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hack : x.seg.header.flags.ack = built.plan.flags.val.testBit 4)
    (hfin : x.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hxt : x.t = now.val) :
    let a := inc.agreed
    let tr := entries inc.log
    ∀ y, occupies x.seg y = true →
      outstanding (sndState a (proj tr)) y = true →
      ¬ (x.seg.isSynAck = true ∧ (sndState a (proj tr)).iss = some y ∧
        (ourSyns (proj tr)).any (·.isSynAck) = false) →
      ∀ r2, (thresholds tcpEndpointConfig a tr y).2 = some r2 →
        (match r2 with
         | .count n => (effectiveTransmissions a tr y).1 < n
         | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ =>
            reached a tr y x.t r2 = false) ∨
        probesAnswered a (proj tr) = true := by
  intro a tr y hocc hout hsa r2 hr2
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have issUna := ((rows.slot_wf at_ row slot).connected four).iss_le_una
  have una_next := ((rows.slot_wf at_ row slot).connected four).una_le_next
  have next_max := ((rows.slot_wf at_ row slot).connected four).next_le_max
  have hset := hrm.settings_sync.2.2.1
  obtain ⟨ms, rfl⟩ := r2_shape a tr y r2
    ⟨_, hset, fun t ht => by
      split at ht
      · cases ht
      · exact ⟨_, (Option.some.inj ht).symm⟩⟩ hr2
  simp only
  -- nothing outstanding: no position to check
  by_cases hlt : row.send.una.val < row.send.max.val
  swap
  · exfalso
    have heq : row.send.una.val = row.send.max.val := by dsimp only [conn.Conn.send] at *; omega
    by_cases hissMax : row.send.iss.val < row.send.max.val
    · obtain ⟨_, hsuna, hsnxt, _⟩ := hrm.snd_sync four hissMax
      change outstanding (sndState inc.agreed inc.proto) y = true at hout
      unfold outstanding at hout
      rw [hsuna, hsnxt, heq] at hout
      simp [TcpLayerAcceptable.inRange32_eq] at hout
    · have hmi : row.send.max.val = row.send.iss.val := by dsimp only [conn.Conn.send] at *; omega
      have hnone := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hrm.unsent_syn_no_syns four hmi).1
      change outstanding (sndState inc.agreed inc.proto) y = true at hout
      unfold outstanding at hout
      rw [hnone] at hout
      simp at hout
  have noTw : row.state ≠ .TimeWait := fun tw => by
    rw [hrm.tw_una_max tw] at hlt; exact Nat.lt_irrefl _ hlt
  obtain ⟨hearly, hclock, hcount⟩ := h.retrans_origin_sync four hlt
  by_cases hy : y = UInt32.ofNat row.send.una.val
  swap
  · left
    apply reached_r2_of_count
    rw [retransmissionTimeouts_of_no_position _ _ _ (by rw [hearly]; exact fun e => hy (Option.some.inj e).symm)]
    decide
  subst hy
  -- the send occupies SND.UNA: it starts there, below SND.MAX, and passed the gate
  have hseglen : x.seg.segLen + built.plan.seq.val = end1.val := by
    have hev := hcur.end_val
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
      TcpLayerTopRowEmitRecords.finMask_testBit'] at hev
    rw [hev]
    unfold Segment.segLen
    rw [hdlen, hsyn, hfin]
    split_ifs <;> omega
  have hoccP : ¬ end1 = built.plan.seq := by
    intro e
    have : x.seg.segLen = 0 := by have := congrArg UScalar.val e; omega
    unfold occupies at hocc
    rw [this] at hocc
    simp [TcpLayerAcceptable.inRange32_eq] at hocc
  have occ' : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := hcur.end_ne.mp hoccP
  have seqGe : row.incarnation.send.una.val ≤ built.plan.seq.val :=
    held.2.1 (runsLaw laws) ready.iss_una una_next next_max occ'
  have seqLt : built.plan.seq.val < row.send.max.val := by
    unfold occupies at hocc
    rw [hseq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hocc
    simp only [UInt32.toNat_ofNat'] at hocc
    have hseqle : built.plan.seq.val ≤ row.send.max.val := ready.plan_facts.seq_le_max
    dsimp only [conn.Conn.send] at *
    omega
  -- the exempt first SYN,ACK is not this send: it would be a SYN,ACK at ISS = SND.UNA while no
  -- SYN,ACK of ours is in the log (`RowReads.first_syn_ack`), which `hsa` excludes
  have hnx : ¬ TcpLayerRetransAllowed.FirstSynAckExempt row built.plan.flags := by
    intro hx
    have hb1 := TcpLayerRetransAllowed.syn_testBit_of_exempt hx
    obtain ⟨hseqIss, -, -⟩ := hff.syn_at_iss hb1
    have hunaIss : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have h1 := congrArg UScalar.val hseqIss
      have h2 := ready.iss_una
      dsimp only [conn.Conn.send] at *
      omega
    obtain ⟨-, hB⟩ := reads.first_syn_ack four
    obtain ⟨hnss, hC⟩ := hB hx.1
    have hsu : TcpLayerTopRowReads.SynUnackedState row.state := by
      rcases ((rows.syn_una_iss_sync at_ row slot four).2 hunaIss) with e | e | e | e
      · exact absurd e hnss
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    have hnosa := hC hsu hunaIss
    apply hsa
    refine ⟨?_, ?_, ?_⟩
    · have hfl := hff.syn_flags hb1
      have hflags : built.plan.flags = arrive.SYN ||| arrive.ACK := by
        rw [hfl]; cases h0 : row.incarnation.state <;> simp_all
      unfold Segment.isSynAck
      rw [hsyn, hack, hflags, UScalar.val_or]
      rewrite [arrive.SYN_eq, arrive.ACK_eq]
      decide
    · have hissMax : row.send.iss.val < row.send.max.val := by rw [← hunaIss]; exact hlt
      obtain ⟨hi, -⟩ := hrm.snd_sync four hissMax
      show (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat row.send.una.val)
      rw [hi, hunaIss]
    · show (ourSyns inc.proto).any (·.isSynAck) = false
      exact hnosa
  have gate := gate seqLt (occ'.imp_right .inl) hnx
  -- the row's readings
  have hsynIff := TcpLayerTopTimersTickRtoCond.synAcked_false_iff hrm four issUna hlt
  have hr2s := rows.retrans_limits_wf at_ row slot
  have hth := TcpLayerTopTimersRtoRfc.thresholds_of_row hrm four issUna hlt hr2s hsynIff
  dsimp only at hth
  rw [hth] at hr2
  simp only at hr2
  have hans := (hrm.alive_sync four).2.2.1 noTw
  have hzwr := TcpLayerTopTimersTickRecordInputs.zeroWindowRegime_eq_rtoZwp hrm four noTw issUna hlt
  have hprobe := (hrm.retrans_sync four hlt).2.1
  by_cases hanswered : row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true
  · exact Or.inr (by rw [hproto]; exact hans.mp (hanswered.imp_right (TcpEffect.resendAnswered_iff.mp · |>.1)))
  left
  rw [hxt]
  by_contra hreach
  rw [Bool.not_eq_false] at hreach
  apply gate
  simp only [reached, Bool.and_eq_true, decide_eq_true_eq] at hreach
  obtain ⟨hcnt4, hany⟩ := hreach
  obtain ⟨f, hf, hfle⟩ : ∃ f, rtoStallSince inc.agreed (entries inc.log)
      (UInt32.ofNat row.send.una.val) = some f ∧ f + ms ≤ now.val := by
    change (rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).any
      (fun f => decide (f + ms ≤ now.val)) = true at hany
    cases hg : rtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) with
    | none => rw [hg] at hany; cases hany
    | some f => rw [hg] at hany; exact ⟨f, rfl, by simpa using hany⟩
  have hR1 : conn.R1_RETRANSMISSIONS.val = 3 := conn.R1_RETRANSMISSIONS_val
  have hcountv : 3 < row.retrans.retransmissions.val := by
    change row.incarnation.retrans.retransmissions.val = _ at hcount
    change 3 < row.incarnation.retrans.retransmissions.val
    rw [hcount]
    have : U8.max = 255 := by scalar_tac
    rw [this]
    change 4 ≤ retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) at hcnt4
    omega
  have hFAR := seq.FAR_val
  -- the threshold's time
  have hbound (v : U64) : v.val ≤ seq.FAR.val := by
    rw [hFAR]; have := v.hBounds; dsimp only [UScalar.max, UScalarTy.numBits] at this; omega
  unfold rtoStallSince at hf
  rw [hproto, hzwr] at hf
  unfold R2Blocked
  dsimp only
  by_cases hsyn : row.incarnation.send.una = row.incarnation.send.iss
  · -- the SYN: no zero-window regime
    have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = false := by
      simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn]
    rw [hz] at hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    change ordinaryRtoStallSince inc.agreed (entries inc.log) _ = _ at hf
    rw [hclock] at hf
    obtain rfl := Option.some.inj hf
    simp only [hsyn, decide_true, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hr2 ⊢
    split at hr2
    · cases hr2
    · rename_i hr2ne
      obtain rfl : ms = row.incarnation.retrans.r2_syn_ms.val := by
        injection hr2 with e; injection e with _ e; exact e.symm
      refine ⟨fun h => h.1 rfl, by simp [hsyn], ?_, ?_, by rw [hR1]; exact hcountv⟩
      rotate_left
      · dsimp only [conn.Conn.send, conn.Conn.retrans] at *; omega
      have := hbound row.incarnation.retrans.r2_syn_ms
      have hv : row.incarnation.retrans.r2_syn_ms.val ≠ seq.FAR.val := fun e => hr2ne (UScalar.eq_of_val_eq e)
      omega
  · have hr2' : (if row.settings.r2_ms = seq.FAR then none
        else some (Threshold.timeoutsAndElapsed 4 row.settings.r2_ms.val)) =
        some (Threshold.timeoutsAndElapsed 4 ms) := by
      have hd : decide (row.incarnation.send.una = row.incarnation.send.iss) = false := by simp [hsyn]
      rw [hd] at hr2
      simpa only [Bool.false_eq_true, ↓reduceIte] using hr2
    simp only [hsyn, decide_false, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases hr2ne : row.settings.r2_ms = seq.FAR
    · simp only [hr2ne, ↓reduceIte] at hr2'; cases hr2'
    simp only [hr2ne, ↓reduceIte] at hr2'
    obtain rfl : ms = row.settings.r2_ms.val := by
      injection hr2' with e; injection e with _ e; exact e.symm
    have hr2lt : row.settings.r2_ms.val < seq.FAR.val := by
      have := hbound row.settings.r2_ms
      have hv : row.settings.r2_ms.val ≠ seq.FAR.val := fun e => hr2ne (UScalar.eq_of_val_eq e)
      omega
    by_cases hw : row.incarnation.send.window = 0#u64
    · have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = true := by
        simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn, hw]
      rw [hz] at hf
      simp only [↓reduceIte] at hf
      rw [hprobe hw] at hf
      simp only [hw, beq_self_eq_true, ↓reduceIte]
      split at hf
      · cases hf
      rename_i hpne
      obtain rfl := Option.some.inj hf
      refine ⟨fun h => hanswered ⟨hw, h.2.2⟩,
        fun hz => hpne hz.2, hr2lt, ?_, by rw [hR1]; exact hcountv⟩
      dsimp only [conn.Conn.send, conn.Conn.retrans] at *
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hz : TcpLayerTopTimersTickRtoCond.rtoZwp row = false := by
        simp [TcpLayerTopTimersTickRtoCond.rtoZwp, TcpLayerTopTimersTickRtoCond.rtoSyn, hsyn, hw]
      rw [hz] at hf
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      change ordinaryRtoStallSince inc.agreed (entries inc.log) _ = _ at hf
      rw [hclock] at hf
      obtain rfl := Option.some.inj hf
      have hwb : (row.incarnation.send.window == 0#u64) = false := by simp [hw]
      simp only [hwb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun h => hw h.2.1, by simp [hsyn, hw], hr2lt, ?_, by rw [hR1]; exact hcountv⟩
      dsimp only [conn.Conn.send, conn.Conn.retrans] at *
      omega

#print axioms row_r2_new

end TcpLayerTopStreamR2

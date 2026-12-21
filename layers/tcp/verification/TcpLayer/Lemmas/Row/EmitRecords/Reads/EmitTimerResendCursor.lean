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

/-- The SYN/FIN-mask SYN bit set means the SYN bit of the flags is set. -/
theorem synMask_ne (f : U8)
    (h : (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) :
    (f &&& arrive.SYN) ≠ 0#u8 := by
  intro h0
  have hv := congrArg UScalar.val h0
  rw [UScalar.val_and] at hv
  apply (bne_iff_ne.mp h)
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
  have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
  have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
  rw [hs] at hv
  rw [hs, hf, Nat.land_assoc, show ((2 : Nat) ||| 1) &&& 2 = 2 from rfl, hv]

/-- **`RowReads.timer_resend_cursor` across the emit** (`TcpLayerTopTimersTickRtoOk.timer_resend_cursor_sent`).
In timeout recovery no resend is owed, so the plan starts at SND.NXT (`PlanStart`); a segment that
ends below SND.MAX goes with an open window or carries a SYN: text within the window from SND.UNA
needs one, a persist probe or Limited Transmit starts at SND.MAX, and a FIN alone is the last
octet of the queue (the FIN position is the end of the send buffer, `send_max_le_buf`). -/
theorem emit_timer_resend_cursor (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    TcpLayerTopRowReads.TimeoutResendCursor row' := by
  intro _ t'
  have hRows := C.hRowsP.1
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s'.clock row row' s'.built (hRows.cold_mask_sound at_ row C.hslot) C.hsent
  have hrr : TcpLayerTopRowReads.RowReads deviceMtu row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
  have prior : TcpLayerTopTimersTickRtoOk.TimerResendCursor row :=
    fun t => hrr.timer_resend_cursor C.hfour t
  have t : row.incarnation.congestion.recovery = .Timeout := by
    rw [← cursor.recovery]; exact t'
  obtain ⟨noRes, _⟩ := prior t
  have start := C.ready.plan_start noRes
  -- A path-MTU retry is planned with SND.NXT = SND.MAX (`PathRetryBounds.atMax`); after any
  -- send from such a row SND.NXT = SND.MAX again, so no cursor is owed.
  by_cases atMax : row.incarnation.send.next = row.incarnation.send.max
  · refine ⟨cursor.resend_no noRes, fun within => absurd within ?_⟩
    have nv := cursor.next_val
    have mv := cursor.max_val
    have am : row.incarnation.send.next.val = row.incarnation.send.max.val := by rw [atMax]
    have pb := C.ready.plan_facts.seq_le_max
    change ¬ row'.incarnation.send.next.val < row'.incarnation.send.max.val
    by_cases same : endSeq = s'.built.plan.seq
    · rw [ite_eq_left same] at nv
      have sv : endSeq.val = s'.built.plan.seq.val := by rw [same]
      omega
    · rw [ite_eq_right same] at nv
      omega
  replace start := fun occ => (start occ).resolve_right (fun retry => atMax retry.atMax)
  have endV := cursor.end_val
  have endBound : s'.built.plan.seq.val ≤ endSeq.val := by rw [endV]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
  have hwf := (hRows.slot_wf at_ row C.hslot).connected C.hfour
  have issUna := hwf.iss_le_una
  have unaNext := hwf.una_le_next
  have nextMax := hwf.next_le_max
  have permitted : endSeq ≠ s'.built.plan.seq → endSeq.val < row.send.max.val →
      0 < row.send.window.val ∨ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
    intro hne hlt
    obtain ⟨hseq, kind⟩ := start (cursor.end_ne.mp hne)
    have hseqv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [hseq]
    change endSeq.val < row.incarnation.send.max.val at hlt
    change 0 < row.incarnation.send.window.val ∨ _
    rcases kind with syn | ⟨pos, bound⟩ | ⟨t0, fin⟩ | mu | nm
    · exact Or.inr (synMask_ne _ syn)
    · left; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
    · by_cases sb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true
      · exact Or.inr (synMask_ne _ sb)
      exfalso
      have sb' : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
        cases hh : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8)
        · rfl
        · exact absurd hh sb
      have t0v : s'.built.plan.text.val = 0 := by rw [t0]; rfl
      rw [sb', fin, t0v] at endV
      simp only [Bool.false_eq_true, ↓reduceIte] at endV
      have bit0 : s'.built.plan.flags.val.testBit 0 = true := by
        rw [← finMask_testBit]; exact fin
      obtain ⟨finNone, _, unaSeq, lenSeq, _⟩ := C.hfinOk bit0
      have maxBuf := hRows.send_max_le_buf at_ row C.hslot C.hfour
      have finEq := (hRows.connected C.hslot C.hfour).fin_sent
      -- with SND.UNA = ISS no text is queued
      have emptyAtIss : row.incarnation.send.una = row.incarnation.send.iss →
          row.send_buffer.len.val = 0 := by
        intro hui
        have z : (0#usize : Usize).val = 0 := rfl
        rcases (hRows.syn_una_iss_sync at_ row C.hslot C.hfour).2 hui with ss | sr | fw | cl
        · have := (C.hplan.1.synSent_only ss).2.1; rw [bit0] at this; cases this
        · rw [C.hplan.1.synRecv_fin_empty sr bit0]; rfl
        · rw [C.hrm0.syn_unacked_no_text C.hfour hui fw]; rfl
        · rw [hrr.closing_no_text cl hui]; rfl
      unfold textStart at maxBuf finEq
      cases hfin : row.incarnation.send.fin with
      | None => exact finNone hfin
      | Queued =>
        rw [hfin] at maxBuf
        simp only [Nat.add_zero] at maxBuf
        by_cases big : row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.una.val
        · rw [Nat.max_eq_left big] at maxBuf; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
        · have hui : row.incarnation.send.una = row.incarnation.send.iss :=
            UScalar.eq_of_val_eq (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))
          rw [Nat.max_eq_right (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))] at maxBuf; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
      | Sent at' =>
        rw [hfin] at maxBuf
        have past := hrr.fin_past_iss C.hfour at' hfin
        change row.incarnation.send.iss.val < at'.val ∧ at'.val < row.incarnation.send.max.val at past
        by_cases hle : row.incarnation.send.una.val ≤ at'.val
        · simp only [hle, ↓reduceIte] at maxBuf
          have atEq := (finEq at' hfin).1 hle
          rcases C.hplan.1.fin_sent_fresh bit0 at' hfin with atSeq | ⟨seqNext, nextIss⟩
          · ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
          · by_cases big : row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.una.val
            · rw [Nat.max_eq_left big] at atEq maxBuf; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
            · have hui : row.incarnation.send.una = row.incarnation.send.iss :=
                UScalar.eq_of_val_eq (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))
              have e0 := emptyAtIss hui
              have seqNe : s'.built.plan.seq.val ≠ row.incarnation.send.iss.val := by
                intro h0; apply nextIss; apply UScalar.eq_of_val_eq; rw [← seqNext]; exact h0
              rw [Nat.max_eq_right (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))] at atEq maxBuf; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
        · simp only [hle, ↓reduceIte, Nat.add_zero] at maxBuf
          have e0 := (finEq at' hfin).2 (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))
          rw [Nat.max_eq_left (by ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega))] at maxBuf; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
    · exfalso
      have mv : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [mu]
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
    · exfalso
      have nv : row.incarnation.send.next.val = row.incarnation.send.max.val := by rw [nm]
      ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
  exact TcpLayerTopTimersTickRtoOk.timer_resend_cursor_sent s'.built.plan.seq endSeq
    (s'.built.plan.flags &&& arrive.SYN) prior cursor.recovery cursor.resend_no cursor.una
    cursor.next_val cursor.max_val C.ready.plan_facts.seq_le_max endBound
    (fun occ => (start (cursor.end_ne.mp occ)).1)
    (fun a b => (permitted a b).imp_right Or.inl) frontier t'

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

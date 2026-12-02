import TcpLayerTopRowEmitRecordsRecoveryB
import TcpLayerTopStreamProbeRto
import TcpLayerTopHandshakeSynRecvDuePlusObservers
import TcpLayerTopHandshakeSynSentCrossingArrive
import TcpLayerTopHandshakeSynRecvUnsentRfc
import TcpLayerTopTimersRowEmitResidualRowEcn
import TcpLayerTopTimersPlanZeroWindow
import TcpLayerTopTimersRtoRfc

/-! # TcpLayerTopRowEmitRecordsReads: `RowReads` of the changed row across a row emit -/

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

/-! ## The peer SYNs of a log before this end's first SYN

A log with no SYN of ours (`ourSyns = []`) whose phase is SYN-RECEIVED holds no processed
`<SYN,ACK>`: in LISTEN (`start`) an ACK-bearing segment is reset or dropped, and in
SYN-RECEIVED with SND.UNA = SND.NXT the fifth check never accepts its ACK (RFC 9293 section
3.10.7.4; a passive SYN-RECEIVED returns to LISTEN on a SYN, RFC 5961 section 4 challenges
one otherwise). No crossing `<SYN,ACK>` either (`crossingSynAck_unsent`). So the peer SYNs
are the first processed initial SYN alone. -/

/-- The fifth check in SYN-RECEIVED with SND.UNA = SND.NXT accepts no ACK. -/
theorem ackAction_ne_process_of_eq (m sr : Bool) (u n : UInt32) (w : Nat) (ack : UInt32)
    (hsr : sr = true) (hun : u = n) : ackAction m sr u n w ack ≠ .process := by
  subst hsr hun
  unfold ackAction
  split
  · intro h; cases h
  · rw [ite_eq_left (rfl : true = true)]
    split
    · rename_i h
      have h2 := TcpProtoSpec.SendStream.lt32_of_le32 h.2
      rw [h2] at h
      exact absurd h.1 (by decide)
    · intro h; cases h

theorem ourSyns_nil_of_append {p q : List Event} (h : ourSyns (p ++ q) = []) : ourSyns p = [] := by
  unfold ourSyns txs at h ⊢
  rw [List.filterMap_append, List.map_append, List.filter_append] at h
  exact (List.append_eq_nil_iff.mp h).1

theorem ourFinSeq_none_of_append {p q : List Event} (h : ourFinSeq (p ++ q) = none) :
    ourFinSeq p = none := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append] at h
  revert h
  cases (List.filterMap Event.tx? p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) <;> simp

theorem ourFinSeq_none_of_phase_synReceived {a : Agreed} {tr : List Event}
    (h : phase a tr = .synReceived) : ourFinSeq tr = none := by
  cases hf : ourFinSeq tr with
  | none => rfl
  | some f =>
    exfalso
    unfold phase at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · rename_i hp
        rw [hf] at hc
        simp [hp] at hc
      · split at h <;> cases h

/-- No SYN and no FIN of ours: the phase is LISTEN's or SYN-RECEIVED. -/
theorem phase_unsent {a : Agreed} {p : List Event} (hsyns : ourSyns p = [])
    (hfin : ourFinSeq p = none) : phase a p = .start ∨ phase a p = .synReceived := by
  have hsa := sndState_synAcked_false_of_ourSyns_nil a p hsyns
  have he : established a p = false := by unfold established; rw [hsa]; simp
  unfold phase
  rw [he, hfin, hsyns]
  by_cases hp : (peerSyn p).isSome = true
  · right; simp [hp]
  · left; simp [hp]

theorem syncedActionOk_synAck_unsent_ne_process {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} {act : RxAction} (hph : phase a p = .synReceived) (hsyns : ourSyns p = [])
    (h : SyncedActionOk cfg a p x act) : act ≠ .process := by
  have hst := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a p hsyns
  intro hp
  subst hp
  unfold SyncedActionOk at h
  simp only at h
  split at h
  · split at h
    · split at h
      · unfold ChallengeOk at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
      · cases h
    · split at h <;> cases h
  · split at h
    · unfold ChallengeOk at h; rcases h with h | ⟨_, _, h⟩ <;> cases h
    · split at h
      · split at h <;> cases h
      · split at h
        · cases h
        · exact ackAction_ne_process_of_eq _ _ _ _ _ _ (by rw [hph]; rfl) (by rw [hst]; rfl) h.symm

theorem actionOk_synAck_unsent_ne_process {cfg : LocalConfig} {a : Agreed} {p : List Event}
    {x : Rx} (hok : ActionOk cfg a p x) (hph : phase a p = .start ∨ phase a p = .synReceived)
    (hsyns : ourSyns p = []) (hsa : x.seg.isSynAck = true) : x.d.action ≠ .process := by
  have hsyn : x.seg.header.flags.syn = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
  have hack : x.seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).2
  have hinit : x.seg.isInitialSyn = false := by
    unfold Segment.isInitialSyn; rw [hack]; simp
  intro hp
  unfold ActionOk at hok
  simp only at hok
  split at hok
  · rw [hp] at hok; cases hok
  · rcases hph with h | h
    · rw [h] at hok
      dsimp only at hok
      simp only [hp] at hok
      repeat' split at hok
      all_goals simp_all
    · rw [h] at hok
      dsimp only at hok
      simp only [hp] at hok
      rcases hok with ⟨_, hI, _⟩ | hok
      · rw [hinit] at hI; cases hI
      · repeat' split at hok
        all_goals first
          | exact syncedActionOk_synAck_unsent_ne_process h hsyns hok rfl
          | simp_all [ChallengeOk]

/-- A SYN-RECEIVED log with no SYN of ours and an ECN-setup peer SYN: every peer SYN is
ECN-setup (the first processed initial SYN is the only one). -/
theorem peerSyns_unsent_synRecv {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (hph : phase a p = .synReceived)
    (hsyns : ourSyns p = []) (hset : (peerSyns p).any Segment.isEcnSetupSyn = true) :
    (peerSyns p).any (·.isEcnSetup) = true ∧ (peerSyns p).any (·.isNonEcnSetup) = false := by
  have hfin := ourFinSeq_none_of_phase_synReceived hph
  have heq : peerSyns p =
      (((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)).map (·.seg)).toList := by
    unfold peerSyns
    dsimp only
    rw [List.findSome?_eq_none_iff.mpr ?_]
    · cases ((rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process)) <;> rfl
    · intro ⟨pre, e⟩ hpe
      obtain ⟨rest, shape⟩ := TcpLayerTopHandshakeSynSentAgreedEventCommon.mem_withPrefix_split hpe
      dsimp only at shape
      have hs0 : ourSyns pre = [] := ourSyns_nil_of_append (q := e :: rest) (by rw [← shape]; exact hsyns)
      have hf0 : ourFinSeq pre = none :=
        ourFinSeq_none_of_append (q := e :: rest) (by rw [← shape]; exact hfin)
      cases e with
      | received r =>
        have hrecv : RecvOk net cfg a pre r := (hEvs _ hpe).2.2.2.2.2.2
        have hnc := TcpLayerTopHandshakeSynRecvUnsentRfc.crossingSynAck_unsent pre r hs0
        show (if r.seg.isSynAck && (r.d.action == .process || crossingSynAck pre r) then some r.seg
          else none) = none
        cases hsa : r.seg.isSynAck
        · simp
        · have hact : r.d.action ≠ .process := by
            have h8 := hrecv.2.2.2.2.2.2.2.1
            split at h8
            · rw [h8]; intro h; cases h
            · exact actionOk_synAck_unsent_ne_process h8 (phase_unsent hs0 hf0) hs0 hsa
          simp [hnc, hact]
      | _ => rfl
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
private theorem keepAlivesUnanswered_of_synAcked_false (a : Agreed) (p : List Event)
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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The SYN/FIN-mask FIN bit of a plan's flags is bit 0. -/
theorem finMask_testBit (f : U8) :
    (((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = f.val.testBit 0 := by
  have h1 : ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN).val =
      if f.val.testBit 0 then 1 else 0 := by
    rw [UScalar.val_and, UScalar.val_and, UScalar.val_or]
    have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
    have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
    rw [hs, hf]
    have : f.val &&& 3 &&& 1 = f.val &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and]
      have h1b : (1 : Nat).testBit k = decide (k = 0) := by
        cases k with
        | zero => rfl
        | succ k =>
          have hlt : 1 < 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
            omega
          rw [Nat.testBit_lt_two_pow hlt]; simp
      have h30 : (3 : Nat).testBit 0 = true := rfl
      rw [h1b]; cases h : decide (k = 0) with
      | false => simp [h]
      | true => have hk : k = 0 := of_decide_eq_true h; subst hk; simp [h30]
    rw [show (2 : Nat) ||| 1 = 3 from rfl, this]
    have h1p : (1 : Nat) = 2 ^ 0 := rfl
    rw [h1p, Nat.and_two_pow]; cases f.val.testBit 0 <;> simp
  cases hb : f.val.testBit 0 with
  | true => rw [hb] at h1; simp only [↓reduceIte] at h1; apply bne_iff_ne.mpr; intro hc; rw [hc] at h1; cases h1
  | false => rw [hb] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1; apply bne_eq_false_iff_eq.mpr; exact UScalar.eq_of_val_eq h1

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
  have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
  have hf : (arrive.FIN : U8).val = 1 := by simp [arrive.FIN]
  rw [hs] at hv
  rw [hs, hf, Nat.land_assoc, show ((2 : Nat) ||| 1) &&& 2 = 2 from rfl, hv]

/-- **`RowReads.timer_resend_cursor` across the emit** (`TcpLayerTopTimersTickRtoOk.timer_resend_cursor_sent`).
In timeout recovery no resend is owed, so the plan starts at SND.NXT (`PlanStart`); a segment that
ends below SND.MAX goes with an open window or carries a SYN: text within the window from SND.UNA
needs one, a persist probe or Limited Transmit starts at SND.MAX, and a FIN alone is the last
octet of the queue (the FIN position is the end of the send buffer, `send_max_le_buf`). -/
theorem emit_timer_resend_cursor (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1) :
    TcpLayerTopRowReads.TimeoutResendCursor row' := by
  intro _ t'
  have hRows := C.hRowsP.1
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s'.clock row row' s'.built (hRows.cold_mask_sound at_ row C.hslot) C.hsent
  have hrr : TcpLayerTopRowReads.RowReads row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
  have prior : TcpLayerTopTimersTickRtoOk.TimerResendCursor row :=
    fun t => hrr.timer_resend_cursor C.hfour t
  have t : row.incarnation.congestion.recovery = .Timeout := by
    rw [← cursor.recovery]; exact t'
  obtain ⟨noRes, _⟩ := prior t
  have start := C.ready.plan_start noRes
  have endV := cursor.end_val
  have endBound : s'.built.plan.seq.val ≤ endSeq.val := by rw [endV]; ((try dsimp only [conn.Conn.send, conn.Conn.send_cold, conn.Conn.send_buffer] at *); omega)
  have hwf := (hRows.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 C.hfour
  have issUna := hwf.2.1
  have unaNext := hwf.2.2.1
  have nextMax := hwf.2.2.2.1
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
      have finEq := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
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

private theorem emit_cwnd_floor
    (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (old : RowReads row inc) : TcpLayerTopRowReads.CwndFloor row' := by
  have cong : row'.congestion = row.congestion := C.hpost.congestion_eq
  have una : row'.send.una = row.send.una := C.hcore.send_una_eq
  have iss : row'.send.iss = row.send.iss := C.hcore.send_iss_eq
  rcases C.hpost.probe_at_sent with kept | ⟨_, _, idle, _, text, _, probe⟩
  · exact TcpLayerTopRowReads.cwndFloor_of_kept old.cwnd_floor C.hcore.hasFourTuple_iff.mp
      (by rw [cong]) (by rw [cong]) (by rw [cong]) (by rw [cong]) una iss kept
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
    refine TcpLayerTopRowReads.cwndFloor_of_bounds (by rw [cong]; exact threshold)
      (fun _ => by rw [cong]; exact window (Or.inl notFast)) ?_
    refine Or.inr ⟨by rwa [iss, una], ?_⟩
    change row'.incarnation.retrans.probe_at.val ≤ row'.send.una.val
    rw [probe, una, idle]

theorem emit_reads_after (C : EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads row inc) :
    RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, hiss_una, huna_next, hnext_max, _⟩ := hwf
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hiss_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := huna_next
  have hnxm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hnext_max
  obtain ⟨_, _, hrst_bit, hack_bit⟩ :=
    TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair C.ready C.hspan
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ (C.hrm0.pair_eq hft) C.hwr C.hencs
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit s'.built.plan.flags
  -- the state moves only on a FIN (`SentPost.state_eq`)
  have hst_nofin : s'.built.plan.flags.val.testBit 0 = false → row'.state = row.state := by
    intro hf
    have e := hpost.state_eq
    rw [hfin_b, hf] at e
    exact e
  have hsynsent_back : row'.state = .SynSent → row.state = .SynSent := by
    intro h'
    change row'.incarnation.state = .SynSent at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hsr_back : row'.state = .SynReceived → row.state = .SynReceived := by
    intro h'
    change row'.incarnation.state = .SynReceived at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have htw_back : row'.state = .TimeWait → row.state = .TimeWait := by
    intro h'
    change row'.incarnation.state = .TimeWait at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hclosing_back : row'.state = .Closing → row.state = .Closing := by
    intro h'
    change row'.incarnation.state = .Closing at h'
    rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e.symm.trans h'
    all_goals (rw [e] at h'; cases h')
  have hfour_back : HasFourTuple row'.state → HasFourTuple row.state := hcore.hasFourTuple_iff.mp
  have hcong : row'.congestion = row.congestion := hpost.congestion_eq
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hag' : row'.agreed = row.agreed := hcore.agreed_eq
  have hmax_le : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hcur.max_val]; omega
  have hplan_sr : row.state = .SynReceived → s'.built.plan.text = 0#u64 ∧
      ((((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true →
        s'.built.plan.seq = row.incarnation.send.iss ∧ row.incarnation.send.next = row.incarnation.send.iss ∧
        (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false) := by
    intro hsr
    refine ⟨hflags.synRecv_no_text hsr, fun hs => ?_⟩
    rw [hsyn_b] at hs
    obtain ⟨hseq, _, hf0⟩ := hflags.syn_at_iss hs
    have hnext : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hflags.syn_only_at_unacked hs with e | e
      · have hsr' : row.incarnation.state = .SynReceived := hsr
        rw [hsr'] at e; cases e
      · exact e
    exact ⟨hseq, hnext, by rw [hfin_b]; exact hf0⟩
  have hleaves : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      row'.incarnation.state ≠ .SynReceived := by
    intro hfb hsr'
    have e := hpost.state_eq
    rw [hfb] at e
    have hsr0 : row.incarnation.state = .SynReceived := hsr_back hsr'
    simp only [↓reduceIte, hsr0] at e
    rw [hsr'] at e; cases e
  -- the log's events are lawful (`HostReads`)
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [C.hcs_nm]; simp
  obtain ⟨net0, _, _, htr0⟩ := (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hEvs := htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have hsr_rfin : row.state = .SynReceived → row.recv.fin = false := fun h0 =>
    TcpLayerTopRowPeerFinSynAcked.synRecv_recv_fin_false (bufLaw laws) (runsLaw laws) hEvs C.hrm0 h0
      (by rw [C.hrm0.phase_eq]; simp [rowPhase, h0])
  have hmax_lt := C.ready.max_lt
  have hno_init : row.state = .SynReceived → seg.isInitialSyn = false := by
    intro hsr
    show (seg.header.flags.syn && !seg.header.flags.ack) = false
    rw [C.hsyn, hack_bit]
    cases hb : s'.built.plan.flags.val.testBit 1
    · rfl
    · have hf := hflags.syn_flags hb
      have hsr' : row.incarnation.state = .SynReceived := hsr
      rw [hsr'] at hf
      simp only at hf
      have hs : (arrive.SYN : U8).val = 2 := by simp [arrive.SYN]
      have ha : (arrive.ACK : U8).val = 16 := by simp [arrive.ACK]
      rw [hf, UScalar.val_or, hs, ha]; decide
  refine TcpLayerTopTimersRowEmitActive.rowReads_after_emit_of_core (pl := s'.built.plan) (end1 := end1)
    (tx := { t := s'.clock.val
             seg := seg
             bytes := tcpOcts out'.val
             ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
             dontFragment := true
             loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
             isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg })
    (more := rowSendMore row inc.pair)
    (hrr0 := h) (hcore := hcore) (hcur := hcur)
    (hiss_le_max := by omega)
    (hno_init_syn_in_synRecv := hno_init)
    (htx_no_ect_synRecv := ?htx_no_ect_synRecv)
    (hka_off := ?hka_off)
    (htw_pr := ?htw_pr)
    (hece_eq := hpost.ecn_ece_eq)
    (hecn_mark := ?hecn_mark)
    (htw_ho := ?htw_ho)
    (hchal := ?hchal)
    (hsyn_sent := ?hsyn_sent)
    (hprobe_sync := ?hprobe_sync)
    (hcrossing_eq := hcore.send_cold_crossing_eq)
    (hunsent_wnd := ?hunsent_wnd)
    (hawaited_our := ?hawaited_our)
    (hreopen_from_tw_sr := ?hreopen_from_tw_sr)
    (hfin_ack := ?hfin_ack)
    (hawaited_fresh := ?hawaited_fresh)
    (hsynrecv_max := ?hsynrecv_max)
    (hsyn_unseen := ?hsyn_unseen)
    (hfour_back := hfour_back)
    (htw_back := fun hn htw0 => hn (by
      change row'.incarnation.state = .TimeWait
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans htw0
      all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1)))
    (hshift_off := ?hshift_off)
    (hclosing_no_text := ?hclosing_no_text)
    (hrecv_fin_state := ?hrecv_fin_state)
    (hfin_past_iss := ?hfin_past_iss)
    (hfast_una_le := ?hfast_una_le)
    (hcwnd_le := ?hcwnd_le)
    (hcwnd_floor := emit_cwnd_floor C h)
    (hfast_recover_lt_ru := ?hfast_recover_lt_ru)
    (hiss_guard := ?hiss_guard)
    (hsst := ?hsst)
    (hmss_pos := ?hmss_pos)
    (hrst := ?hrst)
    (hsyn_timers := ?hsyn_timers)
    (hseat := ?hseat)
    (hcong_keep := ?hcong_keep)
    (hfw1_keep := ?hfw1_keep)
    (hrto := ?hrto)
    (htimer_cursor := emit_timer_resend_cursor C)
    (hsyn_bit := C.hsyn)
    (hplan_sr := hplan_sr)
    (hseq_le := C.ready.plan_facts.seq_le_max)
    (hleaves := hleaves)
  case hsyn_timers =>
    intro st'
    -- the old row was in the same SYN state (`state_step` moves only to FIN-WAIT-1 or LAST-ACK)
    have hst : row.incarnation.state = row'.incarnation.state := by
      rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm
      all_goals
        change row'.incarnation.state = _ ∨ row'.incarnation.state = _ at st'
        rw [e] at st'; simp at st'
    have st : row.state = .SynSent ∨ row.state = .SynReceived := by
      change row.incarnation.state = _ ∨ row.incarnation.state = _
      rw [hst]; exact st'
    obtain ⟨a0, -, q0⟩ := h.syn_timers_quiet st
    refine ⟨?_, ?_, ?_⟩
    · -- the delayed ACK: cleared by an ACK, else kept
      by_cases hackb : (s'.built.plan.flags &&& arrive.ACK) = 0#u8
      · exact (hpost.ack_clear hackb).2.2.1.trans a0
      · exact (hpost.ack_set hackb).2.2.1
    · -- persist: the emit leaves something outstanding (the SYN, or what was outstanding)
      apply hpost.persist_eq.1
      right
      intro hmu
      obtain ⟨huna_max, _, f0, _, _⟩ := emit_quiet C hmu.symm
      have unaIss : row.incarnation.send.una = row.incarnation.send.iss :=
        (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).1 st
      have hmaxIss : row.incarnation.send.max = row.incarnation.send.iss :=
        huna_max.symm.trans unaIss
      have hnextIss : row.incarnation.send.next = row.incarnation.send.iss := by
        apply UScalar.eq_of_val_eq
        have e1 := congrArg UScalar.val hmaxIss
        omega
      have ntw : row.incarnation.state ≠ .TimeWait := by
        rcases st with e | e <;> (change row.incarnation.state = _ at e; rw [e]; intro h; cases h)
      have hbit := C.ready.unsent_syn hnextIss hmaxIss ntw
      have hs := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
      rw [f0, hbit, TcpLayerTopTimersDeferred.zero_and_u8] at hs
      simp at hs
    · -- probes: none counted in a SYN state
      rcases st' with ss' | sr'
      · have ss : row.incarnation.state = .SynSent := hst.trans ss'
        have onlySyn := hflags.synSent_only ss
        obtain ⟨hseqI, _, _⟩ := hflags.syn_at_iss onlySyn.2.2
        have hnext := hflags.synSent_next_iss ss
        have notBelow : ¬ (s'.built.plan.seq.val < row.incarnation.send.next.val ∧
            s'.built.plan.text = 0#u64 ∧ (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := by
          intro c
          have := c.1
          rw [hseqI, hnext] at this
          exact Nat.lt_irrefl _ this
        change row'.incarnation.probes_unanswered = 0#u8
        rw [hpost.probes_unanswered_eq]
        split
        · rw [ite_eq_right notBelow]; exact q0
        · exact q0
      · have four' : HasFourTuple row'.state := by
          rw [sr']; trivial
        have hp := C.hrm'.phase_eq
        simp only [rowPhase, sr'] at hp
        have peer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hp
        have hacked := TcpLayerTopHandshakeSynRecvDuePlus.synRecv_established_false C.hrm' sr'
        unfold established at hacked
        simp only [peer, Bool.true_and] at hacked
        have probes := (C.hrm'.alive_sync four').1
        rw [keepAlivesUnanswered_of_synAcked_false _ _ hacked] at probes
        apply UScalar.eq_of_val_eq
        have z : (0#u8 : U8).val = 0 := rfl
        rw [z]; omega
  case hrst =>
    show seg.header.flags.rst = false
    rw [hrst_bit]; exact hflags.no_rst
  case htx_no_ect_synRecv =>
    intro hsr
    obtain ⟨s0, now0, hp⟩ := C.hprepare
    obtain ⟨tos, htos, heq⟩ := TcpLayerTopTimersRowEmitResidual.prepare_row_tx_tos now0 hd at_ row
      C.hRowsP.1 hp C.hselected C.hslot
    have hrfc := TcpLayerSackEcn.tx_tos_ecn_rfc _ _ _ _ row _ _ _ tos htos
    have hmod : tos.val % 4 = 0 := by
      cases hecn : row.incarnation.agreed.ecn with
      | Off => rw [hrfc.1 hecn]; exact tos_and_252_mod4 _
      | On =>
        apply tos_and3_mod4
        apply (hrfc.2 hecn).2.2
        intro ⟨hpos, _⟩
        rw [hflags.synRecv_no_text hsr] at hpos
        exact absurd hpos (Nat.lt_irrefl 0)
    show ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)) = false
    rw [heq, hmod]; rfl
  case hka_off =>
    -- a keep-alive goes only when one is owed (`PlanFacts.ka_exact`), never with
    -- keep-alives off (`NotBeforeInv.idle_deadlines_exact`)
    intro hf' hka'
    have hka : row.keep_alive_ms = seq.FAR := by
      have e : row'.settings = row.settings := hcore.settings_eq
      change row'.settings.keep_alive_ms = seq.FAR at hka'
      rw [e] at hka'; exact hka'
    have hold := h.ka_off_probes hft hka
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exfalso
        have howed := (C.ready.plan_facts.ka_exact hshape.1 hshape.2.1 hshape.2.2).1
        have hno := (C.hNB.idle_deadlines_exact at_ row C.hslot).2.1 hka
        change row.incarnation.keep_alive_owed = conn.KeepAlive.No at hno
        rw [hno] at howed; cases howed
      · exact hold
  case htw_pr =>
    intro htw'
    have htw0 := htw_back htw'
    have hold := h.tw_probes_zero htw0
    change row'.incarnation.probes_unanswered = 0#u8
    rw [hpost.probes_unanswered_eq]
    cases hidle : row.incarnation.idle with
    | Off => exact hold
    | On =>
      dsimp only
      split
      · rename_i hshape
        exact absurd htw0 (C.ready.plan_facts.ka_exact hshape.1 hshape.2.1 hshape.2.2).2
      · exact hold
  case hecn_mark =>
    -- the old row's marking permission, kept by a segment that is no non-ECN-setup SYN; the
    -- first `<SYN,ACK>` (SYN-RECEIVED at SND.MAX = ISS) opens it: ECN-setup (`write_wire_facts`)
    -- after a log with no SYN of ours and one ECN-setup peer SYN (`peerSyns_unsent_synRecv`)
    intro hf' hss' hready' hon'
    have hon : row.agreed.ecn = .On := by rw [← hag']; exact hon'
    have hon_i : row.incarnation.agreed.ecn = .On := hon
    have hss : row.state ≠ .SynSent := by
      intro e0
      apply hss'
      change row'.incarnation.state = .SynSent
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans e0
      all_goals (have e2 : row.incarnation.state = .SynSent := e0; rw [e2] at e1; cases e1)
    by_cases hsynb : s'.built.plan.flags.val.testBit 1 = true
    · have hsegsyn : seg.header.flags.syn = true := C.hsyn.trans hsynb
      have planned := hflags.syn_flags hsynb
      have synAckFlags : s'.built.plan.flags = arrive.SYN ||| arrive.ACK := by
        cases state : row.incarnation.state <;>
          first | exact (hss state).elim | simpa only [state] using planned
      have noUrg : s'.built.plan.flags.val.testBit 5 = false := by
        rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
      have noEce : s'.built.plan.flags.val.testBit 6 = false := by
        rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
      have noCwr : s'.built.plan.flags.val.testBit 7 = false := by
        rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
      have ackBit : s'.built.plan.flags.val.testBit 4 = true := by
        rw [synAckFlags, UScalar.val_or]; unfold arrive.SYN arrive.ACK; decide
      obtain ⟨_, _, _, _, _, emittedEce, emittedCwr, _⟩ :=
        TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row s'.built hd.len out out'
          seg C.ready C.hspan noUrg noEce noCwr C.hwr C.hencs
      have hece : seg.header.flags.ece = true := by
        rw [emittedEce, hsynb, ackBit]; simp [hon_i]
      have hcwr : seg.header.flags.cwr = false := by
        rw [emittedCwr, hsynb, ackBit]; simp
      have hack1 : seg.header.flags.ack = true := hack_bit.trans ackBit
      have hset : seg.isEcnSetup = true := by
        simp [Segment.isEcnSetup, Segment.isEcnSetupSynAck, Segment.isSynAck, hsegsyn, hece,
          hcwr, hack1]
      have hnon : seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, hset]
      by_cases hrdy : TcpLayerTopRowReads.EcnMayMarkReady row
      · exact ecnMayMark_snoc_setup _ _ hnon (h.ecn_may_mark hft hss hrdy hon)
      · have hsr : row.state = .SynReceived := by
          by_contra hn
          exact hrdy (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hn)
        have hle : ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val :=
          fun hh => hrdy (fun _ => hh)
        have hmi : row.send.max.val = row.send.iss.val := by
          show row.incarnation.send.max.val = row.incarnation.send.iss.val
          omega
        have hui : row.send.una = row.send.iss := by
          apply UScalar.eq_of_val_eq
          show row.incarnation.send.una.val = row.incarnation.send.iss.val
          omega
        have hno_syns := (C.hrm0.unsent_syn_no_syns hft hmi).1
        have hsetsyn := C.hrm0.ecn_setup_syn_ack hft hon hui
        have hph : phase inc.agreed inc.proto = .synReceived := by
          rw [C.hrm0.phase_eq]; simp [rowPhase, hsr]
        obtain ⟨hpeer, hpeerNo⟩ := peerSyns_unsent_synRecv hEvs hph hno_syns hsetsyn
        exact ecnMayMark_first_setup _ _ hset hno_syns hpeer hpeerNo
    · have hsynf : s'.built.plan.flags.val.testBit 1 = false := Bool.eq_false_iff.mpr hsynb
      have hsegsyn : seg.header.flags.syn = false := C.hsyn.trans hsynf
      have hnon : seg.isNonEcnSetup = false := by
        simp [Segment.isNonEcnSetup, Segment.isSyn, hsegsyn]
      have hrdy : TcpLayerTopRowReads.EcnMayMarkReady row := by
        intro hsr
        by_contra hle
        change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hle
        have hnext : row.incarnation.send.next.val = row.incarnation.send.iss.val := by omega
        -- no FIN: queued it would go at SND.NXT ≠ ISS, sent it lies past ISS below SND.MAX
        have hfb : s'.built.plan.flags.val.testBit 0 = false := by
          cases hb : s'.built.plan.flags.val.testBit 0
          · rfl
          · exfalso
            obtain ⟨hnone, _⟩ := C.hfinOk hb
            cases hf0 : row.incarnation.send.fin with
            | None => exact absurd hf0 hnone
            | Queued =>
              obtain ⟨_, hne⟩ := hflags.fin_queued_at_next hb hf0
              exact hne (UScalar.eq_of_val_eq hnext)
            | Sent at0 =>
              obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf0
              change row.incarnation.send.iss.val < at0.val at h1
              change at0.val < row.incarnation.send.max.val at h2
              omega
        have hst' : row'.state = .SynReceived := (hst_nofin hfb).trans hsr
        have htext : s'.built.plan.text.val = 0 := by
          rw [hflags.synRecv_no_text hsr]; rfl
        have hsq := C.ready.plan_facts.seq_le_max
        have hev := hcur.end_val
        rw [hsyn_b, hfin_b, hsynf, hfb] at hev
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hev
        have hm := hcur.max_val
        have hr' := hready' hst'
        change row'.incarnation.send.iss.val < row'.incarnation.send.max.val at hr'
        have hi' : row'.incarnation.send.iss = row.incarnation.send.iss := hiss'
        rw [hi', hm] at hr'
        omega
      exact ecnMayMark_snoc_setup _ _ hnon (h.ecn_may_mark hft hss hrdy hon)
  case htw_ho =>
    intro htw
    rcases hpost.first_handoff_cleared_or_kept with e | e
    · exact e
    · exact e.trans (h.tw_no_handoff (htw_back htw))
  case hchal =>
    intro hf'
    obtain ⟨window, count⟩ := h.challenge_sync (hfour_back hf')
    have hch : row'.challenge = row.challenge := hcore.challenge_eq
    have hnow : row'.now = row.now := hcore.now_eq
    rw [hch, hnow]
    exact ⟨window, fun rb k => Nat.le_trans (count rb k)
      (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)⟩
  case hsyn_sent =>
    -- a SYN-SENT row sends its SYN alone, at ISS (`PlanFlagFacts.synSent_only`, `syn_flags`)
    intro hss'
    have hss := hsynsent_back hss'
    have hss0 : row.incarnation.state = .SynSent := hss
    obtain ⟨htext0, _, hsb⟩ := hflags.synSent_only hss0
    have hfl : s'.built.plan.flags = arrive.SYN := by
      have e := hflags.syn_flags hsb
      rw [hss0] at e; exact e
    obtain ⟨hseq_iss, _, hf0⟩ := hflags.syn_at_iss hsb
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      rw [hfin_b]; exact hf0
    have hz : (0#u64 : U64).val = 0 := rfl
    have hev := hcur.end_val
    rw [hsm, hfm, htext0] at hev
    simp only [↓reduceIte, Bool.false_eq_true] at hev
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq_iss
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hseglen : seg.segLen = 1 := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsb, ← hfin_b, hfm, htext0, hz]
      rfl
    have hlen : seg.segLen ≤ row'.send.max.val - row'.send.iss.val := by
      rw [hseglen]
      show 1 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
      omega
    have hinit : seg.isInitialSyn = true := by
      show (seg.header.flags.syn && !seg.header.flags.ack) = true
      rw [C.hsyn, hack_bit, hsb, hfl]; unfold arrive.SYN; decide
    have hseqI : seg.header.seq = UInt32.ofNat row.send.iss.val := by
      rw [C.hseq, hseq_iss]
    -- the log's SYNs: none before the first, and every one an initial SYN (no segment taken)
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss C.hrm0
    have noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
      TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none hEvs noPeer
    refine TcpLayerTopRowsInvPlusSynEmit.synSentFresh_after_sent_syn _ _ _ _ h.syn_sent hcore C.hsent
      (by rw [hfl]; unfold arrive.SYN; decide) (by rw [hfl]; unfold arrive.SYN arrive.ACK; decide) htext0
      (by rw [hrst_bit]; exact hflags.no_rst)
      (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, htext0]; rfl))
      (by omega) ?ourSyn
      (fun e => by
        show row'.incarnation.congestion.recover = row'.incarnation.send.iss
        rw [hcore.send_iss_eq, show row'.incarnation.congestion = row.incarnation.congestion from hcong]
        exact e)
      (fun old hlt' => ?handoff) ?rewound hss'
    case ourSyn =>
      intro old
      cases hos : ourSyns inc.proto with
      | nil =>
        have noSyn : ∀ u ∈ txs inc.proto, u.seg.isSyn = false := by
          intro u hu
          have h1 := List.filter_eq_nil_iff.mp hos u.seg (List.mem_map.mpr ⟨u, hu, rfl⟩)
          simpa using h1
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_firstSyn noSyn hinit
          (by show seg.header.seq = _; rw [hseqI, hiss']) hlen
      | cons s0 rest =>
        have hall := TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
          hEvs noProc
        have first : ∃ o, (txs inc.proto).find? (·.seg.isInitialSyn) = some o := by
          cases hf : (txs inc.proto).find? (·.seg.isInitialSyn) with
          | some o => exact ⟨o, rfl⟩
          | none =>
            exfalso
            have hmem : s0 ∈ ourSyns inc.proto := by rw [hos]; exact List.mem_cons_self ..
            have hi0 := hall s0 hmem
            unfold ourSyns at hmem
            obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
            have := List.find?_eq_none.mp hf u hu
            exact this hi0
        exact TcpLayerTopRowsInvPlusAccept.ourSynIss_snoc_resent old first hiss' hmax_le
          (fun _ _ => hlen)
    case handoff =>
      by_cases hlt : row.send.iss.val < row.send.max.val
      · rcases hpost.first_handoff_cleared_or_kept with e | e
        · exact e
        · exact e.trans (old hlt)
      · have hidle : row.incarnation.send.una = row.incarnation.send.max :=
          UScalar.eq_of_val_eq (by change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt; omega)
        exact sent_handoff_cleared _ _ _ _ s'.clock row row' s'.built C.hsent hidle
          (Or.inr (by rw [hfl]; unfold arrive.SYN arrive.FIN; decide))
          (by
            have := congrArg UScalar.val hidle
            change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at hlt
            omega)
    case rewound =>
      -- the SYN just sent puts SND.NXT at ISS + 1
      intro _ _ hnext
      exfalso
      have hn := hcur.next_val
      have hne : ¬ (end1 = s'.built.plan.seq) := by
        intro q; have := congrArg UScalar.val q; omega
      simp only [hne, ↓reduceIte] at hn
      have hnv := congrArg UScalar.val hnext
      change row'.incarnation.send.next.val = row'.incarnation.send.iss.val at hnv
      omega
  case hprobe_sync =>
    -- the native mark (`sent_zwp`): text with no SYN into a zero send window, which the planner
    -- sends only as the one octet at SND.UNA (`plan_zero_window_probe`): the spec's
    -- `isEffProbe` (adopted window zero exactly when SND.WND is, `adoptedZero_iff_window`)
    intro _
    obtain ⟨hold_iff, hold_ans⟩ := h.probe_sync hft
    have hseen' : row'.retrans.probe_seen =
        (row.retrans.probe_seen || isEffProbe inc.agreed inc.proto seg) := by
      by_cases ht : 0 < s'.built.plan.text.val
      · have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
          intro hl
          apply UScalar.eq_of_val_eq
          by_contra hne
          have h0 : (0#u64 : U64).val = 0 := rfl
          have hpos : 0 < s'.built.plan.text.val := by omega
          obtain ⟨_, h2, _⟩ := C.hspan hpos
          have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
          omega
        have htv0 : ∀ e : s'.built.plan.text = 0#u64, False := fun e => by
          rw [e] at ht; exact absurd ht (by decide)
        have hu_ne : row.send.una ≠ row.send.iss := by
          intro hu
          rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
          · exact htv0 (hflags.synSent_only e).1
          · exact htv0 (hflags.synRecv_no_text e)
          · exact htv0 (text0 (C.hrm0.syn_unacked_no_text hft hu e))
          · exact htv0 (text0 (h.closing_no_text e hu))
        have hntw : row.state ≠ .TimeWait := fun htw => htv0 (hflags.tw_ack_only htw).1
        have hnss : row.incarnation.state ≠ .SynSent := fun e => htv0 (hflags.synSent_only e).1
        have hnosyn : s'.built.plan.flags.val.testBit 1 = false := by
          cases hb : s'.built.plan.flags.val.testBit 1
          · rfl
          · exact (htv0 (hflags.syn_at_iss hb).2.1).elim
        have hsynmask : (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and]
          have hs : (arrive.SYN : U8).val = 2 ^ 1 := by simp [arrive.SYN]
          rw [hs, Nat.and_two_pow, hnosyn]
          rfl
        have hiu' : row.send.iss.val < row.send.una.val := by
          have hne : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val :=
            fun e => hu_ne (UScalar.eq_of_val_eq e)
          show row.incarnation.send.iss.val < row.incarnation.send.una.val
          omega
        have hum : row.send.una.val ≤ row.send.max.val := by
          show row.incarnation.send.una.val ≤ row.incarnation.send.max.val
          omega
        have hadz := adoptedZero_iff_window C.hrm0 hft hntw hiu' hum
        by_cases hw : row.incarnation.send.window = 0#u64
        · have hw' : row.send.window = 0#u64 := hw
          have hctx : coldTx row = true := by
            unfold coldTx
            have hft0 := hft
            cases hs : row.state <;> rw [hs] at hft0 <;>
              first
                | (simp [hw']; done)
                | exact absurd hs hnss
                | (simp [HasFourTuple] at hft0)
          have cold := TcpLayerTopTimersBurstSent.textColdTail_of_tx row.incarnation.cold_mask
            (C.ready.cold_tx_sound hctx)
          have hn := sent_probe_seen_text _ _ _ _ s'.clock row row' s'.built C.hsent ht
            (fun _ => cold)
          rw [ite_eq_left ⟨hw, hsynmask, ht⟩] at hn
          obtain ⟨source, hsend, hsack, hplan⟩ := C.ready.plan_origin ht
          have hsrc : source.incarnation.send = row.incarnation.send := hsend
          have hlen : source.sacked.len.val ≤ ((runsLaw laws).view source.sacked.rows).length := by
            rw [hsack]
            exact (C.hRowsP.1.slot_wf at_ row C.hslot).2.2.2.2.2.2.1.len_le
          obtain ⟨hone, hseqU⟩ := TcpLayerTopTimersPlanZeroWindow.plan_zero_window_probe
            (runsLaw laws) hplan hlen (by rw [hsrc, hw]; rfl) (by rw [hsrc]; exact hunx)
            (by rw [hsrc]; exact hnxm) s'.built.plan rfl ht
          rw [hsrc] at hseqU
          have hss := C.hrm0.snd_sync hft (Nat.lt_of_lt_of_le hiu' hum)
          have hsegsyn : seg.header.flags.syn = false := C.hsyn.trans hnosyn
          have hiseff : isEffProbe inc.agreed inc.proto seg = true := by
            simp only [isEffProbe, Bool.and_eq_true, beq_iff_eq]
            refine ⟨⟨?_, ?_⟩, hadz.mpr hw⟩
            · rw [C.hdlen]; exact hone
            · unfold Segment.firstDataSeq
              rw [hsegsyn]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [C.hseq, hss.2.1, hseqU]
          rw [hn, hiseff]
          simp
        · have hn := sent_probe_seen_text _ _ _ _ s'.clock row row' s'.built C.hsent ht
            (fun hw0 => absurd hw0 hw)
          rw [ite_eq_right (fun hc => hw hc.1)] at hn
          have hadf : adoptedZero inc.agreed inc.proto = false := by
            cases h0 : adoptedZero inc.agreed inc.proto
            · rfl
            · exact absurd (hadz.mp h0) hw
          have hiseff : isEffProbe inc.agreed inc.proto seg = false := by
            simp [isEffProbe, hadf]
          rw [hn, hiseff]
          simp
      · have hz : s'.built.plan.text = 0#u64 := by
          apply UScalar.eq_of_val_eq
          have h0 : (0#u64 : U64).val = 0 := rfl
          omega
        have hn := sent_probe_seen_noText _ _ _ _ s'.clock row row' s'.built C.hsent hz
        have hdl : seg.data.length = 0 := by rw [C.hdlen]; omega
        have hiseff : isEffProbe inc.agreed inc.proto seg = false := by
          simp [isEffProbe, hdl]
        rw [hn, hiseff]
        simp
    refine ⟨?_, fun hans => ?_⟩
    · rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append, hseen']
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      constructor
      · intro hx
        rw [Bool.or_eq_true] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (hold_iff.mp hx)
        · exact Or.inr hx
      · intro hx
        rw [Bool.or_eq_true] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (hold_iff.mpr hx)
        · exact Or.inr hx
    · rw [hseen', hold_ans (hpost.probe_answered_le hans)]
      rfl
  case hunsent_wnd =>
    -- a SYN-RECEIVED row whose SYN,ACK has not gone sends it (`unsent_syn`), which
    -- moves SND.MAX past ISS
    intro hsr' hmi'
    exfalso
    have hsr := hsr_back hsr'
    have hm1 : row'.incarnation.send.max.val = row'.incarnation.send.iss.val := congrArg UScalar.val hmi'
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hml : row.incarnation.send.max.val ≤ row'.incarnation.send.max.val := hmax_le
    have hmi0 : row.incarnation.send.max = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hni0 : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hntw : row.incarnation.state ≠ .TimeWait := by
      have hsr2 : row.incarnation.state = .SynReceived := hsr
      rw [hsr2]; intro e; cases e
    have hsb := C.ready.unsent_syn hni0 hmi0 hntw
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b]; exact hsb
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, hf0⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hf0, htext] at hev
    simp only [↓reduceIte] at hev
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    omega
  case hawaited_our =>
    intro hsr' _ _ hold
    have hsr := hsr_back hsr'
    refine TcpLayerTopRowReadsAwaited.ourSynIss_snoc_synAck hold hiss' hmax_le (hno_init hsr) ?_
    intro hs _
    have hseglen : seg.segLen = s'.built.plan.text.val +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
        (if ((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0) := by
      unfold Segment.segLen
      rw [C.hdlen, C.hsyn, C.hfin, hsyn_b, hfin_b]
    have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
      rw [hsyn_b, ← C.hsyn]; exact hs
    have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
      cases hf : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
      · rfl
      · exact absurd hsr' (hleaves hf)
    obtain ⟨htext, hshape⟩ := hplan_sr hsr
    obtain ⟨hseq, _, _⟩ := hshape hsm
    have hev := hcur.end_val
    rw [hsm, hfm, htext] at hev
    rw [hseglen, hsm, hfm, htext]
    simp only [↓reduceIte] at hev ⊢
    have hm := hcur.max_val
    have hsv := congrArg UScalar.val hseq
    show (0#u64 : U64).val + 1 + 0 ≤ row'.incarnation.send.max.val - row'.incarnation.send.iss.val
    rw [hcore.send_iss_eq]
    have hz : (0#u64 : U64).val = 0 := rfl
    rw [hz] at hev ⊢
    omega
  case hreopen_from_tw_sr =>
    intro hsr'
    have hsr0 := hsr_back hsr'
    have hre := hpost.reopen_eq
    cases hb : s'.built.plan.flags.val.testBit 0
    · rw [hfin_b, hb] at hre
      simp only [Bool.false_eq_true, ↓reduceIte] at hre
      rw [hre]
    · exfalso
      have e := hpost.state_eq
      rw [hfin_b, hb] at e
      have hsr0' : row.incarnation.state = .SynReceived := hsr0
      simp only [↓reduceIte, hsr0'] at e
      have : row'.incarnation.state = .SynReceived := hsr'
      rw [this] at e; cases e
  case hfin_ack =>
    intro hf' hntw' hrfin hrun
    by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact absurd (hpost.ack_set hackf).2.2.1 hrun
    · have hz : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp hackf
      obtain ⟨howed, _, htimer, _, _⟩ := hpost.ack_clear hz
      have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
      have : row.ack_owed = true :=
        h.fin_ack_owed (hfour_back hf') (fun e => hntw' (by
          rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
          · exact e'.trans e
          all_goals (have e2 : row.incarnation.state = .TimeWait := e; rw [e2] at e1; cases e1)))
          (hfin_eq ▸ hrfin) (htimer ▸ hrun)
      show row'.incarnation.ack_owed = true
      rw [howed]; exact this
  case hawaited_fresh =>
    -- a SYN-RECEIVED row sends no text: the send keeps the timestamp byte count and its clock
    -- (`sent_noText_fields`), adds no data octet and no timestamp state, and an ACK it carries
    -- acknowledges RCV.NXT
    intro hsr' hpo' haw' hst' hoff'
    have hsr := hsr_back hsr'
    rw [TcpLayerTopRowsInvPlusSynEmit.appendOwn_sent_proto] at hpo' ⊢
    have hpo : passiveOpen inc.proto = false := by
      unfold passiveOpen at hpo' ⊢
      rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent] at hpo'
      exact hpo'
    have haw : row.incarnation.send_cold.crossing = .Awaited := by
      rw [← hcore.send_cold_crossing_eq]; exact haw'
    have hst : row.agreed.stamps = .Off := by
      change row'.incarnation.agreed.stamps = _ at hst'
      rw [hcore.agreed_eq] at hst'; exact hst'
    have hoff : TcpLayerUser.connSynTimestampOffer row = true := by
      have e1 : row'.send_cold.active_ts_offer = row.send_cold.active_ts_offer :=
        hcore.send_cold_active_ts_offer_eq
      have e2 : row'.settings = row.settings := hcore.settings_eq
      unfold TcpLayerUser.connSynTimestampOffer at hoff' ⊢
      rw [e1] at hoff'
      rw [show row'.offer_timestamps = row.offer_timestamps from congrArg conn.Settings.offer_timestamps e2]
        at hoff'
      exact hoff'
    obtain ⟨hlas, hnext, hbytes, hts, hat, htsS, hours⟩ := h.awaited_fresh hsr hpo haw hst hoff
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have ht0 := hflags.synRecv_no_text hsr
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent ht0 hpl0
    have hrn : row'.incarnation.recv.next = row.incarnation.recv.next := hcore.recv_next_eq
    have hirs : row'.incarnation.recv.irs = row.incarnation.recv.irs := hcore.recv_irs_eq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show row'.incarnation.last_ack_sent = row'.incarnation.recv.next
      by_cases hackf : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
      · rw [(hpost.ack_set hackf).2.1, hrn]
      · have hz := Classical.not_not.mp hackf
        rw [(hpost.ack_clear hz).2.1, hrn]; exact hlas
    · show row'.incarnation.recv.next.val = row'.incarnation.recv.irs.val + 1
      rw [hrn, hirs]; exact hnext
    · exact TcpLayerTopRowsInvPlusSynEmit.bytesSent_snoc_sent_zero
        (List.eq_nil_of_length_eq_zero (by rw [C.hdlen, ht0]; rfl)) hbytes
    · show row'.incarnation.send_cold.ts_bytes.val < _
      rw [nt.2.2.2.1]; exact hts
    · show row'.incarnation.send_cold.ts_bytes_at.val ≤ row'.now.val
      rw [nt.2.2.2.2.1, show row'.now = row.now from hcore.now_eq]; exact hat
    · show tsState inc.agreed _ = none
      rw [TcpLayerTopTimersSendRfc.tsState_snoc_sent, htsS]; rfl
    · rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, List.any_append, hours]; simp
  case hsynrecv_max =>
    intro hsr'
    have hsr := hsr_back hsr'
    exact TcpLayerTopRowReadsSynRecvMax.synRecvMaxLe_after_sent h.synrecv_max hcur hcore
      (hplan_sr hsr).1 (fun hs => ((hplan_sr hsr).2 hs).1) C.ready.plan_facts.seq_le_max hleaves hsr'
  case hsyn_unseen =>
    -- while the SYN is unacknowledged no text goes, and a send without text marks no probe
    intro hntw' hf' hu'
    have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
    have hntw0 : row.state ≠ .TimeWait := fun htw0 => hntw' (by
      change row'.incarnation.state = .TimeWait
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e.trans htw0
      all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
    have old := h.syn_unseen hntw0 hft hu
    have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
      intro hl
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h0 : (0#u64 : U64).val = 0 := rfl
      have hpos : 0 < s'.built.plan.text.val := by omega
      obtain ⟨_, h2, _⟩ := C.hspan hpos
      have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
      omega
    have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
      rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
      · exact ⟨(hflags.synSent_only e).1, (h.syn_sent e).prev_loss_zero⟩
      · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
      · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
          (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
      · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
    show row'.incarnation.retrans.probe_seen = false
    rw [nt.1]; exact old
  case hshift_off =>
    intro hf' hns' hoff'
    have hag := hag'
    have hns : row.state ≠ .SynSent := fun e => hns' (by
      rcases hcore.state_step with e' | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
      · exact e'.trans e
      all_goals (have e2 : row.incarnation.state = .SynSent := e; rw [e2] at e1; cases e1))
    show row'.incarnation.agreed.send_shift.val = 0
    rw [show row'.incarnation.agreed = row.incarnation.agreed from hag]
    exact h.shift_off (hfour_back hf') hns (by
      have : row'.incarnation.agreed.scaling = .Off := hoff'
      rw [show row'.incarnation.agreed = row.incarnation.agreed from hag] at this; exact this)
  case hclosing_no_text =>
    intro hcl hu
    have hlen : row'.send_buffer.len = row.send_buffer.len := by rw [hcore.send_buffer_eq]
    rw [hlen]
    exact h.closing_no_text (hclosing_back hcl) (by rw [← huna', ← hiss']; exact hu)
  case hrecv_fin_state =>
    have hfin_eq : row'.recv.fin = row.recv.fin := hcore.recv_fin_eq
    refine ⟨fun hcw' => ?_, fun hfw' => ?_⟩
    · have hcw : row.state = .CloseWait := by
        change row'.incarnation.state = .CloseWait at hcw'
        rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm.trans hcw'
        all_goals (rw [e] at hcw'; cases hcw')
      rw [hfin_eq]; exact h.recv_fin_state.1 hcw
    · rw [hfin_eq]
      change row'.incarnation.state = .FinWait1 at hfw'
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e⟩
      · exact h.recv_fin_state.2 (e.symm.trans hfw')
      · exact hsr_rfin e1
      · exact C.hRowsP.1.est_recv_fin at_ row C.hslot e1
      · rw [e] at hfw'; cases hfw'
  case hfin_past_iss =>
    intro hf' at' hs'
    have hfe := hpost.fin_eq
    cases hb : s'.built.plan.flags.val.testBit 0
    · rw [hfin_b, hb] at hfe
      simp only [Bool.false_eq_true, ↓reduceIte] at hfe
      have hs0 : row.send.fin = conn.Fin.Sent at' := by
        change row'.incarnation.send.fin = _ at hs'; rw [hfe] at hs'; exact hs'
      obtain ⟨h1, h2⟩ := h.fin_past_iss hft at' hs0
      rw [hiss']
      exact ⟨h1, Nat.lt_of_lt_of_le h2 hmax_le⟩
    · rw [hfin_b, hb] at hfe
      simp only [↓reduceIte] at hfe
      have hs2 : row'.incarnation.send.fin = conn.Fin.Sent at' := hs'
      rw [hfe] at hs2
      have hat := conn.Fin.Sent.inj hs2
      subst hat
      have hsq := C.ready.plan_facts.seq_le_max
      have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      change row.incarnation.send.max.val < seq.LIMIT.val at hmax_lt
      have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
        have := end1.hBounds
        have hev := hcur.end_val
        have : end1.val < 2 ^ 64 := end1.hBounds
        split_ifs at hev <;> omega
      have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
          s'.built.plan.seq.val + s'.built.plan.text.val := by
        change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
      rw [hval]
      have hmax' : end1.val ≤ row'.send.max.val := by
        show end1.val ≤ row'.incarnation.send.max.val
        rw [hcur.max_val]; omega
      have hev := hcur.end_val
      rw [hfin_b, hb] at hev
      simp only [↓reduceIte] at hev
      refine ⟨?_, by omega⟩
      rw [hiss']
      obtain ⟨hnone, _, huna_seq, _, _⟩ := C.hfinOk hb
      cases hf0 : row.incarnation.send.fin with
      | None => exact absurd hf0 hnone
      | Queued =>
        obtain ⟨hseq, hne⟩ := hflags.fin_queued_at_next hb hf0
        have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
          fun e => hne (UScalar.eq_of_val_eq e)
        have := congrArg UScalar.val hseq
        show row.incarnation.send.iss.val < _
        omega
      | Sent at0 =>
        rcases hflags.fin_sent_fresh hb at0 hf0 with e | ⟨hseq, hne⟩
        · have h1 : row.incarnation.send.iss.val < at0.val := (h.fin_past_iss hft at0 hf0).1
          show row.incarnation.send.iss.val < _
          omega
        · have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
            fun e => hne (UScalar.eq_of_val_eq e)
          have := congrArg UScalar.val hseq
          show row.incarnation.send.iss.val < _
          omega
  case hfast_una_le =>
    intro hf' hfast
    rw [hcong] at hfast ⊢; rw [huna']
    exact h.fast_una_le (hfour_back hf') hfast
  case hcwnd_le =>
    intro hf'
    rw [hcong]
    exact h.cwnd_le_largest (hfour_back hf')
  case hfast_recover_lt_ru =>
    intro hf' hon hfast
    rw [hcong] at hfast ⊢
    have hru : row'.ecn.reduced_until = row.ecn.reduced_until := hpost.ecn_reduced_eq
    rw [hru]
    exact h.fast_recover_lt_ru (hfour_back hf') (by rw [← hag']; exact hon) hfast
  case hiss_guard =>
    -- at SND.UNA = ISS the row was SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 or CLOSING
    -- (`syn_una_iss_sync`) and sends no text; the data end grows at most to ISS + 1 (the SYN,
    -- `eceDataEnd_after_emit_le`), whose marker the old guard holds while the SYN has not gone
    intro _ hu'
    have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
    have hstate := (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu
    obtain ⟨hold, cut, wait⟩ := h.iss_guard hstate hu
    have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
      intro hl
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h0 : (0#u64 : U64).val = 0 := rfl
      have hpos : 0 < s'.built.plan.text.val := by omega
      obtain ⟨_, h2, _⟩ := C.hspan hpos
      have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
      omega
    have htext : s'.built.plan.text = 0#u64 := by
      rcases hstate with e | e | e | e
      · exact (hflags.synSent_only e).1
      · exact hflags.synRecv_no_text e
      · exact text0 (C.hrm0.syn_unacked_no_text hft hu e)
      · exact text0 (h.closing_no_text e hu)
    have htv : s'.built.plan.text.val = 0 := by rw [htext]; rfl
    have hru : row'.ecn.reduced_until = row.ecn.reduced_until := hpost.ecn_reduced_eq
    have hsq := C.ready.plan_facts.seq_le_max
    have hev := hcur.end_val
    have hafter : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
        end1.val ≤ max row.send.max.val (row.send.iss.val + 1) := by
      intro at0 hf0
      obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf0
      change row.incarnation.send.iss.val < at0.val at h1
      change at0.val < row.incarnation.send.max.val at h2
      change end1.val ≤ max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
      rw [hev, hsyn_b, hfin_b]
      cases hb1 : s'.built.plan.flags.val.testBit 1
      · cases hb0 : s'.built.plan.flags.val.testBit 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hle : s'.built.plan.seq.val ≤ at0.val := by
            rcases hflags.fin_sent_fresh hb0 at0 hf0 with e | ⟨e, _⟩
            · omega
            · rcases hflags.fin_sent_at_ge hb0 at0 hf0 with e2 | e2
              · omega
              · have := congrArg UScalar.val e; omega
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · obtain ⟨e1, _, e3⟩ := hflags.syn_at_iss hb1
        have := congrArg UScalar.val e1
        rw [e3]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    have hle := TcpLayerTopTimersRowEmitResidual.eceDataEnd_after_emit_le (n := 0) hcore hcur hpost
      hsq hflags.syn_at_iss hafter (by
        change 0 = s'.built.plan.seq.val + s'.built.plan.text.val -
          max row.incarnation.send.max.val s'.built.plan.seq.val
        omega)
    have hiss_v : row'.send.iss.val = row.send.iss.val := congrArg UScalar.val hiss'
    have hmax_le' : row.send.max.val ≤ row'.send.max.val := hmax_le
    refine ⟨by rw [show row'.ecn.timer_hold = row.ecn.timer_hold from hpost.ecn_hold_kept]; exact hold,
      fun hc => ?_, fun hm hc => ?_⟩
    · rw [hcong] at hc
      rw [hru]
      rw [hiss_v] at hle
      by_cases hde : row.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd row.send).val
      · have := cut hc
        omega
      · -- the data end at or below ISS: no FIN sent and SND.MAX = ISS, the SYN still to go
        have hmi : row.send.max = row.send.iss := by
          cases hf : row.send.fin with
          | Sent at0 =>
            exfalso
            obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf
            rw [TcpLayerTier1.eceDataEnd_val_of_sent hf] at hde
            omega
          | None | Queued =>
            rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send)
              (fun x hx => by rw [hf] at hx; cases hx)] at hde
            apply UScalar.eq_of_val_eq
            change row.incarnation.send.max.val = row.incarnation.send.iss.val
            change ¬ row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.max.val at hde
            omega
        have hw := wait hmi hc
        have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
        have hml := hmax_lt
        change row.incarnation.send.max.val < seq.LIMIT.val at hml
        have hb0 : row.incarnation.send.iss.val < 4611686018427387904 := by omega
        have hsat : (core.num.U64.saturating_add row.send.iss 1#u64).val = row.send.iss.val + 1 := by
          rw [core.num.U64.saturating_add_val_eq]
          have h1 : (1#u64 : U64).val = 1 := rfl
          have hb : row.send.iss.val + 1 ≤ UScalar.max .U64 := by
            change row.incarnation.send.iss.val + 1 ≤ UScalar.max .U64
            scalar_tac
          omega
        omega
    · have hmv : row.send.max = row.send.iss := by
        apply UScalar.eq_of_val_eq
        have := congrArg UScalar.val hm
        rw [hiss_v] at this
        have hi := hiu
        change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at hmax_le'
        change row'.incarnation.send.max.val = row.incarnation.send.iss.val at this
        change row.incarnation.send.max.val = row.incarnation.send.iss.val
        omega
      rw [hcong] at hc
      rw [hru, hiss']
      exact wait hmv hc
  case hsst =>
    intro hss hr hu
    rw [hcong] at hr ⊢
    exact h.syn_sent_timeout (hsynsent_back hss) hr (by rw [← huna', ← hiss']; exact hu)
  case hmss_pos =>
    intro hf'
    rw [hcong]
    exact h.mss_pos (hfour_back hf')
  case hseat =>
    intro st' hm' due'
    exfalso
    apply C.ready.syn_seated
    have hiss_max : row.send.iss.val ≤ row.send.max.val := by
      show row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
    refine ⟨?_, ?_, ?_⟩
    · have : row'.incarnation.isn = row.incarnation.isn := hcore.isn_eq
      rw [← this]; exact due'
    · rcases st' with e | e
      · exact Or.inl (hsynsent_back e)
      · exact Or.inr (hsr_back e)
    · apply UScalar.eq_of_val_eq
      have h1 : row'.send.max.val = row'.send.iss.val := congrArg UScalar.val hm'
      have h2 : row'.send.iss = row.send.iss := hiss'
      rw [h2] at h1
      show row.incarnation.send.max.val = row.incarnation.send.iss.val
      have := hmax_le
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at this
      change row'.incarnation.send.max.val = row.incarnation.send.iss.val at h1
      omega
  case hcong_keep =>
    -- a SYN-RECEIVED row sends no text; with no previous loss end (`SynRecvFresh`) the send
    -- keeps it (`sent_noText_fields`)
    intro hsr'
    have hsr := hsr_back hsr'
    have hpl0 := (h.syn_recv_fresh hsr).prev_loss_zero
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent
      (hflags.synRecv_no_text hsr) hpl0
    exact ⟨by rw [hcong], nt.2.2.2.2.2, by rw [hcong], by rw [hcong]⟩
  case hfw1_keep =>
    -- a FIN-WAIT-1 or CLOSING row at SND.UNA = ISS was FIN-WAIT-1, CLOSING or SYN-RECEIVED
    -- (`RowsInv.syn_una_iss_sync`; SYN-SENT sends no FIN); no text goes before the SYN is
    -- acknowledged, so the congestion state and the zero previous loss end stay
    intro hfw' hu'
    have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
    have hstate : row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived := by
      rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
      · exfalso
        have e0 : row.incarnation.state = .SynSent := e
        have hst := hst_nofin (hflags.synSent_only e0).2.1
        have : row'.incarnation.state = .SynSent := hst.trans e0
        rcases hfw' with f | f <;>
          (change row'.incarnation.state = _ at f; rw [this] at f; cases f)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    have hns : row.incarnation.state ≠ .SynSent := by
      rcases hstate with e | e | e <;> (change row.incarnation.state = _ at e; rw [e]; intro c; cases c)
    have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
      intro hl
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h0 : (0#u64 : U64).val = 0 := rfl
      have hpos : 0 < s'.built.plan.text.val := by omega
      obtain ⟨_, h2, _⟩ := C.hspan hpos
      have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
      omega
    have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
      rcases hstate with e | e | e
      · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
          (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
      · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
      · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
    have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
    have hack4 := hflags.ack_unless_synSent hns
    have hsyn_next : s'.built.plan.flags.val.testBit 1 = true →
        row.incarnation.send.next = row.incarnation.send.iss := fun hb =>
      (hflags.syn_only_at_unacked hb).resolve_left hns
    refine ⟨hstate, hu, hcong, nt.2.2.2.2.2, ?_, ?_, ?_⟩
    · show (seg.header.flags.syn && !seg.header.flags.ack) = false
      rw [hack_bit, hack4]; simp
    · intro hs
      exact hsyn_next (by rw [← C.hsyn]; exact hs)
    · intro hn'
      have hnv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val := congrArg UScalar.val hn'
      have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
        congrArg UScalar.val hcore.send_iss_eq
      have hnx := hcur.next_val
      have hnle : row.incarnation.send.next.val ≤ row'.incarnation.send.next.val := by
        rw [hnx]; split <;> omega
      have hn0 : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.eq_of_val_eq (by omega)
      refine ⟨hn0, ?_⟩
      show seg.header.flags.syn = false
      rw [C.hsyn]
      cases hb : s'.built.plan.flags.val.testBit 1
      · rfl
      · exfalso
        obtain ⟨hseq, htx0, hf0⟩ := hflags.syn_at_iss hb
        have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
          rw [hsyn_b]; exact hb
        have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
          rw [hfin_b]; exact hf0
        have hz0 : (0#u64 : U64).val = 0 := rfl
        have hev := hcur.end_val
        rw [hsm, hfm, htx0] at hev
        simp only [↓reduceIte, Bool.false_eq_true] at hev
        rw [hz0] at hev
        have hsv := congrArg UScalar.val hseq
        have hne : end1 ≠ s'.built.plan.seq := fun e => by
          have := congrArg UScalar.val e; omega
        simp only [hne, ↓reduceIte] at hnx
        omega
  case hrto =>
    intro hf' hhold' hflight'
    have hhold : row.ecn.timer_hold = false := by
      have e : row'.ecn.timer_hold = row.ecn.timer_hold := hpost.ecn_hold_kept
      rw [← e]; exact hhold'
    have hu : row'.send.una.val = row.send.una.val := by rw [huna']
    have owed : (0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
        row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val := by
      by_cases hfl : row.send.una.val < row.send.max.val
      · rcases h.rto_armed hft hhold hfl with a | a
        · exact Or.inr (Or.inl a)
        · right; right; rw [← C.hnow]; exact a
      · left
        apply hcur.end_ne.mp
        intro heq
        have hm := hcur.max_val
        rw [heq] at hm
        have hsq := C.ready.plan_facts.seq_le_max
        change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hflight'
        change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hfl
        change row'.incarnation.send.una.val = row.incarnation.send.una.val at hu
        omega
    obtain ⟨_, _, hrtt, hres⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_armed _ _ _ _ s'.clock row row'
      s'.built C.ready.rto_ge owed C.hsent
    have hnow' : row'.now = s'.clock := hcore.now_eq.trans C.hnow
    rcases hres with a | a | ⟨hh, _⟩
    · exact Or.inl a
    · right; rw [hnow']; exact a
    · rw [hhold] at hh; cases hh

end Emit

end TcpLayerTopRowEmitRecords

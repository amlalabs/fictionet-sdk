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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Stream.GoBack.Emit
import TcpLayer.Lemmas.Stream.Retx.Lost
import TcpLayer.Lemmas.PathRetry.Source
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamRetx: every position a stream send sends again has its reason

`RetransmitTimingOk` at a row emit (RFC 9293 section 3.8.1, RFC 6298 section 5, RFC 5681
section 3.2, RFC 6582 section 3.2, RFC 6675 section 5, RFC 1191 section 6.4). A planned segment
that occupies sequence space starts at SND.NXT, or is the first unacknowledged segment owed again
(`plan_first`), or a lost segment of the scoreboard (`plan_lost`), or a path repair
(`plan_path_retry`): `plan_owed_origin`.

* From SND.NXT, a position sent before lies in the range the retransmission timer rewound
  (`GoBackPending`): it was outstanding at the expiry and no stream send took it since, or it is
  the ISS a crossing SYN rewound, which the first SYN,ACK takes, or the ISS the passive SYN
  retry rewound, which the SYN,ACK the log owes again takes.
* The first segment owed again outside fast recovery starts at SND.UNA with SND.NXT at or below
  it (`FirstOwed`), so its positions are in that range too.
* The first segment owed again in fast recovery starts at SND.UNA (`plan_first_rfc`; HighRxt
  is at or below SND.UNA and no scoreboard run holds SND.UNA) with the loss evidence
  `FirstOwed` holds; none of its positions was resent in the episode (`RxtHigh`), or a partial
  ACK asked for it and nothing was resent since.
* A lost segment is owed only in fast recovery (`LostFast`), starts at or past HighRxt and
  every position of it is lost on the SACK history (`lost_plan_lost`); none was resent in the
  episode (`RxtHigh`).
* A path repair sends again only positions the reduction that armed the retry backs
  (`RowPathRetry`, `PlanSource.arm`): the opted-in path-MTU arm. The statement is for the
  profile the host form uses (`delayedPathMtuRetry := true`, `tcpLocalConfigOf`); the default
  profile rejects a delayed repair (`delayed_pmtu_retry_rejected_by_default_profile`).

`row_retxTim_new` reads only the row's own facts at the emit, so the row-emit assembly
(`rowEmitStepResidual_of_minimal`) uses it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery GoBackPending)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmitResidual (HeldBelow PlanFlagFacts)
open TcpLayerTopStreamGoBack (lift_of_inRange32)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamRetx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A SYN-SENT log has processed no SYN of the peer. -/
theorem peerSyn_none_of_synSent {a : Agreed} {p : List Event} (h : phase a p = .synSent) :
    (peerSyn p).isSome = false := by
  cases hps : peerSyn p with
  | none => rfl
  | some _ =>
    exfalso
    unfold phase at h
    rw [hps] at h
    split at h
    · cases h
    · simp at h

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {built : output.Built} {len : Usize} {end1 : U64}

/-- **`EmitStreamOblResidual.retxTim_new` at the emit**, from the row's facts. -/
theorem row_retxTim_new {nm : Nat} {x : Tx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (h : RowRecovery row inc) (reads : RowReads deviceMtu row inc)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (flagFacts : PlanFlagFacts row built.plan)
    (held : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hfinOk : TcpLayerSegmentFin.FinOk row built.plan)
    (hcur : SentCursor row built.plan row' end1)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (hseq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : x.seg.data.length = built.plan.text.val)
    (hsyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (hfin : x.seg.header.flags.fin = built.plan.flags.val.testBit 0)
    (hack : x.seg.header.flags.ack = built.plan.flags.val.testBit 4)
    (htext_acked : 0 < built.plan.text.val → row.send.iss.val < row.send.una.val)
    (retry : TcpLayerPathRetry.RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log))
    (flightWf : RowFlightWf (runsLaw laws) row) :
    TcpLayerTopTimersSendEndpoint.RetxTimingAtSend
      tcpEndpointConfig.rto inc.agreed (entries inc.log) x true := by
  let a := inc.agreed
  let tr := entries inc.log
  change TcpLayerTopTimersSendEndpoint.RetxTimingAtSend tcpEndpointConfig.rto a tr x true
  unfold TcpLayerTopTimersSendEndpoint.RetxTimingAtSend
  let q := proj tr
  intro _ y hret
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have issUna := ((rows.slot_wf at_ row slot).connected four).iss_le_una
  have unaNext := ((rows.slot_wf at_ row slot).connected four).una_le_next
  have nextMax := ((rows.slot_wf at_ row slot).connected four).next_le_max
  have maxSpan := ((rows.slot_wf at_ row slot).connected four).send_room
  have finSlot := ((rows.slot_wf at_ row slot).connected four).fin_sent
  unfold retransmits at hret
  simp only [Bool.and_eq_true] at hret
  obtain ⟨⟨_, hocc⟩, hout⟩ := hret
  -- something is outstanding
  have hlt : row.send.una.val < row.send.max.val := by
    by_contra hnlt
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
  have hissMax : row.send.iss.val < row.send.max.val := by dsimp only [conn.Conn.send] at *; omega
  obtain ⟨hsiss, hsuna, hsnxt, _⟩ := hrm.snd_sync four hissMax
  have hspanw : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room maxSpan
  -- the position, lifted
  have houtR := hout
  change outstanding (sndState inc.agreed inc.proto) y = true at houtR
  unfold outstanding at houtR
  simp only [Bool.and_eq_true] at houtR
  have hin := houtR.2
  rw [hsuna, hsnxt] at hin
  have hflight : (UInt32.ofNat row.send.max.val - UInt32.ofNat row.send.una.val).toNat =
      row.send.max.val - row.send.una.val := by
    rw [UInt32.toNat_sub]; simp only [UInt32.toNat_ofNat']
    dsimp only [conn.Conn.send] at *
    omega
  rw [hflight] at hin
  obtain ⟨Z, hZ1, hZ2, rfl⟩ := lift_of_inRange32 hin (by dsimp only [conn.Conn.send] at *; omega)
  -- the segment's span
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
    held.2.1 (runsLaw laws) ready.iss_una unaNext nextMax occ'
  have hseq_le : built.plan.seq.val ≤ row.send.max.val := ready.plan_facts.seq_le_max
  have hZseq : built.plan.seq.val ≤ Z ∧ Z < end1.val := by
    unfold occupies at hocc
    rw [hseq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at hocc
    simp only [UInt32.toNat_ofNat'] at hocc
    dsimp only [conn.Conn.send] at *
    omega
  -- the go-back range: a position at or past SND.NXT
  have goBack : row.send.next.val ≤ Z → _ := fun hnz =>
    h.go_back_pending four Z hnz hZ1 (by dsimp only [conn.Conn.send] at *; omega)
  -- a segment at the ISS past SYN-SENT is the <SYN,ACK>
  have synAckAt : row.state ≠ .SynSent → Z = row.send.iss.val → row.send.next.val ≤ Z →
      x.seg.isSynAck = true ∧ (sndState a q).iss = some (UInt32.ofNat Z) := by
    intro notSynSent hz hnz
    have seqIss : built.plan.seq.val = row.send.iss.val := by
      dsimp only [conn.Conn.send] at *
      omega
    have synBit : built.plan.flags.val.testBit 1 = true := by
      by_contra nb
      have nb' : built.plan.flags.val.testBit 1 = false := by simpa using nb
      -- no SYN: text or the FIN at the ISS, both past it
      rcases Nat.eq_zero_or_pos built.plan.text.val with t0 | tpos
      · have finBit : built.plan.flags.val.testBit 0 = true := by
          by_contra nf
          have nf' : built.plan.flags.val.testBit 0 = false := by simpa using nf
          have hev := hcur.end_val
          rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
            TcpLayerTopRowEmitRecords.finMask_testBit', nb', nf'] at hev
          simp only [Bool.false_eq_true, ↓reduceIte] at hev
          exact hoccP (UScalar.eq_of_val_eq (by omega))
        obtain ⟨_, _, _, hend, _⟩ := hfinOk finBit
        have := htext_acked
        cases hf : row.incarnation.send.fin with
        | None => exact absurd hf (hfinOk finBit).1
        | Queued =>
          have := (flagFacts.fin_queued_at_next finBit hf).2
          have hne : row.send.next.val ≠ row.send.iss.val := fun e =>
            this (UScalar.eq_of_val_eq e)
          dsimp only [conn.Conn.send] at *
          omega
        | Sent at0 =>
          have := reads.fin_past_iss four at0 hf
          rcases flagFacts.fin_sent_fresh finBit at0 hf with e | ⟨_, ne⟩
          · dsimp only [conn.Conn.send] at *
            omega
          · have hne : row.send.next.val ≠ row.send.iss.val := fun e =>
              ne (UScalar.eq_of_val_eq e)
            dsimp only [conn.Conn.send] at *
            omega
      · have := htext_acked tpos
        dsimp only [conn.Conn.send] at *
        omega
    have flagsEq := flagFacts.syn_flags synBit
    have ackBit : built.plan.flags.val.testBit 4 = true := by
      rw [flagsEq]
      cases hs : row.incarnation.state <;>
        first
        | exact absurd hs notSynSent
        | (rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide)
    refine ⟨?_, ?_⟩
    · unfold Segment.isSynAck
      rw [hsyn, hack, synBit, ackBit]
      rfl
    · show (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat Z)
      rw [hsiss, hz]
  have fromRange : row.send.next.val ≤ Z →
      (x.seg.isSynAck = true ∧ (sndState a q).iss = some (UInt32.ofNat Z) ∧
          (ourSyns q).any (·.isSynAck) = false) ∨
      (x.seg.isSynAck = true ∧ (sndState a q).iss = some (UInt32.ofNat Z) ∧
          Reply.synAck ∈ owedReplies a q) ∨
      (∃ k t, k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
        earliestOutstanding a (proj (tr.take k)) ≠ none ∧
        outstanding (sndState a (proj (tr.take k))) (UInt32.ofNat Z) = true ∧
        ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
          occupies s.seg (UInt32.ofNat Z) = false ∨
            streamSend a (proj (tr.take j)) s.seg = false) := by
    intro hnz
    rcases goBack hnz with ⟨k, t, hk, hko, hkp, hno⟩ | ⟨hz, hsa, hps⟩ | ⟨hz, hsa, howed⟩
    · exact Or.inr (Or.inr ⟨k, t, (List.getElem?_eq_some_iff.mp hk).1, hk, hko, hkp,
        fun j hkj _ s m' hj => hno j s m' hkj hj⟩)
    · left
      -- the peer's SYN is in the log: the row is past SYN-SENT, and the segment at the ISS is
      -- the SYN,ACK
      have notSynSent : row.state ≠ .SynSent := by
        intro st
        have ph := hrm.phase_eq
        unfold rowPhase at ph
        simp only [st, hissMax, ↓reduceIte] at ph
        have none := peerSyn_none_of_synSent ph
        rw [hps] at none
        cases none
      exact ⟨(synAckAt notSynSent hz hnz).1, (synAckAt notSynSent hz hnz).2, hsa⟩
    · -- the passive SYN retry owes the <SYN,ACK> again: a SYN-SENT log owes nothing
      have notSynSent : row.state ≠ .SynSent := fun st => by
        have none := (reads.syn_sent st).no_owed
        rw [none] at howed
        cases howed
      exact Or.inr (Or.inl ⟨(synAckAt notSynSent hz hnz).1, (synAckAt notSynSent hz hnz).2, howed⟩)
  by_cases hnz : row.send.next.val ≤ Z
  · rcases fromRange hnz with hsa | hre | htm
    · exact Or.inr (Or.inr (Or.inr (Or.inl hsa)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hre))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr htm))))
  -- below SND.NXT: a segment owed again
  have hbelow : Z < row.send.next.val := Nat.lt_of_not_le hnz
  obtain ⟨src, srcEq, -, srcPlan⟩ := ready.plan_source occ'
  have esend : src.incarnation.send = row.incarnation.send :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have esack : src.sacked = row.sacked :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have eres : src.incarnation.resend = row.incarnation.resend :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
  have ecold : src.incarnation.send_cold = row.incarnation.send_cold :=
    by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
  have issNext : row.send.iss.val ≤ row.send.next.val := Nat.le_trans issUna unaNext
  have unaMax : row.send.una.val ≤ row.send.max.val := Nat.le_trans unaNext nextMax
  have hinv : TcpLayerSackInv.SackBoardInv (runsLaw laws) row :=
    (rows.slot_wf at_ row slot).sack_board
  -- a row with an open loss episode is in fast recovery, and the reverse
  have acked : row.congestion.recovery = .Fast → row.send.iss.val < row.send.una.val := by
    intro fast
    by_contra notAcked
    have same : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send] at *
      omega)
    rcases (rows.syn_una_iss_sync at_ row slot four).2 same with e | e | e | e
    · exact (reads.syn_sent e).not_fast fast
    · exact (reads.syn_recv_fresh e).not_fast fast
    · exact (reads.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact (reads.fw1_syn_cong (Or.inr e) same).1.not_fast fast
  have estOf : row.congestion.recovery = .Fast → established inc.agreed inc.proto = true :=
    fun fast => by
      have ack := acked fast
      have hsa := (hrm.snd_sync four hissMax).2.2.2.1
      have hps : (peerSyn inc.proto).isSome = true := by
        cases hpp : peerSyn inc.proto with
        | some _ => rfl
        | none =>
          exfalso
          have ph := hrm.phase_eq
          have s1 : row.state ≠ .SynSent := fun st => by
            have e := congrArg UScalar.val
              ((rows.syn_una_iss_sync at_ row slot four).1 (Or.inl st))
            dsimp only [conn.Conn.send] at *
            omega
          have s2 : row.state ≠ .SynReceived := fun st => by
            have e := congrArg UScalar.val
              ((rows.syn_una_iss_sync at_ row slot four).1 (Or.inr st))
            dsimp only [conn.Conn.send] at *
            omega
          unfold phase established at ph
          rw [hpp] at ph
          unfold rowPhase at ph
          cases hs : row.state <;> simp [hs] at ph s1 s2 four <;>
            first
            | exact False.elim four
            | (split at ph <;> cases ph)
      unfold established
      rw [hsa, decide_eq_true ack]
      simp [hps]
  have openOf : row.congestion.recovery = .Fast →
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := fun fast => by
    obtain ⟨_, _, _, _, _, fastIff, inRec, _⟩ := hrm.cong_sync four (estOf fast)
    exact (fastIff.mp fast).elim inRec id
  rcases TcpLayerTopTimersBurstSent.plan_owed_origin _ _ _ _ src built.plan
      (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
      (fun _ _ => by rw [esend]; exact unaNext) (fun _ => by rw [esend]; exact nextMax)
      (fun _ => by rw [esend]; exact unaMax) srcPlan occ' with
    atNext | ⟨firstOwed, first⟩ | ⟨lostOwed, lost⟩ | ⟨_, running, chosen⟩
  · -- from SND.NXT: not below it
    exfalso
    have e := congrArg UScalar.val atNext
    rw [esend] at e
    dsimp only [conn.Conn.send] at *
    omega
  · -- the first unacknowledged segment again
    have rfirst : row.resend = .First := by
      change row.incarnation.resend = .First
      rw [← eres]; exact firstOwed
    rcases sackRow.first_owed four rfirst hlt with ⟨fast, hep, hrxt, hev⟩ | ⟨_, hnxt⟩
    swap
    · exfalso
      dsimp only [conn.Conn.send] at *
      omega
    left
    have hap : TcpProtoSpec.SackRecovery.Apart
        (TcpLayerSackInv.boardOf ((runsLaw laws).view src.sacked.rows) src.sacked.len) := by
      rw [esack]; exact hinv.apart
    obtain ⟨-, -, atUna, -⟩ := TcpLayerSackRecovery.plan_first_rfc _ _ _ _ (runsLaw laws) src
      built.plan first hap (by rw [esend]; exact unaMax)
    have seqUna : built.plan.seq = row.send.una := by
      have e := atUna (Or.inr ⟨by rw [ecold, esend]; exact hrxt, by
        rw [esack, esend]
        unfold TcpProtoSpec.SackRecovery.sacked
        rw [List.any_eq_false]
        intro r hr
        have hw := (hinv.within r hr).1
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
        intro hle
        dsimp only [conn.Conn.send] at *
        omega⟩)
      rw [esend] at e
      exact e
    have noSyn : built.plan.flags.val.testBit 1 = false := by
      cases hb : built.plan.flags.val.testBit 1 with
      | false => rfl
      | true =>
        exfalso
        have e1 := congrArg UScalar.val (flagFacts.syn_at_iss hb).1
        have e2 := congrArg UScalar.val seqUna
        have := acked fast
        dsimp only [conn.Conn.send] at *
        omega
    have hfirst : x.seg.firstDataSeq = (sndState a q).una := by
      show x.seg.firstDataSeq = (sndState inc.agreed inc.proto).una
      unfold Segment.firstDataSeq
      rw [hsuna, hsyn, noSyn, hseq, seqUna]
      simp
    refine ⟨hep, ?_⟩
    rcases hev with ⟨hfresh, hd⟩ | hp
    · left
      refine ⟨?_, Or.inr ⟨hfirst, ?_⟩⟩
      · -- not resent in the episode: HighRxt is at or below SND.UNA
        cases hz : episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat Z) with
        | false => rfl
        | true =>
          exfalso
          rcases h.rxt_high four hep Z hZ1 (by dsimp only [conn.Conn.send] at *; omega) hz with
            lt | ⟨p, _, _, e⟩
          · dsimp only [conn.Conn.send] at *
            omega
          · have zUna : Z = row.send.una.val := by
              rcases e with e | e
              · exact e
              · dsimp only [conn.Conn.send] at *
                omega
            rw [zUna, hfresh] at hz
            cases hz
      · rcases hd with d | sd | ⟨k, t, z, hk, hkt, hnone, hopen, hlost, huna⟩
        · exact Or.inl d
        · exact Or.inr (Or.inl sd)
        · exact Or.inr (Or.inr ⟨k, t, z, hk, hkt, hnone, hopen, hlost, huna⟩)
    · right
      obtain ⟨j, r, m', hj, hjr, hjo, hjn, hju, hjs⟩ := hp
      exact ⟨hfirst, j, r, m', hj, hjr, hjo, hjn, hju, fun i s n hji hi hs => hjs i s n hji hi hs _⟩
  · -- a lost segment of the scoreboard
    have rlost : row.incarnation.resend = .Lost := by rw [← eres]; exact lostOwed
    have fast : row.congestion.recovery = .Fast := h.lost_owed four hlt rlost
    have hep := openOf fast
    obtain ⟨tpos, _, rxtLe, lostAt, lostFin⟩ :=
      TcpLayerTopStreamRetxLost.lost_plan_lost rows slot four sackRow hrm (estOf fast) srcEq lost
    obtain ⟨_, hbufEnd, noSynL⟩ := hspan tpos
    left
    refine ⟨hep, Or.inl ⟨?_, Or.inl ?_⟩⟩
    · cases hz : episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat Z) with
      | false => rfl
      | true =>
        exfalso
        rcases h.rxt_high four hep Z hZ1 (by dsimp only [conn.Conn.send] at *; omega) hz with
          lt | ⟨p, hp, pz, e⟩
        · dsimp only [conn.Conn.send] at *
          omega
        · -- the FIN lies past every octet of the text, which starts at or past HighRxt and
          -- SND.UNA
          have hfinPos := (finSlot p hp).1
          unfold textStart at hfinPos
          rcases e with e | e <;>
          · dsimp only [conn.Conn.send] at *
            omega
    · by_cases hzt : Z < built.plan.seq.val + built.plan.text.val
      · exact lostAt Z hZseq.1 hzt
      · -- past the text: the FIN the segment carries
        have finBit : built.plan.flags.val.testBit 0 = true := by
          by_contra nf
          have nf' : built.plan.flags.val.testBit 0 = false := by simpa using nf
          have hev := hcur.end_val
          rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
            TcpLayerTopRowEmitRecords.finMask_testBit', noSynL, nf'] at hev
          simp only [Bool.false_eq_true, ↓reduceIte] at hev
          omega
        have hev := hcur.end_val
        rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
          TcpLayerTopRowEmitRecords.finMask_testBit', noSynL, finBit] at hev
        simp only [Bool.false_eq_true, ↓reduceIte] at hev
        have zEnd : Z = built.plan.seq.val + built.plan.text.val := by omega
        rw [zEnd]
        exact lostFin finBit
  · -- a path repair: every position it sends again is backed by the arming reduction
    have source : TcpLayerPathRetry.PlanSource mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row src built.plan :=
      ⟨by have e := congrArg (fun r : conn.Conn Bf Rn => r.flight) srcEq; exact e, esend,
        by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.agreed) srcEq; exact e,
        by have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.recover) srcEq
           exact e,
        running, chosen⟩
    have maxLim := ((rows.slot_wf at_ row slot).connected four).max_lt_limit
    right; right; left
    refine source.arm retry flightWf maxLim hZseq.1 ?_
    obtain ⟨_, _, _, _, _, _, payload⟩ := TcpLayerFlight.plan_path_retry_some_pure chosen
    cases payload with
    | data tpos _ _ =>
      by_cases hzt : Z < built.plan.seq.val + built.plan.text.val
      · exact Or.inl hzt
      · obtain ⟨_, _, noSynP⟩ := hspan tpos
        have finBit : built.plan.flags.val.testBit 0 = true := by
          by_contra nf
          have nf' : built.plan.flags.val.testBit 0 = false := by simpa using nf
          have hev := hcur.end_val
          rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
            TcpLayerTopRowEmitRecords.finMask_testBit', noSynP, nf'] at hev
          simp only [Bool.false_eq_true, ↓reduceIte] at hev
          omega
        have hev := hcur.end_val
        rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
          TcpLayerTopRowEmitRecords.finMask_testBit', noSynP, finBit] at hev
        simp only [Bool.false_eq_true, ↓reduceIte] at hev
        obtain ⟨_, at_, sentSrc, lowSrc⟩ := TcpLayerFlight.plan_path_retry_fin_pending chosen finBit
        rw [esend] at sentSrc lowSrc
        have finPos := (finSlot at_ sentSrc).1 lowSrc
        obtain ⟨_, _, _, bufLow, bufHigh⟩ := hfinOk finBit
        have bufEnd := bufHigh tpos
        have ackedSyn := htext_acked tpos
        refine Or.inr ⟨finBit, at_, sentSrc, ?_⟩
        unfold textStart at finPos
        dsimp only [conn.Conn.send] at *
        omega
    | fin _ _ sentSrc noText flags _ _ _ =>
      have finBit : built.plan.flags.val.testBit 0 = true := by
        rw [flags, arrive.ACK_eq, arrive.FIN_eq]; decide
      have noSynP : built.plan.flags.val.testBit 1 = false := by
        rw [flags, arrive.ACK_eq, arrive.FIN_eq]; decide
      have hev := hcur.end_val
      rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
        TcpLayerTopRowEmitRecords.finMask_testBit', noSynP, finBit] at hev
      simp only [Bool.false_eq_true, ↓reduceIte] at hev
      have text0 : built.plan.text.val = 0 := by rw [noText]; rfl
      rw [esend] at sentSrc
      exact Or.inr ⟨finBit, built.plan.seq, sentSrc, by omega⟩

#print axioms row_retxTim_new

end TcpLayerTopStreamRetx

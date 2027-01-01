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
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Row.Recovery.ProbeApart
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.R1.FreshText
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitDeferredOrigin
import TcpLayer.Lemmas.Row.EmitRecords.MaySend
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitStateOfNoFin
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.Origin
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Sent
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import TcpLayer.Lemmas.Timers.Tick.Row.FirstProbe
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.Push
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsR1: the R1 row facts across a row emit

`R1Row.sent` from the native `Conn::sent` and the emit's log:

* A send with data outstanding before it, or with a deferred first handoff, keeps the R1 count,
  the reported mark (`sent_advised_cases`) and the stall; the probe clock is only started from
  `FAR` and a probe only answered `No` (`sent_probe_cases`), and first text has no answer yet
  (`fresh_text_unanswered`), so the clock clause carries.
* A send from nothing outstanding with no deferred handoff that puts data outstanding restarts
  the count at zero and clears the mark (the timer is stopped or held, `unheld_deferred`).
* After the send the row may send SND.UNA next only when the segment did not carry it
  (`emit_may`) and is no SYN, so the advice, the probes answered and the first <SYN,ACK> carry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery MaySendUna)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **The R1 row facts across the emit.** -/
theorem emit_r1 (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    TcpLayerTopRowRecovery.R1Row row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hproto2 : proj (entries inc.log ++ [Entry.sent tx more]) = inc.proto ++ [.sent tx] :=
    TcpLayerTopRowRecovery.proj_snoc_sent (entries inc.log) tx more
  have issUna := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).iss_le_una
  have unaNext := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
  have nextMax := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hiss : row'.incarnation.send.iss = row.incarnation.send.iss := C.hcore.send_iss_eq
  have hwin : row'.incarnation.send.window = row.incarnation.send.window := C.hcur.window
  have hset : row'.settings = row.settings := C.hcore.settings_eq
  have hmaxv : row'.incarnation.send.max.val = max end1.val row.incarnation.send.max.val :=
    C.hcur.max_val
  have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val :=
    unaNext.trans nextMax
  have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hseg : tx.seg = seg := by rw [C.htx]
  have segLen : tx.seg.segLen + s'.built.plan.seq.val = end1.val := by
    have e := C.hcur.end_val
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
      TcpLayerTopRowEmitRecords.finMask_testBit'] at e
    rw [e, hseg]
    unfold Segment.segLen
    rw [C.hdlen, C.hsyn, C.hfin]
    split_ifs <;> omega
  obtain ⟨advReset, advKeep⟩ := sent_advised_cases _ _ _ _ s'.clock row row' s'.built C.hsent (h.probe_apart C.hrm0 C.hfour)
  obtain ⟨stReset, stKeep⟩ := sent_stall_cases _ _ _ _ s'.clock row row' s'.built C.hsent (h.probe_apart C.hrm0 C.hfour)
  -- a row that is not running has nothing outstanding and no deferred handoff
  have idleOf : ¬ (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
      row.send.una = row.send.max ∧ row.retrans.first_handoff = .None := by
    intro nr
    refine ⟨UScalar.eq_of_val_eq ?_, ?_⟩
    · have : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val := fun lt => nr (Or.inl lt)
      change row.incarnation.send.una.val = row.incarnation.send.max.val
      omega
    · cases hf : row.retrans.first_handoff
      · rfl
      · exact absurd (Or.inr hf) nr
  -- a send after which the row may send SND.UNA again carried nothing, or text past SND.UNA
  have pastUna : MaySendUna row' → occupies tx.seg (TcpLayerTopRowRecovery.r1Pos row) = false := by
    intro may
    have atSeq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val := by rw [hseg]; exact C.hseq
    unfold occupies TcpLayerTopRowRecovery.r1Pos
    rw [atSeq, TcpLayerAcceptable.inRange32_eq, decide_eq_false_iff_not]
    rcases (emit_may C may).2 with empty | above
    · have := congrArg UScalar.val empty
      omega
    · have text := TcpLayerTopTimersRowEmitStreamPush.ready_text_le _ _ _ _ _ _ _ C.ready C.hspan
      have room := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).send_room.1
      have ends := C.hcur.end_val
      simp only [UInt32.toNat_ofNat']
      dsimp only [conn.Conn.send] at *
      split_ifs at ends <;> omega
  have noSyn : MaySendUna row' → tx.seg.header.flags.syn = false := by
    intro may
    by_contra syn
    have syn : tx.seg.header.flags.syn = true := by simpa using syn
    have atIss := congrArg UScalar.val
      (C.hplan.1.syn_at_iss (C.hsyn.symm.trans (hseg ▸ syn))).1
    have occupied : 0 < tx.seg.segLen := by unfold Segment.segLen; simp [syn]
    rcases (emit_may C may).2 with empty | above
    · have := congrArg UScalar.val empty
      omega
    · dsimp only [conn.Conn.send] at *
      omega
  -- a running row after a send from a row that was not running: the send started the stall
  have started : ¬ (row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred) →
      (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row.retrans.first_handoff = .None ∧
        (row.incarnation.timers.retransmit = seq.FAR ∨ row.incarnation.ecn.timer_hold = true) ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        (0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) := by
    intro nr run'
    obtain ⟨hidle, hfh⟩ := idleOf nr
    have hfh' : row'.retrans.first_handoff = .None := by
      rcases C.hpost.first_handoff_cleared_or_kept with cleared | kept
      · exact cleared
      · exact kept.trans hfh
    have flight' := run'.resolve_right (fun held => by rw [hfh'] at held; cases held)
    have occ : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
      by_contra absent
      have hend : end1 = s'.built.plan.seq := by
        by_contra distinct
        exact absent (C.hcur.end_ne.mp distinct)
      have hv := congrArg UScalar.val hidle
      change row'.incarnation.send.una.val < row'.incarnation.send.max.val at flight'
      rw [hu, hmaxv, hend] at flight'
      change row.incarnation.send.una.val = row.incarnation.send.max.val at hv
      have mx : max s'.built.plan.seq.val row.incarnation.send.max.val =
          row.incarnation.send.max.val := Nat.max_eq_right seqLe
      omega
    have farHold : row.incarnation.timers.retransmit = seq.FAR ∨
        row.incarnation.ecn.timer_hold = true := by
      by_contra hn
      rw [not_or] at hn
      have d := (h.deferred_origin C.hfour).unheld_deferred
        (fun e => by have hf := C.hfour; rw [e] at hf; exact hf)
        (fun e => by have hf := C.hfour; rw [e] at hf; exact hf)
        (C.ready.occupied_not_time_wait occ) hidle hn.1 (by simpa using hn.2)
      rw [hfh] at d
      cases d
    exact ⟨hfh, farHold, hidle.symm, occ⟩
  have four' : HasFourTuple row'.state := by
    have e := C.hpost.state_eq
    have f := C.hfour
    change HasFourTuple row'.incarnation.state
    change HasFourTuple row.incarnation.state at f
    rw [e]
    split
    · split <;> trivial
    · exact f
  -- the oldest RTO position after the send, when the row was running
  have hiss' : row'.incarnation.send.iss.val ≤ row'.incarnation.send.una.val := by
    rw [hiss, hu]; exact issUna
  have unaMax' : row'.incarnation.send.una.val ≤ row'.incarnation.send.max.val := by
    rw [hu, hmaxv]; exact le_trans unaMax (Nat.le_max_right _ _)
  have eoAfter : row'.incarnation.send.una.val < row'.incarnation.send.max.val →
      earliestOutstanding inc.agreed (inc.proto ++ [.sent tx]) =
        some (UInt32.ofNat row.send.una.val) := by
    intro flight'
    have e := TcpLayerTopTimersTickRow.earliestOutstanding_of_row C.hrm' four'
      hiss' unaMax' (emit_flight_bound C four')
    rw [ite_eq_left flight'] at e
    change earliestOutstanding inc.agreed (proj (entries (Inc.appendOwn inc
      [.entry (.sent tx more)]).log)) = _ at e
    rw [hent, hproto2] at e
    rw [e]
    change some (UInt32.ofNat row'.incarnation.send.una.val) = _
    rw [hu]
  refine h.r1.sent (fun _ => C.hfour) hu C.hpost.recover_eq C.hpost.recovery_eq
    rfl hent ?_ ?_ ?_ ?_ ?_ ?_
    ?_ (fun on => by rw [hset] at on; exact on) ?_
  · -- a counted timeout of SND.UNA is of a running stall
    intro pos
    by_contra nr
    obtain ⟨hidle, hfh⟩ := idleOf nr
    have flight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
      eo_none_of_rm C.hrm0 C.hfour hidle (issUna.trans unaMax)
    have origin : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
      (h.handoff_sync C.hfour hidle).2 hfh
    rw [retransmissionTimeouts_of_no_position _ _ _ (by simp [earliestRtoPosition, flight, origin])]
      at pos
    exact absurd pos (Nat.lt_irrefl 0)
  · -- the next send of SND.UNA
    exact fun may => ⟨(emit_may C may).1, fun _ => pastUna may⟩
  · -- the probes answered
    intro _ may pa
    change probesAnswered inc.agreed
      (proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)) = false at pa
    rw [hent, hproto2, TcpLayerTopTimersRowEmitActive.probesAnswered_snoc_sent _ _ _
      (TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent _ _ _)] at pa
    have np : isEffProbe inc.agreed inc.proto tx.seg = false := by
      by_contra probe
      simp only [isEffProbe, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at probe
      obtain ⟨⟨octet, atUna⟩, _⟩ := probe
      have filled : 0 < tx.seg.segLen := by
        unfold Segment.segLen
        rcases (Bool.or_eq_true _ _).mp octet with text | fin
        · have := bne_iff_ne.mp text
          omega
        · simp [fin]
      have past := pastUna may
      have sent : row.send.iss.val < row.send.max.val := by
        rcases (emit_may C may).2 with empty | above
        · have := congrArg UScalar.val empty
          omega
        · dsimp only [conn.Conn.send] at *
          omega
      unfold Segment.firstDataSeq at atUna
      unfold occupies at past
      rw [(C.hrm0.snd_sync C.hfour sent).2.1] at atUna
      simp [noSyn may, TcpLayerAcceptable.inRange32_eq, TcpLayerTopRowRecovery.r1Pos] at atUna past
      rw [atUna] at past
      simp at past
      omega
    rw [np] at pa
    exact pa
  · -- the first <SYN,ACK> is still to go
    rintro ⟨same, issMax, peer, syns⟩ may
    have noSyn : tx.seg.isSyn = false := noSyn may
    have hp : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
      change proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = _
      rw [hent, hproto2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change row'.incarnation.send.una = row'.incarnation.send.iss
      rw [hu, hiss]; exact same
    · change row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hiss, hmaxv]
      exact lt_of_lt_of_le issMax (Nat.le_max_right _ _)
    · rw [hp]
      have rxsEq : rxs (inc.proto ++ [.sent tx]) = rxs inc.proto := by
        simp [rxs, List.filterMap_append, Event.rx?]
      unfold peerSyn
      rw [rxsEq]
      exact peer
    · rw [hp]
      have txsEq : txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] := by
        simp [txs, List.filterMap_append, Event.tx?]
      unfold ourSyns
      rw [txsEq, List.map_append, List.filter_append]
      simp only [List.map_cons, List.map_nil, List.filter_cons, noSyn, Bool.false_eq_true,
        ↓reduceIte, List.filter_nil, List.append_nil]
      exact syns
  · -- the stall runs across a send that is no probe of the closed window
    intro plain k st
    have hlen := TcpLayerTopRowRecovery.sameR1Stall_lt st
    -- a physical stall: the row was in flight, and so is the row after it
    have physical : ∀ k, sameStall inc.agreed (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
          (entries inc.log).length →
        row.incarnation.send.una.val < row.incarnation.send.max.val := by
      intro k ss
      by_contra nf
      have hidle : row.send.una = row.send.max :=
        UScalar.eq_of_val_eq (by
          change row.incarnation.send.una.val = row.incarnation.send.max.val; omega)
      have flight := eo_none_of_rm C.hrm0 C.hfour hidle (issUna.trans unaMax)
      have out := (ss.2.1 (entries inc.log).length (Nat.le_of_lt ss.1) (Nat.le_refl _)).1
      rw [List.take_length] at out
      unfold outstanding at out
      simp only [Bool.and_eq_true] at out
      have ne : (sndState inc.agreed (proj (entries inc.log))).una ≠
          (sndState inc.agreed (proj (entries inc.log))).nxt := by
        intro eq
        rw [eq] at out
        simp [TcpLayerAcceptable.inRange32_eq] at out
      have eo : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = true := by
        unfold earliestOutstanding
        simp [out.1, ne]
      rw [flight] at eo
      cases eo
    have flightExt : ∀ k, sameStall inc.agreed (entries inc.log) (TcpLayerTopRowRecovery.r1Pos row) k
          (entries inc.log).length →
        sameStall inc.agreed (entries inc.log ++ [Entry.sent tx more])
          (TcpLayerTopRowRecovery.r1Pos row) k (entries inc.log ++ [Entry.sent tx more]).length := by
      intro k ss
      have flight := physical k ss
      have flight' : row'.incarnation.send.una.val < row'.incarnation.send.max.val := by
        rw [hu, hmaxv]; exact lt_of_lt_of_le flight (Nat.le_max_right _ _)
      have issSome : (sndState inc.agreed inc.proto).iss.isSome = true := by
        have out := (ss.2.1 (entries inc.log).length (Nat.le_of_lt ss.1) (Nat.le_refl _)).1
        rw [List.take_length] at out
        unfold outstanding at out
        simp only [Bool.and_eq_true] at out
        exact out.1
      have unaEnd : (sndState inc.agreed (proj (entries inc.log ++ [Entry.sent tx more]))).una =
          (sndState inc.agreed (proj (entries inc.log))).una := by
        rw [hproto2]
        exact TcpLayerTopTimersRowEmitActive.sndState_una_snoc_sent_of_not_first_syn _ _ _
          (Or.inl issSome)
      have outEnd : outstanding (sndState inc.agreed (proj (entries inc.log ++ [Entry.sent tx more])))
          (TcpLayerTopRowRecovery.r1Pos row) = true := by
        rw [hproto2]
        exact TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding (eoAfter flight')
      have takeEnd : (entries inc.log ++ [Entry.sent tx more]).take
          (entries inc.log ++ [Entry.sent tx more]).length = entries inc.log ++ [Entry.sent tx more] :=
        List.take_length
      refine ⟨by have := ss.1; simp; omega, fun j hj1 hj2 => ?_, fun j r m hj1 hj2 hgj => ?_⟩
      · rw [takeEnd, unaEnd]
        by_cases hjL : j ≤ (entries inc.log).length
        · rw [List.take_append_of_le_length hjL]
          have h1 := ss.2.1 j hj1 hjL
          rw [List.take_length] at h1
          exact h1
        · have hj_eq : j = (entries inc.log).length + 1 := by simp at hj2; omega
          subst hj_eq
          have hlen_eq : (entries inc.log ++ [Entry.sent tx more]).length =
              (entries inc.log).length + 1 := by simp
          rw [← hlen_eq, List.take_length]
          exact ⟨outEnd, unaEnd⟩
      · by_cases hjL : j < (entries inc.log).length
        · rw [List.getElem?_append_left hjL] at hgj
          rw [List.take_append_of_le_length (Nat.le_of_lt hjL),
            List.take_append_of_le_length (by omega)]
          exact ss.2.2 j r m hj1 hjL hgj
        · exfalso
          have hj_eq : j = (entries inc.log).length := by simp at hj2; omega
          subst hj_eq
          simp at hgj
    -- the oldest RTO position after the send
    have hpos' : earliestRtoPosition inc.agreed (entries inc.log ++ [Entry.sent tx more]) =
        some (TcpLayerTopRowRecovery.r1Pos row) := by
      by_cases flight' : row'.incarnation.send.una.val < row'.incarnation.send.max.val
      · simp only [earliestRtoPosition, hproto2, eoAfter flight', Option.some_or]
      · have idle' : row'.send.una = row'.send.max :=
          UScalar.eq_of_val_eq (by
            change row'.incarnation.send.una.val = row'.incarnation.send.max.val; omega)
        have none' : earliestOutstanding inc.agreed (inc.proto ++ [.sent tx]) = none := by
          have e := eo_none_of_rm C.hrm' four' idle' (hiss'.trans unaMax')
          change earliestOutstanding inc.agreed (proj (entries (Inc.appendOwn inc
            [.entry (.sent tx more)]).log)) = none at e
          rw [hent, hproto2] at e
          exact e
        have idle : row.send.una = row.send.max := by
          apply UScalar.eq_of_val_eq
          change row.incarnation.send.una.val = row.incarnation.send.max.val
          rw [hu, hmaxv] at flight'
          have := Nat.le_max_right end1.val row.incarnation.send.max.val
          omega
        have none0 := eo_none_of_rm C.hrm0 C.hfour idle (issUna.trans unaMax)
        rcases st with ss | ⟨_, ⟨o, _, _, act⟩, _⟩
        · exact absurd (physical k ss) (by
            have v := congrArg UScalar.val idle
            change row.incarnation.send.una.val = row.incarnation.send.max.val at v
            omega)
        · have at0 := (act (entries inc.log).length (Nat.le_of_lt hlen) (Nat.le_refl _)).1
          rw [List.take_length] at at0
          simp only [earliestRtoPosition, none0, Option.none_or] at at0
          simp only [earliestRtoPosition, hproto2, none', Option.none_or,
            deferredRtoOrigin_snoc_plain _ _ _ _ plain]
          exact at0
    exact TcpLayerTopRowRecovery.sameR1Stall_snoc_sent flightExt hpos' k st
  · -- a row that runs after the send did not send the probe of a closed window
    intro f run'
    by_cases flight' : row'.incarnation.send.una.val < row'.incarnation.send.max.val
    · refine isWindowProbe_false_of_position (m := more) (y := UInt32.ofNat row.send.una.val) ?_
      simp only [earliestRtoPosition, hproto2, eoAfter flight', Option.some_or]
    · have idle' : row'.send.una = row'.send.max :=
        UScalar.eq_of_val_eq (Nat.le_antisymm unaMax' (Nat.le_of_not_lt flight'))
      obtain ⟨_, _, _, _, position, _⟩ :=
        (emit_handoff_sync C h f idle').1 (run'.resolve_left flight')
      rw [hent] at position
      exact isWindowProbe_false_of_position position
  · -- the reported mark
    intro run' adv'
    by_cases r : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
    · refine ⟨?_, r⟩
      have k := advKeep run' (r.imp (fun lt e => by
        have := congrArg UScalar.val e
        change row.incarnation.send.una.val < row.incarnation.send.max.val at lt
        omega) id)
      change row'.incarnation.retrans.r1_advised = true at adv'
      rw [k] at adv'
      exact adv'
    · exfalso
      have off := advReset (started r run')
      change row'.incarnation.retrans.r1_advised = true at adv'
      rw [off] at adv'
      cases adv'
  · -- the zero-window clock
    intro f run' acked zero stopped
    by_cases r : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
    · have k := stKeep (r.imp (fun lt e => by
        have := congrArg UScalar.val e
        change row.incarnation.send.una.val < row.incarnation.send.max.val at lt
        omega) id)
      change row'.incarnation.retrans.retransmissions.val = 0
      rw [k.2 run']
      refine h.r1.clock C.hfour r ?_ ?_ ?_
      · intro e; apply acked
        change row'.incarnation.send.una = row'.incarnation.send.iss
        rw [hu, hiss]; exact e
      · change row'.incarnation.send.window = 0#u64 at zero
        rw [hwin] at zero; exact zero
      · obtain ⟨probeClock, ansYes⟩ := sent_probe_cases _ _ _ _ s'.clock row row' s'.built C.hsent (h.probe_apart C.hrm0 C.hfour) run'
        have open_ : row.state ≠ .TimeWait := fun closing => r.elim
          (fun flight => flight.ne (congrArg UScalar.val (C.hrm0.tw_una_max closing)))
          fun put => nomatch ((h.deferred_origin C.hfour).non_live_no_handoff (.inr (.inr closing))).symm.trans put
        have unprobed := TcpLayerTopTimersTickRow.unprobed_of_waits C.hrm0 C.hfour open_ r
        rcases stopped with far | yes
        · refine Or.inl (probeClock.elim (fun same => same.symm.trans far) fun ⟨off, _⟩ => ?_)
          exact off.resolve_right (absurd unprobed)
        · obtain ⟨answered, moved⟩ := TcpEffect.resendAnswered_iff.mp yes
          refine Or.inr (TcpEffect.resendAnswered_iff.mpr ⟨ansYes answered, fun flat => ?_⟩)
          have flat := congrArg UScalar.val flat
          have grew : row.incarnation.send.max.val < end1.val := by
            by_contra kept
            exact moved (UScalar.eq_of_val_eq (by rw [hmaxv, hu]; omega))
          exact nomatch answered.symm.trans (fresh_text_unanswered C (by rwa [hu, hiss] at acked)
            (by rwa [hwin] at zero) flat.symm grew)
    · change row'.incarnation.retrans.retransmissions.val = 0
      rw [(stReset (started r run')).2.1]
      rfl

end Emit

#print axioms emit_r1

end TcpLayerTopRowEmitRecords

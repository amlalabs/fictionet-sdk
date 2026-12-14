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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitLimitedSync
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsRecoveryB2: more `RowRecovery` clauses of the changed row across a row emit

`una_since_far`: a retry clock at the clock's last value (`retry_since = seq.FAR`) still has no
retransmission timer armed after the emit. A send moves `retry_since` only to `now`
(`sent_since_cases`), so a live `retry_since = seq.FAR` after it means `now = seq.FAR`, where every arm
saturates to `seq.FAR`; a send that keeps the old stall clock keeps a timer the old row had at
`seq.FAR`, or (from nothing outstanding) arms one at `now + RTO = seq.FAR`. -/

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
open TcpLayerTopTimersBurstSent (sentTupStep tupToConn sentAfterTuple sent_walk_prefix
  sent_tail_shape sent_cold_fields)
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.una_since_far` across the emit.** -/
theorem emit_una_since_far (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    UnaSinceFar row' := by
  intro _ hcase hfar
  have w_ft0 := (C.hRowsP.1.slot_wf at_ row C.hslot).connected
  obtain ⟨_, _, una_next, next_max, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, f_rto_lo, _⟩ := w_ft0 C.hfour
  have farMax : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have occupied (idle : row.send.una = row.send.max) (none : row.retrans.first_handoff = .None) :
      0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    have hfh' : row'.retrans.first_handoff = .None := by
      rcases C.hpost.first_handoff_cleared_or_kept with cleared | kept
      · exact cleared
      · exact kept.trans none
    have flight' := hcase.resolve_right (fun held => by rw [hfh'] at held; cases held)
    by_contra absent
    have hend : end1 = s'.built.plan.seq := by
      by_contra distinct
      exact absent (C.hcur.end_ne.mp distinct)
    have seqMax := C.ready.plan_facts.seq_le_max
    have same : row.incarnation.send.una.val = row.incarnation.send.max.val :=
      congrArg UScalar.val idle
    change row'.incarnation.send.una.val < row'.incarnation.send.max.val at flight'
    rw [C.hcur.una, C.hcur.max_val, hend, Nat.max_eq_right seqMax, same] at flight'
    exact Nat.lt_irrefl _ flight'
  obtain ⟨_, rel⟩ := C.hrel
  have member : inc ∈ cs (slotRecordId at_ row) := by rw [C.hcs_nm]; simp
  have times := TcpLayerTopRecoverable.entries_time_le_of_hostReads C.hR
    rel.clock_inv.host_time_le C.hrm0.in_names inc member
  have clockLast
      (clock : ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        some row.retrans.retry_since.val)
      (keep : row'.retrans.retry_since = row.retrans.retry_since) :
      s'.clock.val = 18446744073709551615 := by
    have time := TcpLayerTopTimersRtoRfc.ordinary_rto_time_le times clock
    have far := keep.symm.trans hfar
    rw [far, farMax] at time
    exact Nat.le_antisymm (by simpa only [farMax] using TcpLayerTopTimersTickRow.u64_val_le_far s'.clock) time
  have hclk : s'.clock.val = 18446744073709551615 := by
    have clocks := sent_stall_cases _ _ _ _ s'.clock row row' s'.built C.hsent
    have four := C.hfour
    rcases Nat.lt_or_eq_of_le C.ready.una_max with flight | equal
    · have active : row.send.max ≠ row.send.una :=
        fun same => Nat.ne_of_lt flight (congrArg UScalar.val same.symm)
      exact clockLast (h.retry four flight).1 (clocks.2 (Or.inl active)).1
    · have idle : row.send.una = row.send.max := UScalar.eq_of_val_eq equal
      cases marker : row.retrans.first_handoff with
      | Deferred => exact clockLast (h.retryDeferred four idle marker).2.1 (clocks.2 (Or.inr marker)).1
      | None =>
        have occ := occupied idle marker
        have arms : row.timers.retransmit = seq.FAR ∨ row.ecn.timer_hold = true := by
          by_cases off : row.timers.retransmit = seq.FAR
          · exact Or.inl off
          · cases holding : row.ecn.timer_hold with
            | true => exact Or.inr rfl
            | false =>
              have deferred := (h.deferred_origin C.hfour).unheld_deferred
                (fun state => by rw [state] at four; exact four)
                (fun state => by rw [state] at four; exact four)
                (C.ready.occupied_not_time_wait occ) idle off holding
              rw [marker] at deferred
              cases deferred
        rw [(clocks.1 ⟨marker, arms, idle.symm, occ⟩).1] at hfar
        exact (congrArg UScalar.val hfar).trans farMax
  obtain ⟨e2, cur2, timer, _, _, _, alloc⟩ :=
    TcpLayerTopTimersBurstSent.sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built f_rto_lo
      C.hsent
  have satur : min (s'.clock.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max =
      18446744073709551615 := by
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    rw [this, hclk]; omega
  by_contra hne
  have hneV : row'.incarnation.timers.retransmit.val ≠ 18446744073709551615 := by
    intro e; apply hne; apply UScalar.eq_of_val_eq; rw [farMax]; exact e
  have kept : row'.incarnation.timers.retransmit = row.incarnation.timers.retransmit := by
    rcases timer with k | a
    · exact k
    · exact absurd (a.trans satur) hneV
  have oldNe : row.incarnation.timers.retransmit ≠ seq.FAR := by
    intro e; exact hne (kept.trans e)
  -- the old row had nothing outstanding and no deferred first handoff
  have idleNone : row.incarnation.send.una = row.incarnation.send.max ∧
      row.incarnation.retrans.first_handoff = .None := by
    have cases := sent_since_cases _ _ _ _ s'.clock row row' s'.built C.hsent
    rcases cases with k | ⟨n, c⟩
    · have hsince : row.retrans.retry_since = seq.FAR := by
        change row'.incarnation.retrans.retry_since = seq.FAR at hfar
        rw [k] at hfar; exact hfar
      by_cases stall : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
      · exact absurd (h.una_since_far C.hfour stall hsince) oldNe
      · have hu : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
        have nf : ¬ row.incarnation.send.una.val < row.incarnation.send.max.val :=
          fun x => stall (Or.inl x)
        refine ⟨UScalar.eq_of_val_eq ?_, ?_⟩
        · omega
        · cases hfh : row.incarnation.retrans.first_handoff
          · rfl
          · exact absurd (Or.inr hfh) stall
    · rcases c with c | c
      · exact absurd c oldNe
      · exact ⟨c.symm, n⟩
  obtain ⟨idle, none⟩ := idleNone
  have hfh' : row'.incarnation.retrans.first_handoff = .None := by
    rcases C.hpost.first_handoff_cleared_or_kept with e | e
    · exact e
    · exact e.trans none
  have flight' : row'.incarnation.send.una.val < row'.incarnation.send.max.val := by
    rcases hcase with f | d
    · exact f
    · change row'.incarnation.retrans.first_handoff = .Deferred at d
      rw [hfh'] at d; cases d
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hm := C.hcur.max_val
  have seq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hidle : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg (·.val) idle
  have occ : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
    by_contra nocc
    have hend1 : end1 = s'.built.plan.seq := by
      by_contra hne1; exact nocc (C.hcur.end_ne.mp hne1)
    rw [hu, hm, hend1] at flight'
    omega
  have hseq := C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ
  have seqUna : s'.built.plan.seq = row.incarnation.send.una := by
    apply UScalar.eq_of_val_eq
    change row.incarnation.send.una.val ≤ s'.built.plan.seq.val at hseq
    omega
  have lower := alloc (cur2.end_ne.mpr occ) seqUna (by omega)
    (fun _ d => by rw [none] at d; cases d) hne
  rw [satur] at lower
  have hb : row'.incarnation.timers.retransmit.val < 2 ^ 64 := by
    have := row'.incarnation.timers.retransmit.hBounds; simpa using this
  omega

/-- The largest of `f` over a list bounds each member's value. -/
private theorem foldl_max_ge_of_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) (x : α), x ∈ xs → f x ≤ xs.foldl (fun n t => max n (f t)) init
  | [], _, _, hx => (List.not_mem_nil hx).elim
  | y :: ys, init, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine Nat.le_trans (Nat.le_max_right init (f x)) ?_
      clear hx
      have hmono : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun n t => max n (f t)) a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih => intro a; exact Nat.le_trans (Nat.le_max_left a (f z)) (ih _)
      exact hmono ys (max init (f x))
    · exact foldl_max_ge_of_mem f ys (max init (f y)) x hmem

/-- A log with an initial SYN of ours sent: SND.MAX is past the ISS (`OurSynIss`: the
first one is at the ISS and spans at most SND.MAX - ISS, and a SYN spans at least one). -/
private theorem iss_lt_max_of_ourSyn {Bf Rn : Type} {row : conn.Conn Bf Rn} {p : List Event}
    (ours : TcpLayerTopRowReads.OurSynIss row p)
    (one : 1 ≤ ((ourSyns p).filter (·.isInitialSyn)).length) :
    row.send.iss.val < row.send.max.val := by
  obtain ⟨sg, hsg⟩ := List.exists_mem_of_length_pos (by omega :
    0 < ((ourSyns p).filter (·.isInitialSyn)).length)
  obtain ⟨hmem, hinit⟩ := List.mem_filter.mp hsg
  unfold ourSyns at hmem
  obtain ⟨hmap, _⟩ := List.mem_filter.mp hmem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨o, ho⟩ : ∃ o, (txs p).find? (·.seg.isInitialSyn) = some o := by
    cases hf : (txs p).find? (·.seg.isInitialSyn) with
    | some o => exact ⟨o, rfl⟩
    | none => exact absurd hinit (by simpa using List.find?_eq_none.mp hf u hu)
  obtain ⟨_, span⟩ := ours o ho
  have hoMem : o ∈ txs p := List.mem_of_find?_eq_some ho
  have hoInit : o.seg.isInitialSyn = true := by
    have e := List.find?_some ho
    simpa using e
  have hoSyn : o.seg.isSyn = true := by
    unfold Segment.isInitialSyn at hoInit
    unfold Segment.isSyn
    simp only [Bool.and_eq_true] at hoInit
    exact hoInit.1
  have hfmem : o ∈ (txs p).filter
      (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq) :=
    List.mem_filter.mpr ⟨hoMem, by simp [hoSyn]⟩
  have hge := foldl_max_ge_of_mem (fun t : Tx => t.seg.segLen) _ 0 o hfmem
  have hpos : 1 ≤ o.seg.segLen := by
    have hs : o.seg.header.flags.syn = true := by
      unfold Segment.isSyn at hoSyn; simpa using hoSyn
    unfold Segment.segLen
    simp only [hs, ↓reduceIte]
    omega
  omega

/-- **`RowRecovery.syn_resent_timeout` across the emit.** A SYN-SENT row sends only its SYN, at
SND.NXT = ISS (`PlanFlagFacts.synSent_next_iss`). A log that now has two initial SYNs had one
before: our SYN was out (`OurSynIss`) and SND.NXT was back at the ISS, which only the SYN-SENT
retransmission timeout does, in timeout recovery (`SynSentFresh.rewound_timeout`); the send keeps
the recovery state (`SentCursor.recovery`). -/
theorem emit_syn_resent_timeout (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    row'.state = .SynSent →
      1 < ((ourSyns (Inc.appendOwn inc [.entry (.sent tx more)]).proto).filter
        (·.isInitialSyn)).length →
      row'.congestion.recovery = .Timeout := by
  intro st more'
  have st0 : row.state = .SynSent := by
    have st' : row'.incarnation.state = .SynSent := st
    rcases C.hcore.state_step with same | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact same.symm.trans st'
    · exact absurd (e.symm.trans st') (by intro q; cases q)
    · exact absurd (e.symm.trans st') (by intro q; cases q)
    · exact absurd (e.symm.trans st') (by intro q; cases q)
  have hrec : row'.congestion.recovery = row.congestion.recovery := C.hcur.recovery
  rw [hrec]
  by_cases old2 : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length
  · exact h.syn_resent_timeout st0 old2
  · have proto : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] := by
      show proj (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) = _
      rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
      exact TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent _ tx more
    rw [proto] at more'
    have grow : ((ourSyns (inc.proto ++ [.sent tx])).filter (·.isInitialSyn)).length ≤
        ((ourSyns inc.proto).filter (·.isInitialSyn)).length + 1 := by
      have e : ourSyns (inc.proto ++ [.sent tx]) =
          ourSyns inc.proto ++ ([tx.seg].filter (·.isSyn)) := by
        simp [ourSyns, txs, List.filter_append, List.map_append, List.filterMap_append, Event.tx?]
      rw [e, List.filter_append, List.length_append]
      have : (([tx.seg].filter (·.isSyn)).filter (·.isInitialSyn)).length ≤ 1 := by
        simp only [List.filter_cons, List.filter_nil]
        split <;> simp only [List.filter_cons, List.filter_nil] <;> (try split) <;> simp
      omega
    have one : 1 ≤ ((ourSyns inc.proto).filter (·.isInitialSyn)).length := by omega
    have reads : RowReads deviceMtu row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
    have fresh := reads.syn_sent st0
    exact fresh.rewound_timeout (iss_lt_max_of_ourSyn fresh.our_syn one)
      (C.hplan.1.synSent_next_iss st0)


/-- The SYN/FIN-masked SYN bit is the SYN bit. -/
theorem syn_and_eq_mask (f : U8) :
    ((f &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) = (f &&& arrive.SYN) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, UScalar.val_or]
  have hs : (arrive.SYN : U8).val = 2 := arrive.SYN_val
  have hf : (arrive.FIN : U8).val = 1 := arrive.FIN_val
  rw [hs, hf, Nat.land_assoc, show ((2 : Nat) ||| 1) &&& 2 = 2 from rfl]

theorem syn_and_ne_iff (f : U8) : (f &&& arrive.SYN) ≠ 0#u8 ↔ f.val.testBit 1 = true := by
  rw [← TcpLayerTopTimersRowEmitActive.synMask_testBit, syn_and_eq_mask]
  simp [bne_iff_ne]

/-- The changed row's flight is within the slot bound after the emit (`post_slot`). -/
private theorem emit_resent_span (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hf' : HasFourTuple row'.state) :
    row'.incarnation.send.max.val - row'.incarnation.send.una.val ≤ 1073741826 := by
  have hrm' := C.hrm'
  have hb := C.hbase
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have cr := (hb.post_slot hrm').1
  have w_ft := cr.slot_wf.connected
  exact (span_of_room (w_ft hf').send_room)

/-- **`RowRecovery.resent_sync` across the emit.** A send that occupies sequence space marks
its positions resent by the timer exactly as the native `timer_resent_end` moves
(`timer_resent_range_sent`: before our SYN is acknowledged every timeout
resend counts); a send that occupies nothing keeps both. -/
theorem emit_resent_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    ResentSync row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro hf'
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  obtain ⟨range0, bound0, unsent0, bit0, flight0⟩ := h.resent_sync C.hfour
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hiss' : row'.incarnation.send.iss = row.incarnation.send.iss := C.hcore.send_iss_eq
  have hm : row'.incarnation.send.max.val = max end1.val row.incarnation.send.max.val :=
    C.hcur.max_val
  have hrec' : row'.incarnation.congestion.recovery = row.incarnation.congestion.recovery :=
    C.hcur.recovery
  obtain ⟨hiu, hun, hnm, _, hspan⟩ := emit_send_wf C
  have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have span' := emit_resent_span C hf'
  rw [hu] at span'
  -- the native end
  obtain ⟨inT, hinT⟩ : ∃ b : Bool,
      b = (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false) :=
    ⟨_, rfl⟩
  have inTiff : inT = true ↔ row.incarnation.congestion.recovery = .Timeout := by
    rw [hinT]; cases row.incarnation.congestion.recovery <;> simp
  obtain ⟨endSeq, cursor, frontier⟩ := TcpLayerTopTimersBurstSent.sent_cursor_timeout
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s'.clock row row' s'.built (C.hRowsP.1.cold_mask_sound at_ row C.hslot) C.hsent
  have hee : endSeq = end1 := UScalar.eq_of_val_eq (by rw [cursor.end_val, C.hcur.end_val])
  subst hee
  have emitted : row'.send_cold.timer_resent_end.val =
      TcpLayerTopTimersEmitSent.timerResentEndAfter row.send_cold row.send.una row.send.iss
        s'.built.plan.seq row.send.max endSeq row.send.window
        (s'.built.plan.flags &&& arrive.SYN) inT := by
    by_cases hr : row.incarnation.congestion.recovery = .Timeout
    · rw [inTiff.mpr hr]
      exact frontier hr
    · have f : inT = false := by
        cases hb : inT
        · rfl
        · exact absurd (inTiff.mp hb) hr
      rw [f]
      change row'.incarnation.send_cold.timer_resent_end.val = _
      rw [C.hcur.resent_end]
      cases h2 : row.incarnation.congestion.recovery with
      | Timeout => exact absurd h2 hr
      | None => split <;> simp [TcpLayerTopTimersEmitSent.timerResentEndAfter, h2]
      | Fast => split <;> simp [TcpLayerTopTimersEmitSent.timerResentEndAfter, h2]
  -- the end stays at or below SND.MAX
  have endLe : row'.send_cold.timer_resent_end.val ≤ row'.send.max.val := by
    rw [emitted]
    change _ ≤ row'.incarnation.send.max.val
    rw [hm]
    unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
    split <;> ((try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
  have active : (timerResentPosition inc.agreed (entries inc.log) 0).1 = inT := by
    cases hb : (timerResentPosition inc.agreed (entries inc.log) 0).1
    · cases hi : inT
      · rfl
      · exact absurd (bit0.mpr (inTiff.mp hi)) (by rw [hb]; simp)
    · exact (inTiff.mpr (bit0.mp hb)).symm
  refine ⟨?_, endLe, ?_, ?_, ?_⟩
  · -- the range
    intro pos start finish _
    rw [hag, hent]
    by_cases occ : endSeq = s'.built.plan.seq
    · -- nothing occupied: SND.MAX, the end and the marks stay
      have endEq : row'.send_cold.timer_resent_end.val = row.send_cold.timer_resent_end.val := by
        rw [emitted, occ]
        exact TcpLayerTopTimersEmitSent.timerResentEndAfter_empty _ _ _ _ _ _ _ _
      have hlen : tx.seg.segLen = 0 := by
        have := congrArg UScalar.val occ
        (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
      have occF : occupies tx.seg (UInt32.ofNat pos) = false := by
        unfold occupies inRange32
        rw [hlen]
        cases SerialArithmetic.distance SerialArithmetic.tcpBits tx.seg.header.seq.toNat
            (UInt32.ofNat pos).toNat with
        | none => rfl
        | some d => simp
      have start0 : row.send.una.val ≤ pos := by
        change row.incarnation.send.una.val ≤ pos
        rw [← hu]; exact start
      have finish0 : pos < row.send.max.val := by
        change pos < row.incarnation.send.max.val
        change pos < row'.incarnation.send.max.val at finish
        rw [hm, occ] at finish
        (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
      rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
      dsimp only
      rw [show retransmits inc.agreed (proj (entries inc.log)) tx.seg (UInt32.ofNat pos) = false by
        unfold retransmits; simp [occF]]
      simp only [Bool.and_false, Bool.false_and, Bool.or_false]
      rw [endEq]
      exact range0 pos start0 finish0
        (TcpLayerTopTimersTickRtoOk.outstanding_pos_of_row C.hrm0 C.hfour hiu hspan start0 finish0)
    · -- an occupying send
      have occ' : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := C.hcur.end_ne.mp occ
      have una_next := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).una_le_next
      have next_max := ((C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour).next_le_max
      have seqGe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
        C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una una_next next_max occ'
      have ntw : row.incarnation.state ≠ .TimeWait := C.ready.occupied_not_time_wait occ'
      have seqLtEnd : s'.built.plan.seq.val < endSeq.val := by
        have hne : endSeq.val ≠ s'.built.plan.seq.val := fun e => occ (UScalar.eq_of_val_eq e)
        (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
      obtain ⟨_, -, -, het0⟩ :=
        (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc
          (by rw [C.hcs_nm]; simp)
      have stream := emit_stream C occ
      have synBit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 := by
        rw [htxseg]; exact C.hsyn
      have permitted : (!zeroWindowRegime inc.agreed inc.proto || tx.seg.header.flags.syn) =
          decide (0 < row.send.window.val ∨ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
            row.send.una = row.send.iss) := by
        rw [synBit]
        by_cases hui : row.send.una = row.send.iss
        · have rhs : decide (0 < row.send.window.val ∨ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
              row.send.una = row.send.iss) = true := decide_eq_true (Or.inr (Or.inr hui))
          rw [rhs]
          by_cases sentSyn : row.send.iss.val < row.send.max.val
          · obtain ⟨_, _, _, sa, _⟩ := C.hrm0.snd_sync C.hfour sentSyn
            have notAcked : (sndState inc.agreed inc.proto).synAcked = false := by
              rw [sa]
              apply decide_eq_false
              have e : row.send.una.val = row.send.iss.val := by rw [hui]
              (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
            unfold zeroWindowRegime
            rw [notAcked]
            rfl
          · -- our SYN has not gone: the plan is the SYN
            have nextIss : row.incarnation.send.next = row.incarnation.send.iss :=
              UScalar.eq_of_val_eq (by
                change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at sentSyn
                (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            have maxIss : row.incarnation.send.max = row.incarnation.send.iss :=
              UScalar.eq_of_val_eq (by
                change ¬ row.incarnation.send.iss.val < row.incarnation.send.max.val at sentSyn
                (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
            rw [C.ready.unsent_syn nextIss maxIss ntw]
            simp
        · have hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
            have hne : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val :=
              fun e => hui (UScalar.eq_of_val_eq e)
            (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
          rw [TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync
            (deviceMtu := deviceMtu) (lwB := bufLaw laws) (lwE := runsLaw laws) (l := l) (nm := slotRecordId at_ row)
            C.hrm0.snd_sync C.hfour ntw hlt (by (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, syn_and_ne_iff, hui, or_false]
          constructor
          · rintro (w | s)
            · left
              have : row.send.window.val ≠ 0 := fun z => w (UScalar.eq_of_val_eq (by rw [z]; rfl))
              (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
            · exact Or.inr s
          · rintro (w | s)
            · left
              intro z
              rw [z] at w
              simp at w
            · exact Or.inr s
      have adjacent : inT = true →
          0 < row.send.window.val ∨ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8 ∨
            row.send.una = row.send.iss →
          s'.built.plan.seq.val < row.send.max.val → s'.built.plan.seq.val < endSeq.val →
          s'.built.plan.seq.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val := by
        intro on _ below _
        have t : row.incarnation.congestion.recovery = .Timeout := inTiff.mp on
        have hrr : TcpLayerTopRowReads.RowReads deviceMtu row inc := C.hRowsP.reads C.hslot (by rw [C.hcs_nm]; simp)
        obtain ⟨noRes, cur⟩ := hrr.timer_resend_cursor C.hfour t
        rcases C.ready.plan_start noRes occ' with ⟨atNext, -⟩ | retry
        · have nv : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [atNext]
          rw [nv] at below ⊢
          exact cur below
        · -- a path repair after a timeout ends at or below the timer's resent end
          have after := retry.afterTimeout t
          change s'.built.plan.seq.val ≤ max row.incarnation.send.una.val
            row.incarnation.send_cold.timer_resent_end.val
          omega
      have rng := TcpLayerTopTimersTickRtoOk.timer_resent_range_sent (row := row')
        (after := Inc.appendOwn inc [.entry (.sent tx more)])
        C.hrm0 C.hfour hiu (by (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega) span'
        (fun p s f => range0 p s f
          (TcpLayerTopTimersTickRtoOk.outstanding_pos_of_row C.hrm0 C.hfour hiu hspan s f))
        bound0 het0.1 het0.events_ok
        tx more s'.built.plan.seq endSeq (s'.built.plan.flags &&& arrive.SYN) inT hu hent hag
        emitted active
        (fun p s f => TcpLayerTopTimersTickRtoOk.retransmits_of_plan C.hrm0 C.hfour hiu hspan tx
          s'.built.plan.seq.val endSeq.val p stream (by rw [htxseg]; exact C.hseq)
          (by (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega) (by
            have : endSeq.val ≤ row'.incarnation.send.max.val := by rw [hm]; (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
            (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega) seqGe hseq_le s f)
        permitted adjacent
      have r := rng pos start finish
      rw [hag, hent] at r
      exact r
  · -- nothing sent: the end is zero
    intro maxIss
    have mv : row'.incarnation.send.max.val = row'.incarnation.send.iss.val := by rw [maxIss]
    rw [hm, hiss'] at mv
    have oldMax : row.send.max = row.send.iss := UScalar.eq_of_val_eq (by
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega)
    have zero := unsent0 oldMax
    rw [emitted]
    unfold TcpLayerTopTimersEmitSent.timerResentEndAfter
    split
    · rename_i hc
      exfalso
      obtain ⟨_, below, used, _, _⟩ := hc
      rcases C.ready.plan_facts.seq_ge_una_or_ka with ge | ⟨_, t0, f0, _, _⟩
      · change s'.built.plan.seq.val < row.incarnation.send.max.val at below
        (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
      · have hz : endSeq.val = s'.built.plan.seq.val := by
          rw [C.hcur.end_val, t0, f0]
          simp
        (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega
    · exact zero
  · -- the timeout bit
    rw [hag, hent, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
    dsimp only
    change _ ↔ row'.incarnation.congestion.recovery = _
    rw [hrec']
    exact bit0
  · -- timeout recovery keeps data outstanding
    intro t
    change row'.incarnation.congestion.recovery = _ at t
    rw [hrec'] at t
    have f0 := flight0 t
    change row'.incarnation.send.una.val < row'.incarnation.send.max.val
    rw [hu, hm]
    change row.incarnation.send.una.val < row.incarnation.send.max.val at f0
    (try dsimp only [conn.Conn.send, conn.Conn.send_cold] at *); omega

#print axioms emit_resent_sync

end Emit

#print axioms sent_since_cases
#print axioms emit_una_since_far
#print axioms emit_syn_resent_timeout

end TcpLayerTopRowEmitRecords

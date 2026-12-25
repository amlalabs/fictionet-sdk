import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Trace
import TcpLayer.Lemmas.Handshake.Cookie.Probe.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Clauses
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Timers
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Cold
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.RowClauses
import TcpLayer.Lemmas.Handshake.Cookie.Final.AcceptR1
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.Arrive.RfcCore.RowMatch
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Groups

/-!
# The final row of a seated window probe meets `ProcRowOk`

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: after the probe the seated row `c'`
is the seated row owing the <ACK> (`ProbeAck.rowEq`), still SYN-RECEIVED,
and the record's log is the seated log with the probe (`probeOf`).
`probe_procRowOk`: the final row meets the row clauses at its slot against
that log (`ProcRowOk`):

* `RowMatchesInc`: the seated row's match (`seat_rowMatchesInc`) lifted over
  the non-processing probe arrival (`rowMatchesInc_snoc_nonProcess_open`);
* `RowClauses`: framed from `seated_rowClauses` with `ColdMaskSound` from
  `NonProcRow.cold`;
* `RowSlotWfWith`: framed from `seated_slotWfWith`;
* timer and due clauses: carried unchanged from `seated_timers` and
  `SeatedFacts.rto_armed`, with the owed <ACK> from `ProbeAck.ackOwed` and
  `ProbeAck.owes`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralProcRow (ProcRowOk)

set_option warningAsError false -- WIP
set_option autoImplicit false

namespace TcpLayerCookieProbe

variable {M Bf Rn Rw Ow : Type}

/-- **The final row of a seated window probe meets `ProcRowOk`.** -/
theorem probe_procRowOk {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {deviceMtu : Aeneas.Std.U32} {s0 s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32}
    {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow : conn.Conn Bf Rn} {sent : U64} {nm : Nat}
    {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {c' : conn.Conn Bf Rn}
    (ctx : ProbeCtx mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      free seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce c')
    (hclk : eff.val ≤ s'.clock.val) :
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ openEvs nm p r rm s sm y ym) at_ c'
      (probeOf inc p a r rm s sm y ym) := by
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hcdef
  set incB := seatInc inc p a r rm s sm with hincB
  set inc' := probeOf inc p a r rm s sm y ym with hinc'
  have hrowEq : c' = { c with
      owes := true,
      incarnation.ack_owed := true,
      incarnation.recv_cold.invalid_ack_at :=
        if y.seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } := ctx.ack.rowEq
  obtain ⟨start, hstart, hsent, hc⟩ := ctx.run.closed
  have f := ctx.run.seatedFacts
  have timers := seated_timers ctx.run
  have hclauses0 : RowClauses laws config key c := seated_rowClauses ctx.run
  obtain ⟨wf0, hgen0⟩ : RowSlotWfWith laws config (c.generation.val > 0) c ∧ c.generation.val > 0 := seated_slotWfWith ctx.run (matched := c.generation.val > 0) id
  obtain ⟨-, -, -, gen0, -, now0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hirs0, hrnxt0, hedge0,
      -, stamps0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) ctx.run.listening ctx.run.accept
      ctx.run.seatIss ctx.run.synAckEnd
  have hst : c.state = .SynReceived := f.state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hst' : c'.state = .SynReceived := by rw [hrowEq]; exact hst
  have hgen : c'.generation = c.generation := by rw [hrowEq]
  have hgen' : c'.generation.val > 0 := by rw [hgen]; exact hgen0
  have hid0 : slotRecordId at_ c = nm := by
    rw [← ctx.named]; unfold slotRecordId; rw [gen0]
  have hid' : slotRecordId at_ c' = nm := by
    rw [← hid0]; unfold slotRecordId; rw [hgen]
  -- RowMatchesInc on the seated row `c`, then lifted over the non-processing probe `y`.
  have hm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm c incB := by
    rw [hcdef, hc]
    exact seat_rowMatchesInc (ctx.run.seat ctx.op.toSeating hstart hsent ctx.localPort)
      (TcpLayerCookieFinal.accept_syn_with_mtu_r1_advised ctx.run.accept)
  have hprotoB : incB.proto = [.received r, .sent s] := ctx.op.proto
  have hy_syn : y.seg.header.flags.syn = false := by
    rw [ctx.op.ackSeg.flags]; exact (TcpLayerCookieTag.ack_only_flags sg.flags ctx.ack.bits).2.1
  have hy_rst : y.seg.header.flags.rst = false := by
    rw [ctx.op.ackSeg.flags]; exact (TcpLayerCookieTag.ack_only_flags sg.flags ctx.ack.bits).2.2
  have hy_act : y.d.action = .replyAck := ctx.op.answered
  have hact_np : TcpLayerTopDataArriveRfcCore.IsNonProcessReply y.d.action := by
    rw [hy_act]; exact Or.inl rfl
  have hnc : crossingSynAck incB.proto y = false := by
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    rw [hprotoB]
    simp [txs, Event.tx?, Segment.isInitialSyn, ctx.op.shape.s_flags, Cookie.synAckOnly]
  have hrs_eq := TcpLayerCookieSeatedPremises.receiveState_rs incB.agreed ctx.op.shape
    ctx.op.synAccepted ctx.op.synQueued
  have hq : ∀ rs, receiveState incB.agreed incB.proto = some rs → y.d.queued = rs.queued := by
    intro rs hrs
    rw [hprotoB, hrs_eq] at hrs
    cases hrs
    exact ctx.ack.queued
  have hrn : ∀ rs, receiveState incB.agreed incB.proto = some rs → y.d.rcvNxt = rs.next := by
    intro rs hrs
    rw [hprotoB, hrs_eq] at hrs
    cases hrs
    rw [ctx.ack.rcvNxt]
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hrsq : r.seg.header.seq = UInt32.ofBitVec peerIsn.bv := by rw [ctx.op.synSeg]; rfl
    rw [hrsq]
    unfold TcpLayerTopDataGeneralRx.rxRcvNxt
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', UInt32.toNat_add, UInt32.toNat_ofBitVec, UInt32.toNat_one,
      hrnxt0, hirs0, hcyc]
    have hlt : peerIsn.val < 4294967296 := by have := peerIsn.hBounds; simpa using this
    rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
    change (4294967296 + peerIsn.val + 1) % 4294967296 = (peerIsn.val + 1) % 4294967296
    omega
  have hflt : (sndState incB.agreed incB.proto).iss.isSome = true →
      ((sndState incB.agreed incB.proto).nxt - (sndState incB.agreed incB.proto).una).toNat ≤ 2147483648 := by
    intro _
    rw [hprotoB]
    obtain ⟨-, huna, hnxt, -⟩ := TcpLayerCookieTrace.sndState_rs incB.agreed ctx.op.shape
    rw [huna, hnxt]
    have h1 : (s.seg.header.seq + 1 - s.seg.header.seq).toNat = 1 := by
      rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one]
      have hlt : s.seg.header.seq.toNat < 4294967296 := s.seg.header.seq.toNat_lt
      rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
      omega
    omega
  have hflt_row : TcpLayerTopFrame.RowBounds c :=
    ⟨by rw [f.una], by rw [f.una, f.max]; omega, by rw [f.una, f.max]; omega⟩
  have hedgeC : c.recv.edge = c.recv.next := hedge0
  have hrwin : c.recv.edge.val - c.recv.next.val ≤ 1073741824 := by
    rw [hedgeC]; simp
  have hnotPassive : passiveSynRetry incB.agreed incB.proto y = false := by
    unfold passiveSynRetry
    simp [hy_syn]
  have hrow_parts : ∀ pt, pt ∉ TcpLayerTopDataArriveRfcCore.quietRxParts → pt.Same c c' := by
    intro pt hpt
    cases pt <;> first | exact absurd hpt (by decide) | simp [Part.Same, hrowEq, TcpLayerUser.connSynTimestampOffer]
  have hecn_kept : c'.ecn.cwr_owed = c.ecn.cwr_owed ∧
      c'.ecn.reduced_until = c.ecn.reduced_until ∧ c'.ecn.timer_hold = c.ecn.timer_hold ∧
      c'.ecn.hold_end = c.ecn.hold_end := by
    rw [hrowEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hts_sync' : c'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState incB.agreed (incB.proto ++ [.received y]) = some tc →
        tc.st.tsRecent = UInt32.ofNat c'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat c'.last_ack_sent.val ∧
        tc.lastRecordMs = c'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < c'.now.val - c'.recv_cold.ts_recent_at.val) ∧
        c'.last_ack_sent.val ≤ c'.recv.next.val ∧
        c'.recv.edge.val - c'.last_ack_sent.val ≤ 1073741824 := by
    intro hstOn
    have hstOff : c'.agreed.stamps = .Off := by rw [hrowEq]; exact stamps0
    rw [hstOff] at hstOn; cases hstOn
  have hece_sync' : c'.agreed.ecn = .On ∨ c'.state = .SynSent →
      (eceOn (incB.proto ++ [.received y]) = true ↔ c'.ecn.ece_owed = true) := by
    intro _
    have hece0 : c'.ecn.ece_owed = false := by rw [hrowEq]; exact f.eceOwed
    have hs_ce : eceOn (incB.proto ++ [.received y]) = false := by
      rw [hprotoB]
      change eceOn [.received r, .sent s, .received y] = false
      unfold eceOn
      simp only [rxs, Event.rx?, List.filterMap_cons, List.filterMap_nil, List.foldl_cons,
        List.foldl_nil, ctx.op.synCe, ctx.ack.ceHonored, hy_act, Bool.false_eq_true, ↓reduceIte]
      split <;> simp
    rw [hece0, hs_ce]
  have hinv_sync' : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) incB.agreed (incB.proto ++ [.received y]) with
      | none => c'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => c'.incarnation.recv_cold.invalid_ack_at.val = t := by
    have hnowLt : c.now.val < seq.FAR.val := by rw [now0]; exact ctx.clock
    have hyt : y.t = c.now.val := by rw [ctx.op.ackAt, now0]
    have hnotPaced : TcpEffect.invalidAckWithinPace c = false := by
      unfold TcpEffect.invalidAckWithinPace
      rw [ctx.run.seatedNever, now0]
      exact decide_eq_false (fun hp => absurd hp.1 (Nat.not_le.mpr ctx.clock))
    have hnxtY : y.d.rcvNxt = y.seg.header.seq + 1 := by
      rw [hrn _ (by rw [hprotoB]; exact hrs_eq)]
      have hrsq : r.seg.header.seq = UInt32.ofBitVec peerIsn.bv := by rw [ctx.op.synSeg]; rfl
      have hysq : y.seg.header.seq = UInt32.ofBitVec peerIsn.bv :=
        probe_seq y.seg ctx.op.probe ctx.op.ackSeg.seq
      rw [hrsq, hysq]
    have hinWinF : y.d.inWindow = false := by
      have hnxtC : TcpLayerTopDataGeneralRx.rxRcvNxt c = y.seg.header.seq + 1 := by
        rw [← ctx.ack.rcvNxt]; exact hnxtY
      have hwndC : TcpLayerTopDataGeneralRx.rxRcvWnd c = 0 := by
        unfold TcpLayerTopDataGeneralRx.rxRcvWnd; rw [hedgeC]; simp
      rw [ctx.ack.inWindow]
      unfold TcpLayerTopDataGeneralRx.rxInWin acceptableWith
      rw [hwndC, hnxtC]
      simp
    have hzwF : zeroWindowAllowed y = false := by
      unfold zeroWindowAllowed
      rw [hnxtY]
      simp [u32_ne_add_two]
    have hverdNe : (y.d.verdict == .dropMissingTs) = false :=
      beq_false_of_ne (by rw [ctx.ack.verdict]; exact TcpLayerTopDataGeneralRx.rxVerd_ne_dropMissingTs c y.seg)
    have helig : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
        TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) incB.agreed incB.proto y =
          decide (y.seg.segLen = 0) := by
      intro rb k
      unfold TcpProtoSpec.invalidAckPaceEligible
      dsimp only
      have hph : phase incB.agreed incB.proto = .synReceived := by
        rw [hprotoB]; exact TcpLayerCookieTrace.phase_rs incB.agreed ctx.op.shape
      have htwF : timeWait incB.agreed incB.proto = false := by
        unfold timeWait
        rw [hprotoB]
        have hfin : ourFinAcked incB.agreed [.received r, .sent s] = false := by
          unfold ourFinAcked
          rw [TcpLayerCookieTrace.ourFinSeq_rs ctx.op.shape]
        rw [hfin]; simp
      rw [hph, hy_act, hy_rst, hverdNe, hnotPassive, htwF, hinWinF, hzwF, hy_syn]
      simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true, Bool.or_true]
      unfold Segment.segLen
      rw [hy_syn]
      cases hd : y.seg.data with
      | nil =>
        cases hf : y.seg.header.flags.fin <;> simp
      | cons _ _ =>
        cases hf : y.seg.header.flags.fin <;> simp
    refine invalidAckSync_snoc_received_proto (deviceMtu := deviceMtu) hm0.invalid_ack_sync hft hnowLt hyt
      (fun rb k => ?_)
    rw [hrowEq, helig rb k, hnotPaced, Bool.not_false, Bool.and_true]
    simp
  have hrm_snoc := TcpLayerTopDataArriveRfcCore.rowMatchesInc_snoc_nonProcess_open
    (deviceMtu := deviceMtu) (m := ym) (bufLaw laws) (runsLaw laws) hft hm0 hact_np hnc hq hflt hflt_row hrwin hrn
    (fun _ => ctx.ack.ackOwed)
    (Or.inl ⟨by rw [hrowEq], fun _ => ⟨hnotPassive, ctx.ack.ackOwed, by rw [hst]; nofun⟩⟩)
    hrow_parts hecn_kept hts_sync' hece_sync' hinv_sync'
  have hlogEq : seatCalls l nm p r rm s sm ++
      [.host (.conn nm ⟨some incB.pair, none, .entry (.received y ym)⟩)] =
      l ++ openEvs nm p r rm s sm y ym := by
    simp [seatCalls, incB, seatInc, openEvs, rebuiltRxEv, rebuiltTxEv,
      TcpLayerTopDataGeneralProcEvs.procEv, List.append_assoc]
  have hincEq : ({ incB with own := incB.own ++ [.entry (.received y ym)] } : Inc Msg) = inc' := by
    simp [inc', probeOf, openInc, incB, seatInc, List.append_assoc]
  have hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ openEvs nm p r rm s sm y ym)
      (slotRecordId at_ c') c' inc' := by
    rw [hid', ← hlogEq, ← hincEq]
    exact hrm_snoc
  -- RowClauses on c' framed from seated_rowClauses.
  have hclauses' : RowClauses laws config key c' :=
    hclauses0.frame [.coldRx]
      (by
        intro pt hpt
        cases pt <;> first | exact absurd hpt (by decide) | simp [RowPart.Same, hrowEq, coldTx])
      (by
        row_rest
        case coldMaskSound => exact ctx.ack.nonProc.cold)
  -- RowSlotWfWith on c' from wf0.
  have hwf' : RowSlotWfWith laws config
      (RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ openEvs nm p r rm s sm y ym)
        (slotRecordId at_ c') c' inc' ∧ c'.generation.val > 0) c' := by
    have hrm_w : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ openEvs nm p r rm s sm y ym)
        (slotRecordId at_ { c with
          owes := true,
          incarnation.ack_owed := true,
          incarnation.recv_cold.invalid_ack_at :=
            if y.seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at })
        { c with
          owes := true,
          incarnation.ack_owed := true,
          incarnation.recv_cold.invalid_ack_at :=
            if y.seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } inc' := by
      rwa [← hrowEq]
    have hgen_w : ({ c with
        owes := true,
        incarnation.ack_owed := true,
        incarnation.recv_cold.invalid_ack_at :=
          if y.seg.segLen = 0 then c.now else c.incarnation.recv_cold.invalid_ack_at } : conn.Conn Bf Rn).generation.val > 0 := by
      rwa [← hrowEq]
    rw [hrowEq]
    exact { wf0 with
      closed := fun h => by change c.state = .Closed at h; rw [hst] at h; cases h
      listener := fun h => by change c.state = .Listen at h; rw [hst] at h; cases h
      connected := fun h => { wf0.connected h with matched := ⟨hrm_w, hgen_w⟩ } }
  -- Helper for RTO armed on c'
  have hrtoArmed : c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    have hretrans : c'.timers.retransmit = c.timers.retransmit := by rw [hrowEq]
    have hrto : c'.rtt.rto = c.rtt.rto := by rw [hrowEq]
    rw [hretrans]
    by_cases hfar : c.timers.retransmit = seq.FAR
    · right
      unfold RtoProgressClock
      have hsat := congrArg UScalar.val (hfar.symm.trans f.timerRetransmit)
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val, f.rto, seq.FAR_val, now0] at hsat
      rw [hrto, f.rto, seq.FAR_val]
      simp only [Nat.max_self] at hsat ⊢
      omega
    · exact Or.inl hfar
  -- Assemble ProcRowOk
  refine
    { toRowClauses := hclauses'
      slot_wf := hwf'
      rto_floor := fun _ => by
        refine ⟨eff.val, by rw [hrowEq, now0], ?_⟩
        have hre : c'.timers.retransmit = c.timers.retransmit := by rw [hrowEq]
        have hrto : c'.rtt.rto = c.rtt.rto := by rw [hrowEq]
        have floor : rtoFloorOf c' ≤ 1000 :=
          (rtoFloorOf_le c').trans (by rw [hrto, f.rto, Nat.max_self])
        refine (min_le_min_right _ (Nat.add_le_add_left floor _)).trans ?_
        rw [hre, f.timerRetransmit, core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val,
          f.rto, seq.FAR_val, now0]
        have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax64, Nat.min_comm (18446744073709551615),
          show min 1000 18446744073709551615 = 1000 from rfl]
      persist_floor := fun h => by rw [hrowEq] at h ⊢; exact timers.old_persist_floor h
      persist_at_una := by rw [hrowEq]; exact timers.old_persist_wake s'.clock
      time_wait_exact := fun h => by rw [hst'] at h; cases h
      time_wait_only := fun _ => by rw [hrowEq]; exact timers.old_tw_only
      user_timeout_valid := fun h => by
        rw [hrowEq] at h
        exact absurd (by rw [hcdef, hc]; exact ctx.run.acceptedFacts.facts.timers.2.2.2.2.2.2.1) h
      idle_positive_and_eligible := fun h => by
        rw [hrowEq] at h
        exact absurd (by rw [hcdef, hc]; exact ctx.run.acceptedFacts.facts.timers.2.2.2.2.1) h
      idle_deadlines_exact := by
        have hka_far : c'.keep_alive_at = seq.FAR := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.facts.timers.2.2.2.2.2.1
        have hut_far : c'.user_timeout_at = seq.FAR := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.facts.timers.2.2.2.2.2.2.1
        have hno : c'.keep_alive_owed = .No := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.facts.timers.2.2.2.2.2.2.2.1
        have hopen : c'.opened = .Passive := by
          have hp := (hm0.syn_recv_passive hst).1
          have hpo : passiveOpen incB.proto = true := by
            rw [hprotoB]
            unfold passiveOpen
            rw [TcpLayerCookieTrace.peerSyn_rs ctx.op.shape]
            simp [ctx.op.synPassive]
          rw [hrowEq]; exact hp hpo
        have hret0 : c'.incarnation.retrans.retransmissions = 0#u8 := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.retransmissions
        refine ⟨by rw [hrowEq]; exact timers.old_idle.1,
          by rw [hrowEq]; exact timers.old_idle.2.1,
          by rw [hrowEq]; exact timers.old_idle.2.2, ?_, ?_⟩
        · intro _
          refine ⟨?_, ?_⟩
          · unfold keepAliveDeadline
            rw [hka_far, hst']
            simp
          · unfold userTimeoutDeadline
            rw [hut_far]
            have hltC : c'.send.una.val < c'.send.max.val := by rw [hrowEq, f.una, f.max]; omega
            have hfin : c'.send.fin = .None := by rw [hrowEq]; exact f.sendFin
            have hhalf : TcpEffect.halfOpenPassive c' = true := by
              simp [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived,
                TcpLayerReturnsToListen.returnsToListen, TcpLayerReturnsToListen.openedPassive,
                TcpLayerReturnsToListen.noFin, hst', hopen, hfin]
            rw [hst', hhalf, hret0]
            simp [hltC]
        · unfold KaOwedDue
          intro hka
          rw [hno] at hka; cases hka
      rtt_min_floor := by rw [hrowEq]; exact timers.old_cfg
      timers_wake_eq := by rw [hrowEq]; exact timers.old_wake
      owed_conn_replies := fun _ => Or.inl (Or.inl ctx.ack.owes)
      active_open_syn_due := fun h => by rw [hst'] at h; cases h
      ack_deadline_armed := fun _ _ _ _ _ =>
        ⟨by rw [hst']; nofun, by rw [hst']; nofun, by rw [hst']; nofun,
          Or.inl ⟨ctx.ack.ackOwed, ctx.ack.owes⟩⟩
      unacked_rto_armed := fun _ _ =>
        ⟨by rw [hrowEq, f.una, f.max]; omega,
          hrtoArmed.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))⟩
      unacked_retransmit_armed := fun _ =>
        hrtoArmed.elim Or.inl (fun h => Or.inr (Or.inl h))
      zwp_armed := fun _ _ hbuf => by
        have h0 : c'.send_buffer.len = 0#usize := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.sendLen
        rw [h0] at hbuf
        simp at hbuf
      window_waits := .of_opening hrm' (.inr (.inr hst'))
      fin_queued_progress := fun hfin => by
        have h0 : c'.send.fin = .None := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.fin
        rw [h0] at hfin; cases hfin
      fin_queued_ready := fun hfin => by
        have h0 : c'.send.fin = .None := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.fin
        rw [h0] at hfin; cases hfin
      text_kept := .of_ready (Or.inl ctx.ack.owes)
      resend_kept := .of_ready (Or.inl ctx.ack.owes)
      unsent_progress := fun _ _ hbuf => by
        have h0 : c'.send_buffer.len = 0#usize := by
          rw [hrowEq, hcdef, hc]; exact ctx.run.acceptedFacts.sendLen
        rw [h0] at hbuf
        simp at hbuf
      pending_reset_tracked := fun _ => ctx.ack.owes
      pending_report_pullable := fun h => absurd hrm'.no_pending_obl h
      from_tw_clear := by rw [hrowEq]; exact f.fromTw
      ecn_hold_clock := fun _ _ hold => by
        rw [hrowEq, f.timerHold] at hold; cases hold
      fresh_isn := fun _ _ hpend => by
        have hmax : c.send.max ≠ c.send.iss := by
          intro heq
          have hv := congrArg UScalar.val heq
          have hm : c.send.max.val = c.send.iss.val + 1 := f.max
          omega
        unfold FirstSynPending at hpend
        have hmax' : c'.send.max = c.send.max := by rw [hrowEq]
        have hiss' : c'.send.iss = c.send.iss := by rw [hrowEq]
        exact absurd (hmax'.symm.trans (hpend.2.trans hiss')) hmax }

end TcpLayerCookieProbe

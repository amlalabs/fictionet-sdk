import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopHandshakeConnOps (fromU64U16_val fromU64U32_val)
open TcpLayerTopHandshakeSynSentCrossingRow (CrossingEcnSetup)
open TcpLayerTopHandshakeSynSentEstFacts (agreeWs)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingProcRow

section
variable {B E : Type}

/-! # SYN-SENT crossing `<SYN>`: the per-slot clauses of the SYN-RECEIVED row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without ACK on a
SYN-SENT connection sets RCV.NXT = SEG.SEQ + 1 and IRS = SEG.SEQ, enters
SYN-RECEIVED, and answers `<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`
(simultaneous open, section 3.5 figure 7). The native row moves SND.NXT back
to ISS and owes the ACK, so the next pull sends the SYN,ACK.

`crossing_procRowOk`: `ProcRowOk` of the row `after` that branch leaves, for
the record after it (`crossingInc inc a' x m`) and the call log with the
arrival, given that row's `RowMatchesInc`. The row owes its SYN,ACK (`owes`,
`ack_owed`), which discharges the `DueInv` clauses; the send side keeps
SND.UNA = ISS with our SYN outstanding; the receive window is RCV.NXT =
RCV.NXT + 0 until the SYN,ACK's ACK; the keep-alive clocks restart
(`heard`, RFC 9293 section 3.8.4) and the user timeout counts from the
outstanding SYN (RFC 9293 section 3.8.3 R2).

* `crossingRow`, `crossing_spec_sound`: the row the native branch returns, as
  an update of the row `agree` returns, and the soundness of its cold mask;
* `crossing_native`: that row against the SYN-SENT row it comes from (the
  parts the clauses read and the idle timers);
* `utd_congr`, `utd_far_of_utm`, `utd_outstanding`, `kad_far`, `kav_far`:
  the user-timeout and keep-alive deadlines of SYN-SENT and SYN-RECEIVED rows.
-/

/-! ## Deadlines of SYN-SENT and SYN-RECEIVED rows -/

/-- RFC 9293 section 3.8.3 (R2) on a row whose SYN is SND.UNA: the user
timeout reads the same parts in SYN-SENT and SYN-RECEIVED. -/
theorem utd_congr (c d : conn.Conn B E)
    (hc : c.state = .SynSent) (hd : d.state = .SynReceived)
    (hcu : c.send.una = c.send.iss) (hdu : d.send.una = d.send.iss)
    (h1 : d.user_timeout_ms = c.user_timeout_ms) (h2 : d.send.iss = c.send.iss)
    (h3 : d.send.max = c.send.max) (h4 : d.retrans = c.retrans)
    (h5 : d.keep_alive_ms = c.keep_alive_ms) (h6 : d.probes_unanswered = c.probes_unanswered)
    (h7 : d.incarnation.idle_timeout_from = c.incarnation.idle_timeout_from)
    (h8 : d.keep_alive_from = c.keep_alive_from)
    (h9 : d.rtt = c.rtt) (hnp : TcpEffect.halfOpenPassive d = false) :
    userTimeoutDeadline c = userTimeoutDeadline d := by
  have hnc : TcpEffect.halfOpenPassive c = false := by
    simp [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived, show c.incarnation.state = .SynSent from hc]
  unfold userTimeoutDeadline
  simp [TcpEffect.undelivered, TcpEffect.undeliveredSince_of_syn hcu, TcpEffect.undeliveredSince_of_syn hdu, hc, hd, hnc, hnp, hcu, hdu, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem utd_far_of_utm (d : conn.Conn B E) (h : d.user_timeout_ms = seq.FAR) :
    userTimeoutDeadline d = seq.FAR.val := by
  unfold userTimeoutDeadline
  simp [h]

/-- A SYN-RECEIVED row with our SYN outstanding: the user timeout runs from
the outstanding octet (RFC 9293 section 3.8.3, R2). -/
theorem utd_outstanding (d : conn.Conn B E) (hd : d.state = .SynReceived)
    (hdu : d.send.una = d.send.iss) (hlt : d.send.iss.val < d.send.max.val)
    (hutm : d.user_timeout_ms ≠ seq.FAR) (hnp : TcpEffect.halfOpenPassive d = false) :
    userTimeoutDeadline d = min (d.retrans.retry_since.val + d.user_timeout_ms.val) seq.FAR.val := by
  unfold userTimeoutDeadline
  have waiting : TcpEffect.undelivered d = true :=
    TcpEffect.undelivered_of_outstanding (by rw [show d.incarnation.send.una = _ from hdu]; exact hlt)
  simp [hd, hnp, hdu, hutm, waiting, TcpEffect.undeliveredSince_of_syn hdu]

/-- RFC 9293 section 3.8.4: no keep-alive before the connection is
established. -/
theorem kad_far (d : conn.Conn B E) (hd : d.state = .SynReceived) :
    keepAliveDeadline d = seq.FAR.val := by
  unfold keepAliveDeadline
  simp [hd]

theorem kav_far (c : conn.Conn B E) (h1 : c.keep_alive_owed = .No) (h2 : c.state = .SynSent) :
    TcpLayerTopCloseArriveSpec.keepAliveVal c = seq.FAR := by
  simp [TcpLayerTopCloseArriveSpec.keepAliveVal, TcpEffect.keepAliveAt, TcpEffect.keepAliveDue,
    TcpEffect.eligibleFlag, show c.incarnation.keep_alive_owed = .No from h1,
    show c.incarnation.state = .SynSent from h2]

end

/-! ## The native row -/

/-- The row the crossing branch of `arrive_syn_sent` returns, as an update of
the row `agree` returns. -/
def crossingRow {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    conn.Conn B E :=
  { c2 with
    incarnation :=
      { c2.incarnation with
        state := .SynReceived
        ack_owed := true
        cold_mask := mask
        congestion := { c2.incarnation.congestion with recovery :=
          if oldRecovery = .Timeout then .Timeout else c2.incarnation.congestion.recovery }
        agreed := if CrossingEcnSetup c2 flags then
            { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
        send := { c2.incarnation.send with
          window := wnd, wl1 := c2.incarnation.recv.irs, max_window := wnd,
          taken := wnd,
          edge := if c2.incarnation.send.iss < c2.incarnation.send.max then
            core.num.U64.saturating_add c2.incarnation.send.una wnd else c2.incarnation.send.edge,
          next := c2.incarnation.send.iss, wl2 := wl2 }
        send_cold := { c2.incarnation.send_cold with
          crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
            .Awaited else .Settled
          first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
            .Owed else c2.incarnation.send_cold.first_syn_ack } } }

theorem crossingRow_receive_shift {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    (crossingRow c2 oldRecovery mask flags wnd wl2).agreed.receive_shift = c2.agreed.receive_shift := by
  show (if CrossingEcnSetup c2 flags then
    ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).receive_shift = _
  split <;> rfl

theorem crossingRow_scaling {B E : Type} (c2 : conn.Conn B E) (oldRecovery : congestion.Recovery)
    (mask flags : U8) (wnd wl2 : U64) :
    (crossingRow c2 oldRecovery mask flags wnd wl2).agreed.scaling = c2.agreed.scaling := by
  show (if CrossingEcnSetup c2 flags then
    ({ c2.incarnation.agreed with ecn := .On } : conn.Agreed) else c2.incarnation.agreed).scaling = _
  split <;> rfl

/-- `arrive_syn_sent_crossing_spec` with the cold mask the branch refreshes:
the row it returns has a sound cold mask. -/
theorem crossing_spec_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) :
    ∃ (c1 c2 : conn.Conn B E) (irs nxt wnd wl2 : U64) (mask : U8),
      alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok c1 ∧
      arrive.Conn.agree bR bM eR eM
        { c1 with
          incarnation :=
            { c1.incarnation with
              last_ack_sent := nxt
              recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
              recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok c2 ∧
      arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
        ok (.None, crossingRow c2 c1.incarnation.congestion.recovery mask seg.flags wnd wl2) ∧
      ColdMaskSound (crossingRow c2 c1.incarnation.congestion.recovery mask seg.flags wnd wl2) := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨c1, hheard, -⟩ := TcpLayerTopHandshakeConnSpecs.heard_spec bR bM eR eM
    { c with owes := true } c.now
  have hsq := fromU64U32_val seg.seq
  obtain ⟨irs, hirs, hirsv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  obtain ⟨nxt, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irs) (y := 1#u64) (by scalar_tac))
  let c1' : conn.Conn B E :=
    { c1 with
      incarnation :=
        { c1.incarnation with
          last_ack_sent := nxt
          recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
          recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
  obtain ⟨c2, hagree, -⟩ := TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM c1' mss ws seg.stamps
    sack_perm shift hshift
  have hwin := fromU64U16_val seg.window
  have hak := fromU64U32_val seg.ack
  obtain ⟨wl2, hwl2, hwl2v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.ack) (by scalar_tac))
  have rcm := fun x : conn.Conn B E =>
    TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM x
  choose mk hmk hmkd using rcm
  let ag : conn.Agreed := if CrossingEcnSetup c2 seg.flags then
    { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed
  let cg := { c2.incarnation.congestion with recovery :=
    if c1.incarnation.congestion.recovery = congestion.Recovery.Timeout then congestion.Recovery.Timeout
    else c2.incarnation.congestion.recovery }
  let x3 : conn.Conn B E :=
    { c2 with incarnation := { c2.incarnation with agreed := ag, congestion := cg } }
  let wnd := core.convert.num.FromU64U16.from seg.window
  let x4 : conn.Conn B E :=
    { c2 with
      incarnation :=
        { c2.incarnation with
          state := .SynReceived
          cold_mask := mk x3
          agreed := ag
          congestion := cg
          send :=
            { c2.incarnation.send with
              window := wnd
              wl1 := c2.incarnation.recv.irs
              max_window := wnd
              taken := wnd
              edge := if c2.incarnation.send.iss < c2.incarnation.send.max then
                core.num.U64.saturating_add c2.incarnation.send.una wnd else c2.incarnation.send.edge }
          send_cold := { c2.incarnation.send_cold with
            crossing := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Awaited else .Settled
            first_syn_ack := if c2.incarnation.send.iss < c2.incarnation.send.max then
              .Owed else c2.incarnation.send_cold.first_syn_ack } } }
  have hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, crossingRow c2 c1.incarnation.congestion.recovery (mk x4) seg.flags wnd wl2) := by
    unfold crossingRow
    have hnoAck0 : (seg.flags &&& arrive.ACK) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noAck
    have hnoRst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using noRst
    have hsyn0 : (seg.flags &&& arrive.SYN) ≠ 0#u8 := bne_iff_ne.mp synSet
    have hroom' : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
        seg.stamps.isSome = ok v := by rwa [Library.option_is_some] at room
    have hrecEq : TcpEffect.synSentAfterAgree c1 c2 false =
        { c2 with incarnation := { c2.incarnation with congestion := cg } } := by
      unfold TcpEffect.synSentAfterAgree
      cases recovery : c1.incarnation.congestion.recovery <;> simp [cg, recovery]
    have hecnEq : TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree c1 c2 false) seg.flags false =
        x3 := by
      rw [hrecEq]
      unfold TcpEffect.synSentEcnInput
      obtain ⟨⟨en, eo, co, ru, th⟩, hE⟩ : ∃ e, c2.incarnation.ecn = e := ⟨_, rfl⟩
      obtain ⟨⟨sm, rm, ss, rs, st, sc, sk, ae⟩, hA⟩ : ∃ a, c2.incarnation.agreed = a := ⟨_, rfl⟩
      simp only [x3, ag, cg, CrossingEcnSetup, hE, hA]
      cases en <;>
        by_cases hece : ((seg.flags &&& arrive.ECE) != 0#u8) = true <;>
        by_cases hcwr : ((seg.flags &&& arrive.CWR) != 0#u8) = true <;>
        simp [hece, hcwr]
    have hrefresh1 : conn.Conn.refresh_cold_mask bR bM eR eM
        (TcpEffect.synSentEcnInput (TcpEffect.synSentAfterAgree c1 c2 false) seg.flags false) =
        ok { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } := by
      rw [hecnEq]; exact hmk x3
    have hsynRecvIn : TcpEffect.synSentSynReceivedInput
        { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } seg.window = x4 := by
      unfold TcpEffect.synSentSynReceivedInput
      by_cases hlt : c2.incarnation.send.iss < c2.incarnation.send.max <;>
        simp [x4, x3, ag, cg, wnd, hlt]
    have hrefresh2 : conn.Conn.refresh_cold_mask bR bM eR eM
        (TcpEffect.synSentSynReceivedInput
          { x3 with incarnation := { x3.incarnation with cold_mask := mk x3 } } seg.window) =
        ok { x4 with incarnation := { x4.incarnation with cold_mask := mk x4 } } := by
      rw [hsynRecvIn]; exact hmk x4
    exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
      (.syn_received (.no_ack hnoAck0) hnoRst0 hsyn0 hroom' positive
        (.intro hheard hirs hnxt hagree hrefresh1) hrefresh2 hwl2)
  refine ⟨c1, c2, irs, nxt, wnd, wl2, mk x4, hheard, hagree, hrun, ?_⟩
  have h := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM x4 (mk x4) (hmk x4)
  unfold ColdMaskSound coldTx coldRx at h ⊢
  exact h

#print axioms crossing_spec_sound

/-- The SYN-RECEIVED row a crossing `<SYN>` leaves against the SYN-SENT row
it comes from: the parts `ProcRowOk` reads beyond `arrive_syn_sent_crossing_facts`.
`heard` restarts the keep-alive clocks when the idle timers are on (RFC 9293
section 3.8.4); `agree` sets the window shifts from the SYN's Window Scale
option (RFC 7323 section 2.2) and opens the congestion state at ISS (RFC 5681
section 3.1). -/
theorem crossing_native {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent)
    (huna : row.incarnation.send.una = row.incarnation.send.iss) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    ColdMaskSound after ∧
    after.sacked = row.sacked ∧ after.send_buffer = row.send_buffer ∧
    after.settings = row.settings ∧ after.challenge = row.challenge ∧
    after.rtt = row.rtt ∧ (after.rtt_config = row.rtt_config ∧ after.next_rtt_config = row.next_rtt_config) ∧
    after.retrans = row.retrans ∧ after.retrans.retry_since = row.retrans.retry_since ∧
    after.send_cold.ts_offset = row.send_cold.ts_offset ∧
    after.tx_base_sum = row.tx_base_sum ∧ after.tx_max_len = row.tx_max_len ∧
    after.reopen = row.reopen ∧ after.tw_at_far = row.tw_at_far ∧
    after.idle = row.idle ∧ after.incarnation.isn = row.incarnation.isn ∧
    after.agreed.receive_shift = (agreeWs ws shift).2.1 ∧
    after.agreed.scaling = (agreeWs ws shift).2.2 ∧
    after.congestion.mss.val ≤ 65535 ∧ after.congestion.recover = row.send.iss ∧
    (row.idle = .Off →
      after.keep_alive_at = row.keep_alive_at ∧ after.user_timeout_at = row.user_timeout_at ∧
      after.timers.idle = row.timers.idle ∧ after.timers.wake = row.timers.wake ∧
      after.keep_alive_owed = row.keep_alive_owed ∧
      after.keep_alive_from = row.keep_alive_from ∧ after.last_heard = row.last_heard) ∧
    (row.idle = .On → row.incarnation.opened = .Active →
      after.keep_alive_at = seq.FAR ∧
      after.user_timeout_at.val = userTimeoutDeadline after ∧
      after.timers.idle.val = after.user_timeout_at.val ∧
      after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) ∧
      after.keep_alive_owed = .No ∧ after.keep_alive_from = clock ∧ after.last_heard = clock) ∧
    after.send_cold.rxt = row.send_cold.rxt ∧ after.incarnation.resend = row.incarnation.resend := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, hheard, hagree, hrun, hsound⟩ :=
    crossing_spec_sound bR bM eR eM { row with now := clock } mss ws sack_perm seg bytes shift v
      noAck noRst synSet room positive hshift
  rw [harr] at hrun
  have hafter := (Prod.mk.inj (TcpLayerArrive.ok_inj hrun)).2
  -- `agree`: the congestion state it opens.
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsm, -, -, -, hcm, hcr,
      -, -, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  have hc2' := TcpLayerArrive.ok_inj ha
  subst c2'
  -- `heard` keeps the state and the send variables.
  have hframe := TcpLayerArrive.heard_frame bR bM eR eM _ _ _ hheard
  have hc1st : c1.incarnation.state = .SynSent := hframe.2.1.trans hst
  have n_mss : after.congestion.mss.val ≤ 65535 := by
    subst hafter
    show c2.congestion.mss.val ≤ 65535
    rw [hcm]
    exact hsm
  have n_rec : after.congestion.recover = row.send.iss := by
    subst hafter
    exact hcr.trans (congrArg conn.Sending.iss hframe.2.2.1)
  have n_rsh : after.agreed.receive_shift = c2.agreed.receive_shift := by
    subst hafter; exact crossingRow_receive_shift _ _ _ _ _ _
  have n_scal : after.agreed.scaling = c2.agreed.scaling := by
    subst hafter; exact crossingRow_scaling _ _ _ _ _ _
  have n_sound : ColdMaskSound after := by subst hafter; exact hsound
  -- `agree` as one record update.
  obtain ⟨_ours, _smss, _cg, _mask2, -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps
      sack_perm shift c2 _ (by exact hc1st) rfl hagree
  subst hc2
  -- `heard`.
  obtain ⟨d, hd, hoffH, honH⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  have hcd := TcpLayerArrive.ok_inj hd
  subst d
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoffH hid
    subst e
    refine ⟨n_sound, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, ⟨by subst hafter; rfl, by subst hafter; rfl⟩, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, n_rsh, n_scal, n_mss, n_rec,
      fun _ => ⟨by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
        by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl⟩, fun h => ?_,
      by subst hafter; rfl, by subst hafter; rfl⟩
    have h' : row.incarnation.idle = .On := h
    rw [hid] at h'
    cases h'
  | On =>
    obtain ⟨tm, e, htr, hta, httw, htp, hidv, hwv⟩ := honH hid
    subst e
    let C1 : conn.Conn B E :=
      { ({ ({ row with now := clock } : conn.Conn B E) with owes := true } : conn.Conn B E) with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.probes_unanswered := 0#u8,
        incarnation.last_heard := clock,
        incarnation.idle_timeout_from := clock,
        incarnation.keep_alive_from := clock, incarnation.last_keep_alive := seq.FAR }
    have hka : TcpLayerTopCloseArriveSpec.keepAliveVal C1 = seq.FAR := kav_far C1 rfl hst
    have hidv' : tm.idle.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal C1).val
        (TcpLayerTopCloseArriveSpec.userTimeoutVal C1).val := hidv
    have hut : after.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal C1 := by
      subst hafter; rfl
    have hutD : row.incarnation.opened = .Active → after.user_timeout_at.val = userTimeoutDeadline after := by
      intro hact
      have hnp : TcpEffect.halfOpenPassive after = false := by
        have hopen_a : after.incarnation.opened = .Active := by
          subst hafter; exact hact
        simp [TcpEffect.halfOpenPassive, TcpLayerReturnsToListen.returnsToListen,
          TcpLayerReturnsToListen.openedPassive, hopen_a]
      rw [hut, TcpLayerTopCloseArriveSpec.userTimeoutVal_val_eq_userTimeoutDeadline C1
        (Nat.le_of_eq (congrArg UScalar.val huna).symm)]
      exact utd_congr C1 after hst (by subst hafter; rfl) huna (by subst hafter; exact huna)
        (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl)
        (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl) (by subst hafter; rfl)
        (by subst hafter; rfl) hnp
    have hidle : after.timers.idle.val = after.user_timeout_at.val := by
      rw [hut]
      subst hafter
      show tm.idle.val = _
      rw [hidv', hka]
      have := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far
        (TcpLayerTopCloseArriveSpec.userTimeoutVal C1)
      omega
    have hwake : after.timers.wake.val = min after.timers.retransmit.val
        (min after.timers.ack.val
          (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val))) := by
      subst hafter
      show tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))
      rw [htr, hta, httw, htp]
      exact hwv
    refine ⟨n_sound, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, ⟨by subst hafter; rfl, by subst hafter; rfl⟩, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl,
      by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl, n_rsh, n_scal, n_mss, n_rec,
      fun h => ?_, fun _ hact => ⟨by subst hafter; exact hka, hutD hact, hidle, hwake,
        by subst hafter; rfl, by subst hafter; rfl, by subst hafter; rfl⟩, by subst hafter; rfl, by subst hafter; rfl⟩
    have h' : row.incarnation.idle = .Off := h
    rw [hid] at h'
    cases h'

#print axioms crossing_native

end TcpLayerTopHandshakeSynSentCrossingProcRow

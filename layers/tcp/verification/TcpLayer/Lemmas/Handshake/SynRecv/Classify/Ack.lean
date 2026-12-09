import FictionetLayerTcp
import TcpLayer.Effect.Ring.Clear
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # The callees of a SYN-RECEIVED arrival (`TcpLayerTopHandshakeSynRecvClassifyAck`)

Per-function `*_spec` lemmas for what `arrive_open_general_with` calls on a
`SYN-RECEIVED` row (`arrive.rs`), each unfolding only its own function:

* `passive_back_to_listen_row_spec`: the passive row returns to LISTEN and
  abandons any queued send data.
* `arrive_open_syn_syn_recv_spec`: the SYN check (RFC 9293 section 3.10.7.4,
  fourth check): the native return predicate selects LISTEN. Otherwise the
  row answers with a rate-limited challenge ACK (RFC 5961 sections 4.2, 7).
* `arrive_ack_with_syn_recv_spec`: the ACK check (fifth check, RFC 5961
  section 5.2): an ACK outside `[SND.UNA - MAX.SND.WND, SND.MAX]` is dropped
  with an ACK owed; one at or below SND.UNA is answered with a reset
  `<SEQ=SEG.ACK><CTL=RST>`; one past SND.UNA moves the row to ESTABLISHED
  (FIN-WAIT-1 when a CLOSE queued a FIN), and the run goes on exactly as on
  that row (`synAckedRow`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClassifyEnv

/-- A passive return to LISTEN abandons queued SEND data in `send_buffer`. -/
abbrev passiveListenRow {B E : Type} (c : conn.Conn B E) (rs : conn.ReopenState) : conn.Conn B E :=
  { listenRow c rs with
    reports := TcpLayerPassiveBackToListen.abandonedReports c.reports
      (UScalar.cast .U64 c.send_buffer.len) }

/-- A passive reset abandons queued SEND data before returning the row to LISTEN. -/
def passiveResetRow {B E : Type} (c : conn.Conn B E) (m : U8) (rs : conn.ReopenState) : conn.Conn B E :=
  let initial := listenRow c rs
  let queued := UScalar.cast .U64 c.send_buffer.len
  let reported := if queued > 0#u64 then
    { initial with reports := { initial.reports with
        abandoned := core.num.U64.saturating_add initial.reports.abandoned queued
        pending := true } }
    else initial
  { reported with incarnation.cold_mask := m, changed := true }

/-- The row `reset` makes of an actively opened `SYN-RECEIVED` row
(`reset_syn_recv_spec`): CLOSED, buffers and flight table flushed, a "connection refused" report. -/
def refusedRow {B E : Type} (c : conn.Conn B E) (m : U8) (rs : conn.ReopenState) : conn.Conn B E :=
  { c with
    incarnation.state := .Closed
    owes := match c.reset with | .None => false | .Owed .. => true
    incarnation.ack_owed := false
    changed := true
    incarnation.keep_alive_owed := .No
    incarnation.cold_mask := m
    incarnation.timers := conn.Timers.NONE
    incarnation.send := { c.incarnation.send with fin := .None }
    incarnation.retrans.first_handoff := .None
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize }
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize }
    early := { c.early with len := 0#usize, dropped := 0#u64 }
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := false
    reports := { c.reports with close := .Refused, pending := true }
    reopen := rs
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 }
    flight := TcpEffect.flightCleared c.flight }

end TcpLayerTopHandshakeSynRecvClassifyEnv

namespace TcpLayerTopHandshakeSynRecvClassifyAck

open TcpLayerArrive (ok_inj)

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `listen_again` -/

/-- `passive_back_to_listen` puts the row back in LISTEN: `passiveListenRow`,
with the reopen state cleared and any queued SEND octets reported as abandoned. -/
theorem passive_back_to_listen_row_spec (c : conn.Conn B E) :
    ∃ rs : conn.ReopenState,
      arrive.Conn.passive_back_to_listen iR iM eR eM c =
        ok (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs) ∧
      rs.from_tw = false ∧ rs.prev_max = seq.CYCLE := by
  obtain ⟨rs, row, empty, run, shape, _, _, fromTw, saved⟩ :=
    TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM c
  subst rs
  rw [shape] at run
  exact ⟨conn.ReopenState.NONE, run, fromTw, saved⟩

/-! ## The SYN check -/

private theorem back_of {c : conn.Conn B E} {back : Bool}
    (run : arrive.Conn.returns_to_listen iR iM eR eM c = ok back) :
    back = TcpLayerReturnsToListen.returnsToListen c :=
  ok_inj (run.symm.trans (TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c))

/-- An unacceptable SYN returns a SYN-RECEIVED row to LISTEN when the native
return predicate holds. Otherwise it takes the challenge ACK path. -/
theorem arrive_open_syn_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived) :
    (TcpLayerReturnsToListen.returnsToListen c = true →
      ∃ rs : conn.ReopenState,
        arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          ok (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs) ∧
        rs.from_tw = false ∧ rs.prev_max = seq.CYCLE) ∧
    (TcpLayerReturnsToListen.returnsToListen c = false →
      ∀ r, arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok r ↔
        TcpLayerArriveOpenSyn.Challenge iR iM eR eM c sg r) := by
  have back := TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c
  refine ⟨fun goes => ?_, fun stays r => ?_⟩
  · obtain ⟨rs, listened, cold, floor⟩ := passive_back_to_listen_row_spec iR iM eR eM c
    exact ⟨rs, (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg _).mpr
      (.listen hst (back.trans (congrArg ok goes)) listened), cold, floor⟩
  · constructor
    · intro run
      cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg r).mp run with
      | listen _ goes _ =>
        rw [← back_of iR iM eR eM goes] at stays
        cases stays
      | synRcvdChallenge _ _ challenge => exact challenge
      | openChallenge notSynRcvd _ => exact absurd hst notSynRcvd
    · intro challenge
      exact (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg r).mpr
        (.synRcvdChallenge hst (back.trans (congrArg ok stays)) challenge)

/-- The SYN check on a SYN-RECEIVED row that does not go back, by cases: the
row with the challenge ACK owed (or not), or, when an ACK is owed, the segment
carries ACK and it is the crossing SYN,ACK (awaited, SEG.SEQ the peer's ISN,
SEG.ACK covering our SYN), the same row marked `Arrived`. -/
theorem arrive_open_syn_active_run (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived)
    (hop : TcpLayerReturnsToListen.returnsToListen c = false)
    (hI : c.incarnation.send.iss.val < 2 ^ 62) :
    ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
      (arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          ok (if c1.incarnation.ack_owed then { c1 with owes := true } else c1) ∨
        (c1.incarnation.ack_owed = true ∧ (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true ∧
          c.incarnation.send_cold.crossing = .Awaited ∧
          seq.wire c.incarnation.recv.irs = ok sg.seq ∧
          (∃ ack, seq.lift_seq c.incarnation.send.iss sg.ack = ok ack ∧
            c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max) ∧
          arrive.Conn.arrive_open_syn iR iM eR eM c sg =
            ok { { c1 with incarnation.send_cold :=
              { c1.incarnation.send_cold with crossing := .Arrived } } with owes := true })) := by
  obtain ⟨c1, hc1, sent, ch, hc1e, -⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
  have runOf := (arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst).2 hop
  have hI1 : c1.incarnation.send.iss.val < 2 ^ 62 := by rw [hc1e]; exact hI
  obtain ⟨out, run, cases⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM c1 sg hI1
  refine ⟨c1, hc1, ?_⟩
  cases hb : c1.incarnation.ack_owed
  · exact Or.inl ((runOf _).mpr (.withheld hc1 hb))
  cases ha : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack
  · exact Or.inl ((runOf _).mpr (.bare hc1 hb ((TcpLayerArrive.has_ack sg.flags).trans (congrArg ok ha))))
  rcases cases with same | ⟨-, aw, peer, ack, lift, lo, hi, shape⟩
  · subst same
    exact Or.inl ((runOf _).mpr
      (.acked hc1 hb ((TcpLayerArrive.has_ack sg.flags).trans (congrArg ok ha)) run))
  · have marked := (runOf _).mpr
      (.acked hc1 hb ((TcpLayerArrive.has_ack sg.flags).trans (congrArg ok ha)) run)
    rw [shape] at marked
    rw [hc1e] at aw peer lift lo hi
    exact Or.inr ⟨rfl, rfl, aw, peer, ⟨ack, lift, lo, hi⟩, marked⟩

/-- A native reset returns a passive row without queued FIN to LISTEN.
Otherwise the reset closes the row, flushes its buffers and reports refusal. -/
theorem reset_syn_recv_spec (c next : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok next) :
    TcpLayerTopInv.ColdMaskSound next ∧
    (TcpLayerReturnsToListen.returnsToListen c = true →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.prev_max = seq.CYCLE) ∧
    (TcpLayerReturnsToListen.returnsToListen c = false →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.prev_max = seq.CYCLE) := by
  cases (TcpLayerReset.reset_effect iR iM eR eM c next).mp h with
  | @listen l r _ stays listen refresh =>
    have goes := back_of iR iM eR eM stays
    obtain ⟨rs, initial, _, listen', shape, deferred, _, fromTw, floor⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM c
    obtain rfl : l = initial := ok_inj (listen.symm.trans listen')
    obtain ⟨mask, refresh', md, hs⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM l
    obtain rfl := ok_inj (refresh.symm.trans refresh')
    exact ⟨hs, fun _ => ⟨mask, rs, by
        unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
        rw [shape]
        unfold TcpLayerPassiveBackToListen.abandonedReports
        by_cases hq : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
          (simp only [hq, ↓reduceIte]; rfl), md.trans deferred, fromTw, floor⟩,
      fun stays' => by rw [← goes] at stays'; cases stays'⟩
  | @close back cr r sb rb ea sa stays notBack closeRow sendClear recvClear
      earlyClear sackedClear refresh =>
    have stays' : TcpLayerReturnsToListen.returnsToListen c = false := by
      rw [← back_of iR iM eR eM stays]
      simpa [TcpLayerStateRead.synReceived, state] using notBack
    have reportedRow : TcpLayerReset.reported c =
        { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } := by
      unfold TcpLayerReset.reported TcpLayerReset.closeReport
      simp [TcpLayerStateRead.synReceived, state]
    rw [reportedRow] at closeRow
    obtain ⟨rs, initial, _, close, shape, deferred, floor, fromTw, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM
        { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } }
    obtain rfl : cr = initial := ok_inj (closeRow.symm.trans close)
    obtain rfl : sb = { cr.send_buffer with start := 0#usize, len := 0#usize } :=
      ok_inj (sendClear.symm.trans (TcpEffect.ring_clear_eq _ _ _))
    obtain rfl : rb = { cr.recv_buffer with start := 0#usize, len := 0#usize } :=
      ok_inj (recvClear.symm.trans (TcpEffect.ring_clear_eq _ _ _))
    obtain rfl : ea = { cr.early with len := 0#usize, dropped := 0#u64 } :=
      ok_inj (earlyClear.symm.trans (TcpEffect.runs_clear_eq _ _ _))
    obtain rfl : sa = { cr.sacked with len := 0#usize, dropped := 0#u64 } :=
      ok_inj (sackedClear.symm.trans (TcpEffect.runs_clear_eq _ _ _))
    obtain ⟨mask, refresh', md, hs⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
      { cr with
        sacked := { cr.sacked with len := 0#usize, dropped := 0#u64 }
        send_buffer := { cr.send_buffer with start := 0#usize, len := 0#usize }
        recv_buffer := { cr.recv_buffer with start := 0#usize, len := 0#usize }
        early := { cr.early with len := 0#usize, dropped := 0#u64 } }
    obtain rfl := ok_inj (refresh.symm.trans refresh')
    refine ⟨hs, fun goes => (Bool.false_ne_true (stays'.symm.trans goes)).elim, fun _ => ?_⟩
    refine ⟨mask, rs, ?_, md.trans deferred, fromTw, floor⟩
    rw [shape]
    rfl

/-- Reads the ACK stage on SYN-RECEIVED, through the direct
`accept_ack` call on an advancing ACK. -/
abbrev arrive_ack_with_syn_recv_spec :=
  @TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage

#print axioms arrive_open_syn_syn_recv_spec
#print axioms arrive_open_syn_active_run
#print axioms reset_syn_recv_spec

end TcpLayerTopHandshakeSynRecvClassifyAck

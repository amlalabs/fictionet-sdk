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
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Arrive.Reset
import TcpLayer.Effect.Arrive.ArriveOpenSyn
import TcpLayer.Effect.Arrive.ReturnsToListen

/-! # The callees of a SYN-RECEIVED arrival (`TcpLayerTopHandshakeSynRecvClassifyAck`)

Per-function `*_spec` lemmas for what `arrive_open_general_with` calls on a
`SYN-RECEIVED` row (`arrive.rs`), each unfolding only its own function:

* `listen_again_row_spec`: `listen_again` makes `listenRow` (the row back in
  LISTEN, its reopen state cleared).
* `arrive_open_syn_syn_recv_spec`: the SYN check (RFC 9293 section 3.10.7.4,
  fourth check): a row reopened from TIME-WAIT goes back to it
  (`restore_time_wait`), a passive one back to LISTEN (`listen_again`), when
  the SYN is at or past RCV.NXT; one below RCV.NXT is not handled; an active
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
(`reset_syn_recv_spec`): CLOSED, buffers flushed, a "connection refused" report. -/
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
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }

end TcpLayerTopHandshakeSynRecvClassifyEnv

namespace TcpLayerTopHandshakeSynRecvClassifyAck

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec sub0_spec)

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
      rs.from_tw = false ∧ rs.saved = none := by
  obtain ⟨rs, row, empty, run, shape, _, _, fromTw, saved⟩ :=
    TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM c
  subst rs
  rw [shape] at run
  exact ⟨conn.ReopenState.NONE, run, fromTw, saved⟩

/-! ## The SYN check -/

private theorem saved_of_has {c : conn.Conn B E} {saved : Bool}
    (hasSaved : conn.ReopenState.has_saved c.reopen = ok saved) : saved = c.reopen.saved.isSome :=
  ok_inj (hasSaved.symm.trans (TcpLayerTier1.reopen_has_saved_eq c.reopen))

private theorem back_of {c : conn.Conn B E} {back : Bool}
    (run : arrive.Conn.returns_to_listen iR iM eR eM c = ok back) :
    back = TcpLayerReturnsToListen.returnsToListen c :=
  ok_inj (run.symm.trans (TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c))

/-- `arrive_open_syn` on a `SYN-RECEIVED` row (RFC 9293 section 3.10.7.4,
fourth check): a row reopened from TIME-WAIT goes back to it, a row that
returns to LISTEN (opened passively, the user has not called CLOSE) goes back
to LISTEN; any other row takes the rate-limited challenge ACK (RFC 5961
sections 4.2, 7), and when an ACK is then owed and the segment carries ACK,
the crossing mark (`crossing_syn_ack_arrived`): `Challenge`. -/
theorem arrive_open_syn_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived) :
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      ∃ c', arrive.Conn.restore_time_wait_at iR iM eR eM c c.now = ok c' ∧
        arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c') ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
      TcpLayerReturnsToListen.returnsToListen c = true →
      ∃ rs : conn.ReopenState,
        arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          ok (TcpLayerTopHandshakeSynRecvClassifyEnv.passiveListenRow c rs) ∧
        rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
      TcpLayerReturnsToListen.returnsToListen c = false →
      ∀ r, arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok r ↔
        TcpLayerArriveOpenSyn.Challenge iR iM eR eM c sg r) := by
  have hasSaved := TcpLayerTier1.reopen_has_saved_eq c.reopen
  have back := TcpLayerReturnsToListen.returns_to_listen_eq iR iM eR eM c
  refine ⟨fun hft hact => ?_, fun hn hop => ?_, fun hn hop r => ?_⟩
  · obtain ⟨saved, present⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨_, restored, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c saved present
    obtain ⟨c', hrtw, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_at_spec iR iM eR eM c _ c.now saved present restored
    exact ⟨c', hrtw, (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg c').mpr
      (.timeWait hst hft (hasSaved.trans (congrArg ok hact)) hrtw)⟩
  · have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    obtain ⟨rs, hla, hft, hsa⟩ := passive_back_to_listen_row_spec iR iM eR eM c
    exact ⟨rs, (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg _).mpr
      (.listen hst hasSaved hb (back.trans (congrArg ok hop)) hla), hft, hsa⟩
  · have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    constructor
    · intro run
      cases (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg r).mp run with
      | timeWait _ fromTw has _ =>
        exact absurd ⟨fromTw, (saved_of_has has).symm⟩ hn
      | listen _ _ _ stays _ =>
        rw [← back_of iR iM eR eM stays] at hop
        cases hop
      | synRcvdChallenge _ _ _ _ challenge => exact challenge
      | openChallenge notSynRcvd _ => exact absurd hst notSynRcvd
    · intro challenge
      exact (TcpLayerArriveOpenSyn.arrive_open_syn_effect iR iM eR eM c sg r).mpr
        (.synRcvdChallenge hst hasSaved hb (back.trans (congrArg ok hop)) challenge)

/-- The SYN check on a SYN-RECEIVED row that does not go back, by cases: the
row with the challenge ACK owed (or not), or, when an ACK is owed, the segment
carries ACK and it is the crossing SYN,ACK (awaited, SEG.SEQ the peer's ISN,
SEG.ACK covering our SYN), the same row marked `Arrived`. -/
theorem arrive_open_syn_active_run (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived)
    (hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true))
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
  have runOf := (arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst).2.2 hn hop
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

/-- The successful native reset selects the saved connection, LISTEN, or
the flushed row, with the mask from that actual branch. A row that returns
to LISTEN (opened passively, the user has not called CLOSE) goes back to
LISTEN; any other is refused. -/
theorem reset_syn_recv_spec (c next : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok next) :
    TcpLayerTopInv.ColdMaskSound next ∧
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      arrive.Conn.restore_time_wait_at iR iM eR eM c c.now = ok next) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
      TcpLayerReturnsToListen.returnsToListen c = true →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) →
      TcpLayerReturnsToListen.returnsToListen c = false →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) := by
  cases (TcpLayerReset.reset_effect iR iM eR eM c next).mp h with
  | timeWait _ fromTw hasSaved checked =>
    have selected : c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true :=
      ⟨fromTw, (saved_of_has hasSaved).symm⟩
    obtain ⟨saved, present⟩ := Option.isSome_iff_exists.mp selected.2
    obtain ⟨mask, restoreRun, _, refresh⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec iR iM eR eM c saved present
    let restored : conn.Conn B E :=
      { TcpLayerTopTimersTickRto.timeWaitRestoreRow c saved with
        incarnation.cold_mask := mask, changed := true }
    have sound : TcpLayerTopInv.ColdMaskSound restored :=
      (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM _ _ refresh).2
    refine ⟨?_, fun _ _ => checked, fun impossible _ => absurd selected impossible,
      fun impossible _ => absurd selected impossible⟩
    have continuation := checked
    unfold arrive.Conn.restore_time_wait_at at continuation
    rw [restoreRun, bind_ok] at continuation
    obtain ⟨due, _, continuation⟩ := bind_ok_inv continuation
    cases due
    · rw [← ok_inj continuation]
      exact sound
    · let reported : conn.Conn B E :=
        { restored with reports := { restored.reports with close := .Normal, pending := true } }
      obtain ⟨_, after, _, closeRun, shape, _, _, notReopened, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reported
      have result : next = after := ok_inj (continuation.symm.trans closeRun)
      subst next
      apply TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := restored)
      · exact congrArg (·.cold_mask) shape
      · intro cold
        apply sound.1
        exact TcpLayerTopTimersTickCloseRow.coldTx_close_row cold
          (congrArg (·.state) shape) (congrArg (·.tos) shape) (congrArg (·.hop_limit) shape)
          (congrArg (·.ecn) shape) (congrArg (·.agreed) shape) (congrArg (·.send_cold) shape)
          (congrArg (·.congestion) shape) (Nat.le_of_eq (congrArg (·.early.len.val) shape))
          (congrArg (·.settings.algorithm) shape)
      · intro cold
        apply sound.2
        exact TcpLayerTopTimersTickCloseRow.coldRx_close_row cold
          (congrArg (·.send_cold) shape) (congrArg (·.congestion) shape)
          (Nat.le_of_eq (congrArg (·.sacked.len.val) shape))
          ((congrArg (·.reopen.from_tw) shape).trans notReopened)
          (congrArg (·.retrans.r1_advised) shape) (congrArg (·.ecn) shape) (congrArg (·.agreed) shape)
          (congrArg (·.settings.algorithm) shape) (congrArg (·.recv_cold) shape)
  | @listen saved l r _ hasSaved notRestored stays listen refresh =>
    have selected : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by
      rw [saved_of_has hasSaved] at notRestored
      exact fun p => by rw [p.1, p.2] at notRestored; cases notRestored
    have goes := back_of iR iM eR eM stays
    obtain ⟨rs, initial, _, listen', shape, deferred, _, fromTw, savedNone⟩ :=
      TcpLayerTopTimersTickRto.passive_back_to_listen_spec iR iM eR eM c
    obtain rfl : l = initial := ok_inj (listen.symm.trans listen')
    obtain ⟨mask, refresh', md, hs⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM l
    obtain rfl := ok_inj (refresh.symm.trans refresh')
    exact ⟨hs, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ selected,
      fun _ _ => ⟨mask, rs, by
        unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
        rw [shape]
        unfold TcpLayerPassiveBackToListen.abandonedReports
        by_cases hq : UScalar.cast .U64 c.send_buffer.len > 0#u64 <;>
          (simp only [hq, ↓reduceIte]; rfl), md.trans deferred, fromTw, savedNone⟩,
      fun _ stays' => by rw [← goes] at stays'; cases stays'⟩
  | @close saved back cr r sb rb ea sa hasSaved notRestored stays notBack closeRow sendClear recvClear
      earlyClear sackedClear refresh =>
    have selected : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) := by
      rw [saved_of_has hasSaved] at notRestored
      intro p
      simp [TcpLayerStateRead.synReceived, state, p.1, p.2] at notRestored
    have stays' : TcpLayerReturnsToListen.returnsToListen c = false := by
      rw [← back_of iR iM eR eM stays]
      simpa [TcpLayerStateRead.synReceived, state] using notBack
    have reportedRow : TcpLayerReset.reported c =
        { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } := by
      unfold TcpLayerReset.reported TcpLayerReset.closeReport
      simp [TcpLayerStateRead.synReceived, state]
    rw [reportedRow] at closeRow
    obtain ⟨rs, initial, _, close, shape, deferred, savedNone, fromTw, _⟩ :=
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
    refine ⟨hs, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ selected,
      fun _ goes => (Bool.false_ne_true (stays'.symm.trans goes)).elim, fun _ _ => ?_⟩
    refine ⟨mask, rs, ?_, md.trans deferred, fromTw, savedNone⟩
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

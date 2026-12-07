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

/-- `listen_again` puts the row back in LISTEN: `listenRow`, with the reopen
state cleared. -/
theorem listen_again_row_spec (c : conn.Conn B E) :
    ∃ rs : conn.ReopenState,
      arrive.Conn.listen_again iR iM eR eM c = ok (listenRow c rs) ∧
      rs.from_tw = false ∧ rs.saved = none := by
  obtain ⟨rs, row, empty, run, shape, _, _, fromTw, saved⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM c
  subst rs
  rw [shape] at run
  exact ⟨conn.ReopenState.NONE, run, fromTw, saved⟩

/-! ## The SYN check -/

private theorem state_self (c : conn.Conn B E) (hst : c.state = .SynReceived) :
    ({ c with incarnation.state := conn.State.SynReceived } : conn.Conn B E) = c := by
  rw [← hst]

private theorem opened_self (c : conn.Conn B E) (hst : c.state = .SynReceived) (o : conn.Opened)
    (ho : c.opened = o) :
    ({ c with incarnation.state := conn.State.SynReceived, incarnation.opened := o } : conn.Conn B E) = c := by
  rw [← hst, ← ho]

/-- `arrive_open_syn` on a `SYN-RECEIVED` row (RFC 9293 section 3.10.7.4,
fourth check): a row reopened from TIME-WAIT goes back to it, a passive one
back to LISTEN; an active row takes the rate-limited challenge ACK (RFC 5961
sections 4.2, 7), and when an ACK is then owed and the segment carries ACK,
the crossing mark (`crossing_syn_ack_arrived`). -/
theorem arrive_open_syn_syn_recv_spec (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived) :
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      ∃ c', arrive.Conn.restore_time_wait_at iR iM eR eM c c.now = ok c' ∧
        arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok c') ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.opened = .Passive →
      ∃ rs : conn.ReopenState,
        arrive.Conn.arrive_open_syn iR iM eR eM c sg = ok (listenRow c rs) ∧
        rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.opened = .Active →
      ∃ c1, conn.Conn.owe_challenge_ack iR iM eR eM c = ok c1 ∧
        arrive.Conn.arrive_open_syn iR iM eR eM c sg =
          (if c1.incarnation.ack_owed then
             (if (TcpProtoSpec.Flags.ofNat sg.flags.val).ack then
                (do let c2 ← arrive.Conn.crossing_syn_ack_arrived iR iM eR eM c1 sg
                    ok { c2 with owes := true })
              else ok { c1 with owes := true })
           else ok c1)) := by
  refine ⟨fun hft hact => ?_, fun hn hop => ?_, fun hn hop => ?_⟩
  · obtain ⟨saved, present⟩ := Option.isSome_iff_exists.mp hact
    obtain ⟨_, restored, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c saved present
    obtain ⟨_, hrtw, _⟩ :=
      TcpLayerTopTimersTickRto.restore_time_wait_at_spec iR iM eR eM c _ c.now saved present restored
    refine ⟨_, hrtw, ?_⟩
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hft, hact, Bool.and_self, hrtw]
  · obtain ⟨rs, hla, hft, hsa⟩ := listen_again_row_spec iR iM eR eM c
    refine ⟨rs, ?_, hft, hsa⟩
    have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hb, Bool.false_eq_true, hop, opened_self c hst _ hop, hla]
  · have hb : (c.reopen.from_tw && c.reopen.saved.isSome) = false :=
      Bool.eq_false_iff.mpr fun h => hn ((Bool.and_eq_true _ _).mp h)
    obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_spec iR iM eR eM c
    refine ⟨c1, hc1, ?_⟩
    unfold arrive.Conn.arrive_open_syn
    simp only [hst, bind_ok, uncurry_apply_pair, ↓reduceIte, state_self c hst,
      TcpLayerTier1.reopen_has_saved_eq, hb, Bool.false_eq_true, hop, opened_self c hst _ hop,
      hc1, TcpLayerArrive.has_ack]

/-- The SYN check on an active SYN-RECEIVED row, by cases: the row with the
challenge ACK owed (or not), or, when an ACK is owed, the segment carries ACK
and it is the crossing SYN,ACK (awaited, SEG.SEQ the peer's ISN, SEG.ACK
covering our SYN), the same row marked `Arrived`. -/
theorem arrive_open_syn_active_run (c : conn.Conn B E) (sg : arrive.Seg)
    (hst : c.state = .SynReceived)
    (hn : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true)) (hop : c.opened = .Active)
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
  obtain ⟨c1', hc1', heq⟩ := (arrive_open_syn_syn_recv_spec iR iM eR eM c sg hst).2.2 hn hop
  rw [hc1] at hc1'
  have e : c1 = c1' := ok_inj hc1'
  rw [← e] at heq
  have hI1 : c1.incarnation.send.iss.val < 2 ^ 62 := by rw [hc1e]; exact hI
  obtain ⟨out, run, cases⟩ := TcpLayerArrive.crossing_arrived_run iR iM eR eM c1 sg hI1
  refine ⟨c1, hc1, ?_⟩
  rw [heq]
  cases hb : c1.incarnation.ack_owed
  · exact Or.inl (by simp)
  cases ha : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack
  · exact Or.inl (by simp)
  rcases cases with same | ⟨-, aw, peer, ack, lift, lo, hi, shape⟩
  · exact Or.inl (by simp [run, same])
  · rw [hc1e] at aw peer lift lo hi
    exact Or.inr ⟨rfl, rfl, aw, peer, ⟨ack, lift, lo, hi⟩, by simp [run, shape]⟩

/-- The successful native reset selects the saved connection, LISTEN, or
the flushed active row, with the mask from that actual branch. -/
theorem reset_syn_recv_spec (c next : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (h : arrive.Conn.reset iR iM eR eM c = ok next) :
    TcpLayerTopInv.ColdMaskSound next ∧
    (c.reopen.from_tw = true → c.reopen.saved.isSome = true →
      arrive.Conn.restore_time_wait_at iR iM eR eM c c.now = ok next) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.incarnation.opened = .Passive →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) ∧
    (¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) → c.incarnation.opened = .Active →
      ∃ (m : U8) (rs : conn.ReopenState),
        next = TcpLayerTopHandshakeSynRecvClassifyEnv.refusedRow c m rs ∧
        (m.val &&& conn.COLD_DEFERRED.val) = 0 ∧ rs.from_tw = false ∧ rs.saved = none) := by
  unfold arrive.Conn.reset at h
  simp only [state, bind_ok, uncurry_apply_pair, TcpLayerTier1.reopen_has_saved_eq, Bool.true_and] at h
  by_cases restore : (c.reopen.from_tw && c.reopen.saved.isSome) = true
  · have selected := (Bool.and_eq_true _ _).mp restore
    have checked : arrive.Conn.restore_time_wait_at iR iM eR eM c c.now = ok next := by
      simpa only [restore, ↓reduceIte, state_self c state] using h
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
  · have selected : ¬ (c.reopen.from_tw = true ∧ c.reopen.saved.isSome = true) :=
      fun p => restore ((Bool.and_eq_true _ _).mpr p)
    simp only [restore, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
    cases opened : c.incarnation.opened with
    | Passive =>
      simp only [opened, bind_ok, uncurry_apply_pair, ↓reduceIte, opened_self c state .Passive opened] at h
      obtain ⟨rs, initial, _, listen, shape, deferred, _, fromTw, saved⟩ :=
        TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM c
      let queued := UScalar.cast .U64 c.send_buffer.len
      let reported := if queued > 0#u64 then
        { initial with reports := { initial.reports with
            abandoned := core.num.U64.saturating_add initial.reports.abandoned queued
            pending := true } }
        else initial
      rw [listen] at h
      simp only [bind_ok, lift] at h
      have notice :
          (if queued > 0#u64 then
            ok { initial with reports := { initial.reports with
              abandoned := core.num.U64.saturating_add initial.reports.abandoned queued
              pending := true } }
          else ok initial) = ok reported := by
        unfold reported
        split <;> rfl
      rw [notice, bind_ok] at h
      obtain ⟨mask, refresh, md, hs⟩ :=
        TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM reported
      rw [refresh, bind_ok] at h
      rw [← ok_inj h]
      have keptMask : reported.incarnation.cold_mask = initial.incarnation.cold_mask := by
        unfold reported
        split <;> rfl
      exact ⟨hs, fun h₁ h₂ => absurd ⟨h₁,h₂⟩ selected,
        fun _ _ => ⟨mask, rs, by
          unfold TcpLayerTopHandshakeSynRecvClassifyEnv.passiveResetRow
          dsimp only [reported]
          rw [shape]; rfl, md.trans (by rw [keptMask]; exact deferred), fromTw, saved⟩,
        fun _ impossible => nomatch impossible⟩
    | Active =>
      simp only [opened, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
      let reported := { c with reports := { c.reports with close := conn.CloseReport.Refused, pending := true } }
      have same :
          ({ c with
            incarnation := { c.incarnation with state := .SynReceived, opened := .Active }
            reports := { c.reports with close := conn.CloseReport.Refused, pending := true } } : conn.Conn B E) =
            reported := by rw [← state, ← opened]
      obtain ⟨rs, initial, _, close, shape, deferred, saved, fromTw, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reported
      rw [same, close, bind_ok] at h
      simp only [TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, lift, bind_ok] at h
      let drained := { initial with
        send_buffer := { initial.send_buffer with start := 0#usize, len := 0#usize }
        recv_buffer := { initial.recv_buffer with start := 0#usize, len := 0#usize }
        early := { initial.early with len := 0#usize, dropped := 0#u64 }
        sacked := { initial.sacked with len := 0#usize, dropped := 0#u64 } }
      obtain ⟨mask, refresh, md, hs⟩ :=
        TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM drained
      change Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM drained)
        (fun row => ok { row with changed := true }) = ok next at h
      rw [refresh, bind_ok] at h
      rw [← ok_inj h]
      refine ⟨hs, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ selected, ?_, ?_⟩
      · intro _ impossible
        cases impossible
      · intro _ _
        refine ⟨mask, rs, ?_, md.trans deferred, fromTw, saved⟩
        dsimp only [drained]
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

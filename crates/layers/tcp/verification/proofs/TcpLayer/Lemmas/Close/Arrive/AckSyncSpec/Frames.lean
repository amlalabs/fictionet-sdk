import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants

/-! # Phase 3 (close): total Aeneas `*_spec` for `arrive.Conn.arrive_ack_with` on non-`TimeWait` synchronized states

Covers `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`
in a single unified total theorem `arrive_ack_with_sync_total_spec`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveAckSyncSpecFrames`: cold-mask, retransmit, RTT and sender frame facts after the ACK check
- `TcpLayerTopCloseArriveAckSyncSpecStages`: the ACK stages (duplicate, SACK, advancing, Karn, timers, probe answer, stall) and their specs
- `TcpLayerTopCloseArriveAckSyncSpecCore`: accept_ack_stage_core: the ACK stage of accept_ack on a synchronized row
- `TcpLayerTopCloseArriveAckSyncSpecSync`: accept_ack_sync_detail_spec and the take and total specs of arrive_ack_with on it (one module: the total specs restate its match)
- `TcpLayerTopCloseArriveAckSyncSpecDeadlines`: held and ECE deadlines, advancing timers and Karn kept through arrive_ack_with
- `TcpLayerTopCloseArriveAckSyncSpecRetransmit`: retransmit, persist and hold-source specs of the synchronized ACK
- `TcpLayerTopCloseArriveAckSyncSpecStageDetail`: stage detail, non-advancing Karn and SACK stage specs of arrive_ack_with
- `TcpLayerTopCloseArriveAckSyncSpecFar`: the retransmit deadline at FAR
- `TcpLayerTopCloseArriveAckSyncSpecHoldSack`: the SACK hold through the ACK stage
- `TcpLayerTopCloseArriveAckSyncSpecObservation`: SYN observation and advancing Karn specs
-/

/-! # TcpLayerTopCloseArriveAckSyncSpec: cold-mask, retransmit, RTT and sender frame facts after the ACK check -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open TcpProtoSpec

open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec



open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem or_mono {a b c d : Bool} (h1 : a = true → c = true) (h2 : b = true → d = true) :
    (a || b) = true → (c || d) = true := by
  cases a <;> cases b <;> simp_all

theorem coldMaskSound_of_window_nz {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : c'.congestion.recovery = c.congestion.recovery)
    (h8 : c'.state = c.state)
    (h9 : c'.send.window = 0#u64 → c.send.window = 0#u64)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = c.retrans.r1_advised)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : c'.cold_mask = c.cold_mask)
    (hdups : c'.send_cold.sack_dups = c.send_cold.sack_dups) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]
    exact hc.1 (coldTx_mono htx fun clear => clear.frame h1 h2 h3 h4 h5 h6
      (recovery := h7.trans clear.recovery)
      (window := by rw [h8]; exact fun shut => clear.window (h9 shut))
      (early := by rw [h10]; exact clear.early) (sacked := by rw [h12]; exact clear.sacked))
  · intro hrx
    rw [h16]; apply hc.2
    unfold coldRx at hrx ⊢
    rwa [h5, h6, h7, h12, h13, h14, h3, h4, h11, h15, hdups] at hrx

theorem coldMaskSound_of_state_change {c c' : conn.Conn B E}
    (hc : ColdMaskSound c)
    (h1 : c'.tos = c.tos) (h2 : c'.hop_limit = c.hop_limit) (h3 : c'.ecn = c.ecn)
    (h4 : c'.agreed = c.agreed) (h5 : c'.send_cold.urgent_active = c.send_cold.urgent_active)
    (h6 : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (h7 : c'.congestion.recovery = c.congestion.recovery)
    (h8 : (match c'.state with | .Closed | .Listen | .SynSent => false | _ => true) = true →
          (match c.state with | .Closed | .Listen | .SynSent => false | _ => true) = true)
    (h9 : c'.send.window = c.send.window)
    (h10 : c'.early.len = c.early.len) (h11 : c'.settings.algorithm = c.settings.algorithm)
    (h12 : c'.sacked.len = c.sacked.len) (h13 : c'.reopen.from_tw = c.reopen.from_tw)
    (h14 : c'.retrans.r1_advised = c.retrans.r1_advised)
    (h15 : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled)
    (h16 : (c'.cold_mask.val &&& conn.COLD_TX.val) = (c.cold_mask.val &&& conn.COLD_TX.val))
    (h17 : (c'.cold_mask.val &&& conn.COLD_RX.val) = (c.cold_mask.val &&& conn.COLD_RX.val))
    (hdups : c'.send_cold.sack_dups = c.send_cold.sack_dups) :
    ColdMaskSound c' := by
  constructor
  · intro htx
    rw [h16]
    exact hc.1 (coldTx_mono htx fun clear => clear.frame h1 h2 h3 h4 h5 h6
      (recovery := h7.trans clear.recovery)
      (window := fun shut => by
        have before := clear.window (h9.symm.trans shut)
        cases state : c'.state <;> rcases before with old | old | old <;> simp_all)
      (early := by rw [h10]; exact clear.early) (sacked := by rw [h12]; exact clear.sacked))
  · intro hrx
    rw [h17]; apply hc.2
    unfold coldRx at hrx ⊢
    rwa [h5, h6, h7, h12, h13, h14, h3, h4, h11, h15, hdups] at hrx

theorem mask_tx_rx_of_clear_close_bits (m : U8) :
    ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) = (m.val &&& conn.COLD_TX.val) ∧
    ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) = (m.val &&& conn.COLD_RX.val) := by
  have htx : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_TX_eq]; decide
  have hrx : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val = conn.COLD_RX.val := by
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_RX_eq]; decide
  have ha : (m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val = m.val &&& (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val :=
    BitVec.toNat_and m.bv (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).bv
  constructor
  · rw [ha, Nat.and_assoc, htx]
  · rw [ha, Nat.and_assoc, hrx]

/-- An ACK leaving FIN-WAIT-2 keeps the row or arms the deadline on entry. -/
theorem after_ack_finWait2_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final))
    (waiting : final.state = .FinWait2) :
    final = c ∨
      let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 c)
      c.state = .FinWait1 ∧ final.orphaned = c.orphaned ∧ final.settings = c.settings ∧
        final.timers.time_wait = armed.timers.time_wait ∧ final.tw_at_far = armed.tw_at_far := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨enter, closing, last, other⟩ := finished fin
    by_cases wait1 : c.state = .FinWait1
    · refine Or.inr ⟨wait1, ?_⟩
      obtain ⟨_, off, on⟩ := enter wait1
      let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 c)
      obtain ⟨timer, marker, arming⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 c)
      have read : armed.orphaned = c.orphaned ∧ armed.settings = c.settings := by
        dsimp only [armed]
        rw [arming]
        exact ⟨rfl, rfl⟩
      cases idle : c.idle with
      | Off => rw [off idle]; exact ⟨read.1, read.2, rfl, rfl⟩
      | On =>
        obtain ⟨_, _, same, _, _⟩ := on idle
        rw [same]
        exact ⟨read.1, read.2, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, _, same, _⟩ := closing isClosing
        rw [same] at waiting
        cases waiting
      · by_cases isLast : c.state = .LastAck
        · rw [(last isLast).2] at waiting
          cases waiting
        · exact Or.inl (other wait1 isClosing isLast).2
  · exact Or.inl (normal fin).2

/-- An ACK transition that retains an active state keeps the retransmission clock and RTT. -/
theorem after_ack_retransmit_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final))
    (notClosed : final.state ≠ .Closed) (notWait : final.state ≠ .TimeWait) :
    final.timers.retransmit = c.timers.retransmit ∧ final.now = c.now ∧ final.rtt = c.rtt ∧
      final.ecn.timer_hold = c.ecn.timer_hold ∧ final.ecn.hold_end = c.ecn.hold_end := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        exact False.elim (notWait (by rw [same]))
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          exact False.elim (notClosed (by rw [same]))
        · rw [(other isWait isClosing isLast).2]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [(normal fin).2]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `after_ack` never writes the RTT state. -/
theorem after_ack_rtt (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.incarnation.rtt = c.incarnation.rtt := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> rfl
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> rfl
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]
        · rw [(other isWait isClosing isLast).2]
  · rw [(normal fin).2]

theorem after_ack_congestion_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.congestion = c.congestion ∧ final.sacked = c.sacked ∧ final.send_cold = c.send_cold ∧
      final.cc = c.cc ∧ final.ecn = c.ecn ∧ final.recovery_exit = c.recovery_exit ∧
      final.settings = c.settings ∧ final.orphaned = c.orphaned ∧
      (step = .Go → final.send.fin = c.send.fin) := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      | On =>
        obtain ⟨_, _, same, _, _⟩ := on idle
        rw [same]
        unfold TcpEffect.armedFinWait2
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, _, same, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨dropped, closed⟩ := last isLast
          rw [closed]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun go => by rw [dropped] at go; cases go⟩
        · rw [(other isWait isClosing isLast).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [(normal fin).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Fields used by the ACK proofs survive the final state transition. -/
theorem after_ack_sender_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.incarnation.karn = c.incarnation.karn ∧
      final.send.window = c.send.window ∧
      final.retrans.retry_since = c.retrans.retry_since ∧
      final.retrans.retransmissions = c.retrans.retransmissions ∧
      final.send.iss = c.send.iss ∧ final.send.una = c.send.una ∧
      final.send.max = c.send.max ∧ final.congestion = c.congestion ∧ final.ecn = c.ecn := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [(other isWait isClosing isLast).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [(normal fin).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `after_ack` keeps the R1 reported mark. -/
theorem after_ack_r1_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.retrans.r1_advised = c.retrans.r1_advised := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> rfl
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> rfl
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]
        · rw [(other isWait isClosing isLast).2]
  · rw [(normal fin).2]

/-- `after_ack` writes the FIN's state alone of the send variables, and keeps the unsent text. -/
theorem after_ack_send_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    (∃ fin, final.send = { c.send with fin := fin }) ∧ final.send_buffer = c.send_buffer := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with
      | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, idleOff, idleOn⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [idleOff idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨⟨_, rfl⟩, rfl⟩
      | On =>
        obtain ⟨_, _, same, _, _⟩ := idleOn idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨⟨_, rfl⟩, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, _, same, _⟩ := closing isClosing
        rw [same]; exact ⟨⟨_, rfl⟩, rfl⟩
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨⟨_, rfl⟩, rfl⟩
        · obtain ⟨_, same⟩ := other isWait isClosing isLast
          rw [same]; exact ⟨⟨_, rfl⟩, rfl⟩
  · obtain ⟨_, same⟩ := normal fin
    rw [same]; exact ⟨⟨_, rfl⟩, rfl⟩

/-- `after_ack` keeps the resend owed, the cold part of the send state and the congestion state. -/
theorem after_ack_resend_frame (c : conn.Conn B E)
    {step : arrive.Step} {final : conn.Conn B E}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, final)) :
    final.incarnation.resend = c.incarnation.resend ∧
      final.send_cold = c.send_cold ∧
      final.congestion = c.congestion := by
  obtain ⟨actualStep, actual, eq, normal, finished⟩ := after_ack_spec iR iM eR eM c
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj eq)
  by_cases fin : (match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false)
  · obtain ⟨wait, closing, last, other⟩ := finished fin
    by_cases isWait : c.state = .FinWait1
    · obtain ⟨_, off, on⟩ := wait isWait
      cases idle : c.idle with
      | Off => rw [off idle]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl⟩
      | On =>
        obtain ⟨idl, w, same, _, _⟩ := on idle
        rw [same]; unfold TcpEffect.armedFinWait2; split <;> exact ⟨rfl, rfl, rfl⟩
    · by_cases isClosing : c.state = .Closing
      · obtain ⟨_, tm, same, _⟩ := closing isClosing
        rw [same]; exact ⟨rfl, rfl, rfl⟩
      · by_cases isLast : c.state = .LastAck
        · obtain ⟨_, same⟩ := last isLast
          rw [same]; exact ⟨rfl, rfl, rfl⟩
        · rw [(other isWait isClosing isLast).2]; exact ⟨rfl, rfl, rfl⟩
  · rw [(normal fin).2]; exact ⟨rfl, rfl, rfl⟩

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec

namespace TcpLayerTopDataGeneralGoTakesText

open Machines Machines.Calls TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- An acknowledged active close with no peer FIN is FIN-WAIT-2 in both the row and the record. -/
theorem finWait2_record {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (state : c.state = .FinWait2) :
    finWait2 inc.agreed inc.proto = true ∧ c.recv.fin = false := by
  have live : HasFourTuple c.state := by rw [state]; trivial
  have notSynSent : c.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨tw, _, lastAckState, acked⟩ := matched.state_sync live
  rw [state] at tw lastAckState acked
  have ⟨fin, sent⟩ : ∃ fin, ourFinSeq inc.proto = some fin := by
    cases sent : ourFinSeq inc.proto with
    | none => rw [ourFinAcked_eq, sent] at acked; cases acked
    | some fin => exact ⟨fin, rfl⟩
  obtain ⟨_, _, _, _, _, peer, _⟩ := matched.rcv_sync live notSynSent
  have noRecv : c.recv.fin = false := by
    cases took : c.recv.fin with
    | false => rfl
    | true =>
      rw [took] at peer
      rw [timeWait_eq, acked, peer] at tw
      rw [lastAck_eq, sent, peer] at lastAckState
      cases active : activeClose inc.agreed inc.proto <;> simp [active] at tw lastAckState
  have noPeer : peerFinSeq inc.agreed inc.proto = none := by
    rw [noRecv] at peer
    cases value : peerFinSeq inc.agreed inc.proto <;> simp [value] at peer ⊢
  have active := TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none
    inc.agreed inc.proto sent noPeer
  exact ⟨by simp [finWait2, active, acked, noPeer], noRecv⟩

end TcpLayerTopDataGeneralGoTakesText

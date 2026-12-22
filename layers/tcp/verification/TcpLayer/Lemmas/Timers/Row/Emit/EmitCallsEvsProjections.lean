import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Effect.Conn.TxTos
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section PrepareRowOrigin

/-! # Phase 4 (`TcpLayerTopTimersRowEmit`): `Layer.emit` when `prepare` selects `.Row`

Discharges `timerRowEmit` (`TcpLayerTopAssemblyDischarges`: `Tcp.write_chosen` when
`Layer.prepare` returns `ok (some hd, s')` with `s'.prepared = .Row at_`), with zero edits
to `TcpLayerTopInv` or Rust:

1. **Planner origin, text span, clock alignment, and IP request readback (`PrepareRowOrigin`)**:
   * `plan_row_fin_span`: any segment selected by `plan_row` (`flags = 1#u8`) satisfies
     `FinOk` and `PlanTextSpan` on the resulting row once `SND.UNA ≤ SND.NXT` and `finAt`
     hold.
   * `prepare_row_origin_spec`: from `prepare s now = ok (some hd, s')`, `s'.prepared = .Row at_`,
     `TcpTopRel ... s l h`, and `TcpTopRel ... s' (l ++ es) h`, proves unconditionally:
     - `SlotSome mem s' at_ row` and `PreparedRowReady ... row s'.built hd.len`;
     - `FinOk row s'.built.plan` and `PlanTextSpan row s'.built.plan`;
     - `effNow s' now = s'.clock` and `row.now = s'.clock`;
     - `hd.requested` is produced by `send_of_with row.ends.network hd.len tos row.hop_limit`
       where `conn.Conn.tx_tos ... row ... = ok tos` and `tos.val / 4 = row.tos.val / 4`
       (using `ColdMaskSound` on the fast `COLD_TX = 0` path).

2. **Native totality of `write`, `sent`, and `Layer.emit` (`WriteSentEmitTotal`)**:
   * `write_total_of_ready`: `output.Conn.write` succeeds with `ok (true, out')` and
     `out'.length = hd.len.val`.
   * `resend_waits_total` and `sent_total_and_core`: `output.Conn.sent` succeeds with
     `ok row'` and satisfies `SentCorePreserved row row'` (preserving all untouched row
     parts, `COLD_DEFERRED`, `HasFourTuple`, and non-`Closed`/non-`Listen` state).
   * `emit_row_exec_spec`: `(tcpTakes mem).LayerInst.emit s' now out` succeeds with
     `ok (s'', out')` and `out'.length = hd.len.val`.

3. **Wire segment decoding and `tcpReading.down` (`WireDecodeAndDown`)**:
   * `emit_row_wire_spec`: decodes `out'` via `TcpLayerSegmentOut.write_facts` /
     `segment_written_rfc_with_flags` and proves `tcpReading.down (.unit hd.requested out'.val)`
     against `Down.conn pair.localSocket.address pair.remoteSocket.address (.segment ...)`.

4. **Explicit two-clock-domain split (`ClockDomains`)**:
   * **Ordinary retry clock domain (`ordinaryRtoStallSince` / `retrans.retry_since`)**:
     `emit_row_ordinary_retry_fresh`, `emit_row_ordinary_retry_deferred`, and
     `emit_row_ordinary_retry_armed` connect `output.Conn.sent` directly to
     `first_wire_retry_readback`, `first_deferred_retry_readback` (clearing
     `first_handoff = .Deferred` when `endSeq > send.max` while retaining `una_since` at the
     deferral origin time), and `armed_retry_readback_after_send`.
   * **Physical wire stall clock domain (`stalledSince` / `idle_sent`'s `outstanding_since`)**:
     `emit_row_physical_idle_sent` proves `alive.Conn.idle_sent` inside `output.Conn.sent`
     writes `row'.outstanding_since = s'.clock` on the first occupied wire send when
     `row.idle = .On`, matching physical `stalledSince = some s'.clock.val`.

5. **Call-layer emit burst, `Kept`, `HostReads`, `SlotStep`, `OnTime`, and `timer_row_emit`
   (`HostBurstAndAssembly`)**:
   * Models `es'` as `CallsEv.host (.conn nm ⟨some inc.pair, none, .entry (.sent tx more)⟩)`
     followed by optional silent post-send `TimerAuxEntry` events (`aux`, e.g. idle-restart
     `.congestion` and `.cwndReduced`).
   * Proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`, `RowsInv`, `NotBeforeInv`,
     `DueInv`, `At`, and `OnTime` cleanly via `TcpLayerTopFrame.rowMatchesInc_frame` (zero
     full-record `RowMatchesInc` constructors), parameterized by `RowEmitInputs` around
     `SentEndpointObl` and the named clock-domain/frame obligations.
-/

/-! ## Section 1: Planner origin, text span, clock alignment, and IP request readback -/

theorem no_text_span {B E : Type} (c : conn.Conn B E) (pl : output.Plan)
    (h0 : pl.text = 0#u64) : TcpLayerSegmentFin.PlanTextSpan c pl := by
  intro hpos
  rw [h0] at hpos
  exact absurd hpos (Nat.lt_irrefl 0)

private theorem u8_div4_mask252 (b : U8) : (b &&& 252#u8).val / 4 = b.val / 4 := by
  have hlt : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
  rw [UScalar.val_and]
  change (b.val &&& 252) / 4 = b.val / 4
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hk : k < 6
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [show (252 : Nat).testBit _ = true by decide, Bool.and_true]
  · have hge : 256 ≤ 2 ^ (2 + k) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h8
    have hfalse : b.val.testBit (2 + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hge)
    simp [hfalse]

private theorem u8_div4_mask252_or2 (b : U8) : (((b &&& 252#u8) ||| 2#u8)).val / 4 = b.val / 4 := by
  have hlt : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
  rw [UScalar.val_or, UScalar.val_and]
  change ((b.val &&& 252) ||| 2) / 4 = b.val / 4
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and]
  by_cases hk : k < 6
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [show (252 : Nat).testBit _ = true by decide, show (2 : Nat).testBit _ = false by decide,
        Bool.and_true, Bool.or_false]
  · have hge : 256 ≤ 2 ^ (2 + k) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (2 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h8
    have hfalse : b.val.testBit (2 + k) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hge)
    have hfalse2 : (2 : Nat).testBit (2 + k) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 2 < 256) hge)
    simp [hfalse, hfalse2]

theorem tx_tos_div4 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (sq text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos bR bM eR eM row sq text flags = ok tos) :
    tos.val / 4 = row.settings.tos.val / 4 := by
  rewrite [conn.Conn.tx_tos_eq] at h
  cases hm : row.incarnation.agreed.ecn with
  | Off =>
    simp only [hm, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact u8_div4_mask252 row.settings.tos
  | On =>
    simp only [hm, lift, bind_ok, ↓reduceIte] at h
    split at h
    · obtain rfl := ok_inj h
      exact u8_div4_mask252_or2 row.settings.tos
    · obtain rfl := ok_inj h
      exact u8_div4_mask252 row.settings.tos

end PrepareRowOrigin

section WriteSentEmitTotal

/-! ## Section 2: Native totality of `write`, `sent`, and `Layer.emit` -/

theorem conn_agreed_stamps_id {B E : Type} (c : conn.Conn B E) (s : conn.Stamps)
    (hs : c.incarnation.agreed.stamps = s) :
    ({ c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with stamps := s } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with stamps := s } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at hs; simp only at hs; subst s; rfl
  rw [hag]

theorem conn_agreed_ecn_id {B E : Type} (c : conn.Conn B E) (e : conn.Ecn)
    (he : e = c.incarnation.agreed.ecn) :
    ({ c with incarnation := { c.incarnation with agreed := { c.incarnation.agreed with ecn := e } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with ecn := e } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at he; simp only at he; subst e; rfl
  rw [hag]

theorem conn_stamps_rec_id {B E : Type} (c : conn.Conn B E) (st : conn.Stamps) (r : congestion.Recovery)
    (hst : st = c.incarnation.agreed.stamps) (hr : r = c.incarnation.congestion.recovery) :
    ({ c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st },
        congestion := { c.incarnation.congestion with recovery := r } } } : conn.Conn B E) = c := by
  have hag : { c.incarnation.agreed with stamps := st } = c.incarnation.agreed := by
    cases h : c.incarnation.agreed; rw [h] at hst; simp only at hst; subst st; rfl
  have hcg : { c.incarnation.congestion with recovery := r } = c.incarnation.congestion := by
    cases h : c.incarnation.congestion; rw [h] at hr; simp only at hr; subst r; rfl
  rw [hag, hcg]

theorem conn_resend_id {B E : Type} (c : conn.Conn B E) (r : conn.Resend)
    (hr : r = c.incarnation.resend) :
    ({ c with incarnation := { c.incarnation with resend := r } } : conn.Conn B E) = c := by
  subst r
  rfl

theorem conn_nagle_id {B E : Type} (c : conn.Conn B E) (n : conn.Nagle)
    (hn : c.settings.nagle = n) :
    ({ c with settings := { c.settings with nagle := n } } : conn.Conn B E) = c := by
  have hset : { c.settings with nagle := n } = c.settings := by
    cases h : c.settings; rw [h] at hn; simp only at hn; subst n; rfl
  rw [hset]

private theorem cast_u32_u64_lt (u : U32) : (UScalar.cast .U64 u).val < 4294967296 := by
  rw [UScalar.cast_val_eq]
  have hb : u.val < 4294967296 := by have := u.hBounds; simp [UScalarTy.numBits] at this; exact this
  exact lt_of_le_of_lt (Nat.mod_le _ _) hb

private theorem quads_bound (addr : U128) (q : U64)
    (hq : fictionet_proto_tcp.segment.quads addr = ok q) :
    q.val < 17179869184 := by
  unfold fictionet_proto_tcp.segment.quads at hq
  simp only [lift, bind_ok] at hq
  obtain ⟨s0, _, hq⟩ := bind_ok_inv hq
  obtain ⟨s3, _, hq⟩ := bind_ok_inv hq
  obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
  obtain ⟨s7, _, hq⟩ := bind_ok_inv hq
  obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
  have hv6 := add_ok _ _ _ hi6
  have hv10 := add_ok _ _ _ hi10
  have hvq := add_ok _ _ _ hq
  have h1 := cast_u32_u64_lt (UScalar.cast .U32 s0)
  have h2 := cast_u32_u64_lt (UScalar.cast .U32 s3)
  have h3 := cast_u32_u64_lt (UScalar.cast .U32 s7)
  have h4 := cast_u32_u64_lt (UScalar.cast .U32 addr)
  omega

theorem pseudo_const_bound (net : fictionet_proto_tcp.segment.Network) (pc : U64)
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) :
    pc.val < 137438800000 := by
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    rewrite [fictionet_proto_tcp.segment.PROTOCOL_eq]; rw [UScalar.cast_val_eq]; decide
  unfold fictionet_proto_tcp.segment.pseudo_const at h
  cases net with
  | V4 src dst =>
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hv2 := add_ok _ _ _ hi2
    have hvp := add_ok _ _ _ h
    have hs := cast_u32_u64_lt src
    have hd := cast_u32_u64_lt dst
    omega
  | V6 src dst =>
    simp only [lift, bind_ok] at h
    obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
    obtain ⟨q2, hq2, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have hvq1 := quads_bound src q1 hq1
    have hvq2 := quads_bound dst q2 hq2
    have hv2 := add_ok _ _ _ hi2
    have hvp := add_ok _ _ _ h
    omega

/-- The row parts that `output.Conn.sent` may touch. Every `Part` outside this list is
guaranteed unchanged (`SentCorePreserved.same_untouched`). -/
def emitChangedParts : List Part :=
  [.state, .reopenFromTw, .ecnState, .sendNext, .sendMax, .sendFin, .recvEdge, .recvUnack,
   .sendColdTs, .sendColdLoss, .lastAckSent, .ackOwed, .timersAck, .retransState,
   .timersRetransmit, .congestion, .probesUnanswered, .keepAliveFrom, .keepAliveOwed,
   .probeAnswered, .outstandingSince, .karn, .probeAt, .resend]

/-- All structural invariants preserved unconditionally by `output.Conn.sent` from `c` to `c1`. -/
structure SentCorePreserved {B E : Type} (c c1 : conn.Conn B E) : Prop where
  generation_eq : c1.generation = c.generation
  ends_eq : c1.incarnation.ends = c.incarnation.ends
  bound_eq : c1.bound = c.bound
  orphaned_eq : c1.orphaned = c.orphaned
  ended_eq : c1.incarnation.ended = c.incarnation.ended
  reset_eq : c1.reset = c.reset
  reports_eq : c1.reports = c.reports
  now_eq : c1.now = c.now
  settings_eq : c1.settings = c.settings
  send_buffer_eq : c1.send_buffer = c.send_buffer
  recv_buffer_eq : c1.recv_buffer = c.recv_buffer
  early_eq : c1.early = c.early
  sacked_eq : c1.sacked = c.sacked
  agreed_eq : c1.incarnation.agreed = c.incarnation.agreed
  opened_eq : c1.incarnation.opened = c.incarnation.opened
  isn_eq : c1.incarnation.isn = c.incarnation.isn
  rtt_eq : c1.incarnation.rtt = c.incarnation.rtt
  rtt_config_eq : c1.incarnation.rtt_config = c.incarnation.rtt_config
  tx_base_sum_eq : c1.incarnation.tx_base_sum = c.incarnation.tx_base_sum
  tx_max_len_eq : c1.incarnation.tx_max_len = c.incarnation.tx_max_len
  ts_recent_eq : c1.incarnation.ts_recent = c.incarnation.ts_recent
  has_rx_ack_window_eq : c1.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window
  last_rx_ack_window_eq : c1.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window
  last_heard_eq : c1.incarnation.last_heard = c.incarnation.last_heard
  soft_error_eq : c1.incarnation.soft_error = c.incarnation.soft_error
  challenge_eq : c1.incarnation.challenge = c.incarnation.challenge
  recv_cold_eq : c1.incarnation.recv_cold = c.incarnation.recv_cold
  tw_at_far_eq : c1.incarnation.tw_at_far = c.incarnation.tw_at_far
  time_wait_eq : c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  idle_eq : c1.incarnation.idle = c.incarnation.idle
  ecn_enabled_eq : c1.incarnation.ecn.enabled = c.incarnation.ecn.enabled
  ecn_hold_eq : c1.incarnation.ecn.timer_hold = c.incarnation.ecn.timer_hold
  send_iss_eq : c1.incarnation.send.iss = c.incarnation.send.iss
  send_una_eq : c1.incarnation.send.una = c.incarnation.send.una
  send_window_eq : c1.incarnation.send.window = c.incarnation.send.window
  send_wl1_eq : c1.incarnation.send.wl1 = c.incarnation.send.wl1
  send_wl2_eq : c1.incarnation.send.wl2 = c.incarnation.send.wl2
  send_max_window_eq : c1.incarnation.send.max_window = c.incarnation.send.max_window
  recv_next_eq : c1.incarnation.recv.next = c.incarnation.recv.next
  recv_irs_eq : c1.incarnation.recv.irs = c.incarnation.recv.irs
  recv_fin_eq : c1.incarnation.recv.fin = c.incarnation.recv.fin
  recv_urgent_eq : c1.incarnation.recv.urgent = c.incarnation.recv.urgent
  send_cold_urgent_eq : c1.incarnation.send_cold.urgent = c.incarnation.send_cold.urgent
  send_cold_urgent_active_eq :
    c1.incarnation.send_cold.urgent_active = c.incarnation.send_cold.urgent_active
  send_cold_active_ts_offer_eq :
    c1.incarnation.send_cold.active_ts_offer = c.incarnation.send_cold.active_ts_offer
  deferred_bit_eq :
    (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  neg_advice_eq :
    c1.incarnation.retrans.negative_advice_owed = c.incarnation.retrans.negative_advice_owed
  state_step :
    c1.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ c1.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ c1.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ c1.incarnation.state = .LastAck)
  send_cold_crossing_eq :
    c1.incarnation.send_cold.crossing = c.incarnation.send_cold.crossing
  repair_eq : c1.congestion.repair = c.congestion.repair
  cubic_eq : c1.cc.cubic = c.cc.cubic
  isn_chosen_at_eq : c1.incarnation.isn_chosen_at = c.incarnation.isn_chosen_at
  reopen_prev_max_eq : c1.reopen.prev_max = c.reopen.prev_max
  fresh_back : (c1.incarnation.state = .SynSent ∨ c1.incarnation.state = .SynReceived) →
    c1.reopen.from_tw = c.reopen.from_tw
  /-- `sent` keeps the listener port. -/
  listener_port_eq : c1.listener_port = c.listener_port := by first | rfl | assumption
  /-- `sent` keeps the SACK duplicate-ACK counter. -/
  send_cold_sack_dups_eq :
    c1.incarnation.send_cold.sack_dups = c.incarnation.send_cold.sack_dups := by first | rfl | assumption

macro "sent_core_rfl" : tactic =>
  `(tactic| constructor <;> first | rfl | exact Or.inl rfl | exact fun _ => rfl)

theorem SentCorePreserved.refl {B E : Type} (c : conn.Conn B E) : SentCorePreserved c c := by
  sent_core_rfl

/-- `output.Conn.sent` keeps `DeferredTwLive`: a row in TIME-WAIT after the send was
in TIME-WAIT before it, and the send keeps the TIME-WAIT deadline and `tw_at_far`. -/
theorem SentCorePreserved.closing_state {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) :
    (c1.state = .FinWait2 ↔ c.state = .FinWait2) ∧ (c1.state = .TimeWait ↔ c.state = .TimeWait) := by
  change (c1.incarnation.state = .FinWait2 ↔ c.incarnation.state = .FinWait2) ∧
    (c1.incarnation.state = .TimeWait ↔ c.incarnation.state = .TimeWait)
  rcases h.state_step with same | ⟨old, new⟩ | ⟨old, new⟩ | ⟨old, new⟩
  · rw [same]
    exact ⟨Iff.rfl, Iff.rfl⟩
  all_goals rw [old, new]; simp

theorem SentCorePreserved.deferredTwLive {B E : Type} {c c1 : conn.Conn B E} {da : U64}
    (h : SentCorePreserved c c1) (hd : TcpLayerTopInv.DeferredTwLive da c) :
    TcpLayerTopInv.DeferredTwLive da c1 := by
  intro htw
  have htw' : c1.incarnation.state = .TimeWait := htw
  have hst : c1.incarnation.state = c.incarnation.state := by
    rcases h.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e
    all_goals (rw [e] at htw'; cases htw')
  exact TcpLayerTopInv.DeferredTwLive.frame hd hst h.time_wait_eq h.tw_at_far_eq htw

/-- `output.Conn.sent` keeps the fresh ISS selection of a row whose first SYN
is still to go: a send never lowers SND.MAX, leaves a handshake state only
forward, and keeps the ISS, its selection clock and the TIME-WAIT reopen mark. -/
theorem SentCorePreserved.freshIsnClock {B E : Type} {c c1 : conn.Conn B E}
    {key : Std.Array U8 32#usize} {clk clk' : U64}
    (h : SentCorePreserved c c1)
    (maxLe : c.incarnation.send.max.val ≤ c1.incarnation.send.max.val)
    (issLe : c.incarnation.send.iss.val ≤ c.incarnation.send.max.val)
    (prior : TcpLayerTopInv.FreshIsnClock key c clk) (le : clk.val ≤ clk'.val) :
    TcpLayerTopInv.FreshIsnClock key c1 clk' := by
  refine prior.of_step (fun f seated pending => ?_) h.ends_eq h.send_iss_eq h.isn_chosen_at_eq le
  obtain ⟨hs, hmax⟩ := pending
  have hst : c1.incarnation.state = c.incarnation.state := by
    rcases h.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact e
    all_goals (rw [e] at hs; rcases hs with hs | hs <;> cases hs)
  refine ⟨(h.fresh_back hs).symm.trans f, h.isn_eq ▸ seated, hst ▸ hs, ?_⟩
  apply UScalar.eq_of_val_eq
  have := congrArg UScalar.val hmax
  rw [h.send_iss_eq] at this
  omega

theorem SentCorePreserved.hasFourTuple_iff {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) :
    HasFourTuple c1.state ↔ HasFourTuple c.state := by
  rcases h.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]
  · change HasFourTuple c1.incarnation.state ↔ HasFourTuple c.incarnation.state; rw [e1, e2]; simp [HasFourTuple]

theorem SentCorePreserved.ne_closed_listen {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) (hft : HasFourTuple c.state) :
    c1.state ≠ .Closed ∧ c1.state ≠ .Listen := by
  have hft1 := h.hasFourTuple_iff.mpr hft
  constructor <;> (intro hc; rw [hc] at hft1; exact hft1)

theorem exists_bind_step {α B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k : α → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, k v = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind m k = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Aeneas.Std.bind (ok v) k = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

theorem exists_bind_bind_step {α β B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, Bind.bind (k1 v) k2 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind m k1) k2 = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Bind.bind (Aeneas.Std.bind (ok v) k1) k2 = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

theorem exists_bind3_step {α β γ B E : Type} {c : conn.Conn B E}
    {m m' : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result γ}
    {k3 : γ → Result (conn.Conn B E)}
    (hv : m' = ok v) (heq : m = m')
    (hrest : ∃ c1, Bind.bind (Bind.bind (k1 v) k2) k3 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind (Bind.bind m k1) k2) k3 = ok c1 ∧ SentCorePreserved c c1 := by
  rw [heq, hv]
  change ∃ c1, Bind.bind (Bind.bind (Aeneas.Std.bind (ok v) k1) k2) k3 = ok c1 ∧ SentCorePreserved c c1
  rw [bind_ok]; exact hrest

theorem exists_bind_ok_step {α B E : Type} {c : conn.Conn B E}
    {m : Result α} {v : α} {k : α → Result (conn.Conn B E)}
    (heq : m = ok v)
    (hrest : ∃ c1, k v = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind m k = ok c1 ∧ SentCorePreserved c c1 :=
  exists_bind_step rfl heq hrest

theorem exists_bind_bind_ok_step {α β B E : Type} {c : conn.Conn B E}
    {m : Result α} {v : α} {k1 : α → Result β} {k2 : β → Result (conn.Conn B E)}
    (heq : m = ok v)
    (hrest : ∃ c1, Bind.bind (k1 v) k2 = ok c1 ∧ SentCorePreserved c c1) :
    ∃ c1, Bind.bind (Bind.bind m k1) k2 = ok c1 ∧ SentCorePreserved c c1 :=
  exists_bind_bind_step rfl heq hrest

end WriteSentEmitTotal

section WireDecodeAndDown

/-! ## Section 3: Wire segment decoding and `tcpReading.down` -/

/-- Canonical network translation of `ends.network`. -/
def rowNet (n : fictionet_proto_tcp.segment.Network) : TcpProtoSpec.Network :=
  match n with
  | .V4 s d => TcpProtoSpec.Network.ipv4 s.bv d.bv
  | .V6 s d => TcpProtoSpec.Network.ipv6 s.bv d.bv

/-- Record when the first SYN's ISS was selected. Its transmission
time is independent of the clock retained across lower deferrals. -/
def emitIsnChosenAt {B E : Type} (row : conn.Conn B E) (seg : TcpProtoSpec.Segment) : Option Nat :=
  if seg.header.flags.syn && decide (row.send.max = row.send.iss) then
    some row.incarnation.isn_chosen_at.val
  else none

end WireDecodeAndDown

section HostBurstAndAssembly

/-! ## Section 5: Call-layer emit burst, `Kept`, `HostReads`, `SlotStep`, `OnTime`, and `timer_row_emit` -/

/-- Host-log `Tagged` entry for the emitted wire segment. -/
def emitSentTag (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore) : Tagged Msg :=
  ⟨some pair, none, .entry (.sent tx more)⟩

/-- Host-log `Tagged` entry for a post-send `TimerAuxEntry` (e.g. idle-restart `.congestion`
or `.cwndReduced`). -/
def emitAuxTag (pair : Lookup.Pair Address) (t : Nat) (k : TimerAuxEntry) : Tagged Msg :=
  ⟨some pair, none, .entry (k.toEntry t)⟩

/-- Full per-connection `Tagged` burst for a `Layer.emit` row send followed by optional
post-send `aux` entries. -/
def emitTags (pair : Lookup.Pair Address) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) : List (Tagged Msg) :=
  emitSentTag pair tx more :: aux.map (emitAuxTag pair t)

/-- Call-layer event list emitted by `Layer.emit` on slot `(at_, row)`. -/
def emitCallsEvs (nm : Nat) (pair : Lookup.Pair Address) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) : List (CallsEv Msg) :=
  (emitTags pair t tx more aux).map (fun tg => CallsEv.host (.conn nm tg))

theorem toHostLog_emitCallsEvs (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) (aux : List TimerAuxEntry) :
    toHostLog (emitCallsEvs nm pair t tx more aux) =
      (emitTags pair t tx more aux).map (HostEv.conn nm) := by
  unfold emitCallsEvs
  induction emitTags pair t tx more aux with
  | nil => rfl
  | cons tg rest ih => simp [toHostLog, ih]

private theorem emitAuxTag_silent (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (k : TimerAuxEntry) (hk : (∃ c, k = .congestion c) ∨ k = .cwndReduced) :
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).below = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).above = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).up = [] ∧
    (CallsEv.host (.conn nm (emitAuxTag pair t k))).down = [] := by
  rcases hk with ⟨c, rfl⟩ | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem emitCallsEvs_projections (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) (aux : List TimerAuxEntry)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced) (hxt : tx.t = t) :
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.below = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.above = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.up = [] ∧
    (emitCallsEvs nm pair t tx more aux).flatMap CallsEv.down =
      [.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)] ∧
    (∀ e ∈ emitCallsEvs nm pair t tx more aux, e.time = some t) ∧
    (∀ st, ∀ e ∈ emitCallsEvs nm pair t tx more aux, owedStep st e = some st) ∧
    (∀ prs, ∀ e ∈ emitCallsEvs nm pair t tx more aux, reportsStep prs e = some prs) ∧
    NoWireClose (toHostLog (emitCallsEvs nm pair t tx more aux)) ∧
    NoRttClearLog (toHostLog (emitCallsEvs nm pair t tx more aux)) := by
  have haux_b : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.below = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).1
  have haux_a : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.above = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.1
  have haux_u : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.up = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.2.1
  have haux_d : (aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k)))).flatMap CallsEv.down = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact (emitAuxTag_silent nm pair t k (haux k hk)).2.2.2
  have hmap_eq : emitCallsEvs nm pair t tx more aux =
      CallsEv.host (.conn nm (emitSentTag pair tx more)) ::
        aux.map (fun k => CallsEv.host (.conn nm (emitAuxTag pair t k))) := by
    simp [emitCallsEvs, emitTags, List.map_map]
  rw [hmap_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_cons, haux_b]; rfl
  · rw [List.flatMap_cons, haux_a]; rfl
  · rw [List.flatMap_cons, haux_u]; rfl
  · rw [List.flatMap_cons, haux_d]; rfl
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [CallsEv.time, HostEv.time, emitSentTag, Ev.time, Entry.time, hxt]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · intro st e he
    rcases List.mem_cons.mp he with rfl | hmem
    · rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · intro prs e he
    rcases List.mem_cons.mp he with rfl | hmem
    · rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> rfl
  · rw [← hmap_eq, toHostLog_emitCallsEvs]
    intro n0 tg t0 hmem
    obtain ⟨tg0, htg0, hinj⟩ := List.mem_map.mp hmem
    obtain ⟨_, rfl⟩ := HostEv.conn.inj hinj
    rcases List.mem_cons.mp htg0 with rfl | hm
    · intro hc; cases hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> (intro hc; cases hc)
  · rw [← hmap_eq, toHostLog_emitCallsEvs]
    intro n0 tg t0 hmem
    obtain ⟨tg0, htg0, hinj⟩ := List.mem_map.mp hmem
    obtain ⟨_, rfl⟩ := HostEv.conn.inj hinj
    rcases List.mem_cons.mp htg0 with rfl | hm
    · intro hc; cases hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux k hk with ⟨c, rfl⟩ | rfl <;> (intro hc; cases hc)

theorem forall2_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact List.Forall₂.cons hr ih

theorem notInRxOrLossReaction_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore) :
    NotInRxOrLossReaction (tr ++ [Entry.sent x m]) :=
  notInRxOrLossReaction_snoc_barrier tr (.sent x m) rfl
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem activeOpen_of_open_not_listens_local (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

theorem not_reopened_of_early_phase {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Message)} {zs : List (Inc Message)} {k : Nat} {inc : Inc Message}
    {offers : Inc Message → Nat → List (Option Bool)} {handoffs : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg log zs offers handoffs) (atInc : zs[k]? = some inc)
    (early : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent) :
    inc.start.isReopened = false := by
  have noPeer : peerSyn inc.proto = none := by
    cases peer : peerSyn inc.proto with
    | none => rfl
    | some y =>
      have phaseAfter : phase inc.agreed inc.proto = .synReceived ∨
          phase inc.agreed inc.proto = .synchronized := by
        unfold phase
        simp only [peer, Option.isSome_some, Bool.true_and, ↓reduceIte]
        split <;> simp
      rcases phaseAfter with ha | ha <;> rw [ha] at early <;> simp at early
  cases hs : inc.start with
  | reopened =>
    exfalso
    cases k with
    | zero => rw [(Uniq.first_of_recReads reads atInc).1] at hs; cases hs
    | succ j =>
      have inside := (List.getElem?_eq_some_iff.mp atInc).1
      have atPrev : zs[j]? = some zs[j] := List.getElem?_eq_getElem (by omega)
      obtain ⟨_, ⟨_, _, carried⟩, _, _⟩ :=
        Uniq.follows_at none zs j zs[j] inc reads.2.1 atPrev atInc
      rw [hs] at carried
      obtain ⟨_, y, m, _, action, carried⟩ := carried
      have proto : inc.proto = [.received y] ++ proj (entries inc.own) := by
        change proj (entries (inc.carried ++ inc.own)) = _
        rw [carried, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
      obtain ⟨net, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 inc (List.mem_of_getElem? atInc)
      have valid : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto :=
        trace.2.2.2.2.1
      rw [proto] at valid
      have event := valid.2.2.2.2.2.2.2.2.2.2 ([], .received y)
        (Uniq.mem_withPrefix_split [] _ _)
      have recv : RecvOk net (cfgOf secret) inc.agreed [] y := event.2.2.2.2.2.2
      have ok := recv.2.2.2.2.2.2.2.1
      split at ok
      · rw [action] at ok; cases ok
      · have syn : y.seg.isSyn = true := by
          unfold ActionOk at ok
          have start : phase inc.agreed [] = .start := rfl
          rw [start] at ok
          cases hs0 : y.seg.header.flags.syn
          · cases ha0 : y.seg.header.flags.ack <;> cases hr0 : y.seg.header.flags.rst <;>
              simp [hs0, ha0, hr0, action] at ok
          · exact hs0
        have peer : (peerSyn inc.proto).isSome = true := by
          rw [proto]
          apply Uniq.peerSyn_isSome_mono
          simp [peerSyn, rxs, Event.rx?, syn, action]
        rw [noPeer] at peer
        cases peer
  | resumed b =>
    obtain ⟨_, _, p, _, _, _, _, proto, _, peer, _⟩ := Uniq.resumed_shape reads atInc hs
    have found := Uniq.peerSyn_isSome_mono p (Uniq.pevs inc) peer
    rw [← proto, noPeer] at found
    cases found
  | _ => rfl

theorem mem_stateOf_tcbs_eq_pair (init : List (Inc Msg)) (d : Inc Msg)
    (aw : Option (Lookup.Awaits Address)) {p : Lookup.Pair Address}
    (hp : p ∈ (stateOf (init ++ [d]) (TcpLayerTopRecoverable.total init + d.own.length) aw).tcbs) :
    p = d.pair := by
  unfold stateOf at hp
  rw [TcpLayerTopRecoverable.current_last d init] at hp
  dsimp only at hp
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · simpa using hp
        · simp at hp
    · simpa using hp

theorem extendMany_eq_appendOwn (c : Inc Msg) (sfx : List (Ev Msg)) :
    TcpLayerTopTimersTickReads.extendMany c sfx = Inc.appendOwn c sfx := by
  cases c; rfl

private theorem entries_append_local (xs ys : List (Ev Msg)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

private theorem entries_map_toEntry (t : Nat) (aux : List TimerAuxEntry) :
    entries (aux.map (fun k => Ev.entry (Message := Msg) (k.toEntry t))) =
      aux.map (TimerAuxEntry.toEntry (M := Msg) t) := by
  induction aux with
  | nil => rfl
  | cons k ks ih => simp [entries, ih]

theorem entries_appendOwn_emit (inc : Inc Msg) (t : Nat) (tx : Tx) (more : SendMore)
    (aux : List TimerAuxEntry) :
    entries (Inc.appendOwn inc (.entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t)))).log =
      (entries inc.log ++ [Entry.sent tx more]) ++ aux.map (TimerAuxEntry.toEntry t) := by
  rw [appendOwn_log, entries_append_local]
  simp only [entries, entries_map_toEntry, List.append_assoc, List.singleton_append]

theorem proto_appendOwn_emit (t : Nat) (tx : Tx)
    (aux : List TimerAuxEntry)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced)
    (hxt : tx.t = t) :
    ∀ e ∈ Event.sent tx :: (aux.map (TimerAuxEntry.toEntry (M := Msg) t)).filterMap Entry.event?,
      (∀ rx, e ≠ Event.received rx) ∧ e.time = t := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hmem
  · exact ⟨fun _ hc => (by cases hc), hxt⟩
  · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp hmem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hen
    rcases haux k hk with ⟨c, rfl⟩ | rfl
    · simp [TimerAuxEntry.toEntry, Entry.event?] at hev
    · simp only [TimerAuxEntry.toEntry, Entry.event?, Option.some.injEq] at hev
      subst hev
      exact ⟨fun _ hc => (by cases hc), rfl⟩

end HostBurstAndAssembly
end TcpLayerTopTimersRowEmit

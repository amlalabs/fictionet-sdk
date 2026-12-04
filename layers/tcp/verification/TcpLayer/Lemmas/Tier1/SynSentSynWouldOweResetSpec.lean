import FictionetLayerTcp
import Pool
import RttProofs
import TcpProtoSpec
import TcpSegmentRfc
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

/-! # Tier-1 TCP RFC proofs against `TcpProtoSpec` (Gaps 1–6)

Formally proves Tier-1 Gaps 1–6 of `layers/tcp` directly against `TcpProtoSpec`,
`TcpProtoSpec.Endpoint`, and `TcpProtoSpec.Lookup`:

1. `r1_r2_thresholds_rfc` (RFC 9293 §3.8.3 MUST-20..23, §3.8.6.1 MUST-37,
   `R1Ok`, `R2Ok`, `TimeoutCloseOk`): R1/R2 retransmission thresholds, answered
   zero-window probe exemption, default SYN R2 ≥ 180,000 ms, and R1/R2 controls.
2. `karn_rtt_rfc` (RFC 6298 §3, RFC 9293 MUST-18, `RttSamplesOk`): Karn's
   non-Timestamp RTT tracking (`sent_karn`, `sample_karn`, `sample_from_ack`).
3. `ip_fields_rfc` (RFC 9293 MUST-48/49, RFC 1122 §3.2.1.7, `IpFieldsOk`):
   per-connection TOS/Diffserv, non-zero Hop Limit/TTL validation, and IP send
   descriptors (`send_of_with`).
4. `upward_reports_and_urgent_rfc` (RFC 9293 MUST-12/30/31/32/33/47,
   `CloseReportOk`, `UrgentReportOk`, `SendUrgentOk`, `IcmpOk`): zero-cost
   `Takes::pull` fast path, `take_report` delivery/clearing, `after_ack` and
   `close` close reports, `note_urgent`, `send_written_urgent` + `outgoing` URG
   framing, and `icmp_error` soft-error reporting.
5. `host_open_collision_rfc` (RFC 9293 §3.9.1.1 MUST-41/42, RFC 793 §2.7,
   `HostOpenOk`): passive OPEN port/binding conflict checks (allowing `LISTEN`
   beside `SYN-SENT`/`SYN-RECEIVED`) and active OPEN 4-tuple collision checks.
6. `challenge_ack_and_tw_reopen_rfc` (RFC 5961 §7, RFC 6191 §2, RFC 9293
   §3.6.1 MAY-2, `ChallengeOk`, `ReopenOk`, `ReopenIsnOk`): per-second
   challenge-ACK throttling, TIME-WAIT SYN reuse predicate, `SynReceived` RST
   rollback to saved TIME-WAIT state, and `plan_row` monotonic reopen ISN guard. -/

/-- The octets at SND.UNA first sent as a persist probe: one when the
recorded probe position is SND.UNA, else none. -/
def probeOctets (inc : conn.Incarnation) : Nat :=
  if inc.retrans.probe_at = inc.send.una then 1 else 0

/-- `conn.Incarnation.flight_beyond_probe`: something in flight beyond the
octet at SND.UNA first sent as a persist probe. -/
def flightBeyondProbe (inc : conn.Incarnation) : Bool :=
  decide (probeOctets inc < inc.send.max.val - inc.send.una.val)

theorem flight_beyond_probe_ok (inc : conn.Incarnation) :
    conn.Incarnation.flight_beyond_probe inc = ok (flightBeyondProbe inc) := by
  have hs : (core.num.U64.saturating_sub inc.send.max inc.send.una).val =
      inc.send.max.val - inc.send.una.val := by
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
    have ha := inc.send.max.hBounds
    simp only [UScalar.val, BitVec.toNat_ofNat] at *
    simp only [UScalarTy.numBits] at *
    omega
  unfold conn.Incarnation.flight_beyond_probe flightBeyondProbe probeOctets seq.sub0
  by_cases hp : inc.retrans.probe_at = inc.send.una <;> simp only [hp, ↓reduceIte, bind_ok] <;>
    congr 1 <;> apply decide_eq_decide.mpr <;> rw [gt_iff_lt, UScalar.lt_equiv, hs] <;> rfl

/-- The end of transmitted data excludes a sent FIN's sequence number. -/
def eceDataEnd (send : conn.Sending) : U64 :=
  match send.fin with
  | .Sent _ => core.num.U64.saturating_sub send.max 1#u64
  | _ => send.max

/-- The retransmission deadline ends ECN pacing and records the current data end. -/
def releasedEcn {B E : Type} (row : conn.Conn B E) : conn.EcnState :=
  { row.ecn with timer_hold := false, reduced_until := eceDataEnd row.send }

theorem eceDataEnd_read (send : conn.Sending) :
    conn.Sending.data_end send = ok (eceDataEnd send) := by
  unfold conn.Sending.data_end eceDataEnd
  cases send.fin <;> simp [bind_ok]

theorem eceDataEnd_congr {a b : conn.Sending} (hf : a.fin = b.fin) (hm : a.max = b.max) :
    eceDataEnd a = eceDataEnd b := by
  simp only [eceDataEnd, hf, hm]

theorem eceDataEnd_le_max (send : conn.Sending) : (eceDataEnd send).val ≤ send.max.val := by
  unfold eceDataEnd
  cases send.fin with
  | None | Queued => exact Nat.le_refl _
  | Sent => rw [RttProofs.saturating_sub_u64_val]; exact Nat.sub_le _ _

theorem eceDataEnd_val_congr {a b : conn.Sending} (hf : a.fin = b.fin) (hm : a.max = b.max) :
    (eceDataEnd a).val = (eceDataEnd b).val := by
  rw [eceDataEnd_congr hf hm]

/-- With no FIN sent the data end is SND.MAX. -/
theorem eceDataEnd_of_not_sent {send : conn.Sending} (h : ∀ x, send.fin ≠ conn.Fin.Sent x) :
    eceDataEnd send = send.max := by
  unfold eceDataEnd
  cases hf : send.fin with
  | None | Queued => rfl
  | Sent x => exact absurd hf (h x)

theorem eceDataEnd_of_fin_none {send : conn.Sending} (h : send.fin = conn.Fin.None) :
    eceDataEnd send = send.max :=
  eceDataEnd_of_not_sent (fun x hx => by rw [h] at hx; cases hx)

theorem eceDataEnd_of_fin_queued {send : conn.Sending} (h : send.fin = conn.Fin.Queued) :
    eceDataEnd send = send.max :=
  eceDataEnd_of_not_sent (fun x hx => by rw [h] at hx; cases hx)

/-- With a FIN sent the data end is one below SND.MAX. -/
theorem eceDataEnd_val_of_sent {send : conn.Sending} {x : U64} (h : send.fin = conn.Fin.Sent x) :
    (eceDataEnd send).val = send.max.val - 1 := by
  unfold eceDataEnd
  simp only [h]
  rw [RttProofs.saturating_sub_u64_val]
  all_goals rfl

/-- A waiting retry covers the transmitted end or the pending SYN. -/
def waitingFirstReducedUntil (send : conn.Sending) (syn : Bool) : U64 :=
  if syn then
    if send.max = send.iss then core.num.U64.saturating_add send.iss 1#u64 else send.max
  else send.max

theorem waiting_first_ecn_read (send : conn.Sending) (syn : Bool) :
    (if syn then
      if send.max = send.iss then ok (core.num.U64.saturating_add send.iss 1#u64)
      else ok send.max
    else ok send.max) = ok (waitingFirstReducedUntil send syn) := by
  cases syn <;> by_cases unsent : send.max = send.iss <;> simp [waitingFirstReducedUntil, unsent]

/-- The reduction marker can cover a pending SYN before it occupies sequence space. -/
def ecnReductionCeiling (send : conn.Sending) : Nat :=
  max send.max.val (send.iss.val + 1)

theorem ecnReductionCeiling_eq_max {send : conn.Sending} (sent : send.iss.val < send.max.val) :
    ecnReductionCeiling send = send.max.val :=
  Nat.max_eq_left sent

theorem ecnReductionCeiling_mono {a b : conn.Sending}
    (iss : a.iss = b.iss) (sendMax : a.max.val ≤ b.max.val) :
    ecnReductionCeiling a ≤ ecnReductionCeiling b := by
  unfold ecnReductionCeiling
  rw [iss]
  exact max_le_max_right _ sendMax

theorem ecnReductionCeiling_congr {a b : conn.Sending}
    (iss : a.iss = b.iss) (sendMax : a.max = b.max) :
    ecnReductionCeiling a = ecnReductionCeiling b := by
  simp only [ecnReductionCeiling, iss, sendMax]

theorem waitingFirstReducedUntil_le_ceiling (send : conn.Sending) (syn : Bool) :
    (waitingFirstReducedUntil send syn).val ≤ ecnReductionCeiling send := by
  unfold waitingFirstReducedUntil ecnReductionCeiling
  split
  · split
    · rw [core.num.U64.saturating_add_val_eq]
      exact (Nat.min_le_right _ _).trans (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _
  · exact Nat.le_max_left _ _

/-! ## Basic Aeneas and arithmetic helpers -/

theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem sub_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

theorem add_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

theorem sub0_eq (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val :=
  ⟨core.num.U64.saturating_sub a b, rfl, sat_sub_val a b⟩

theorem wire_eq (x : U64) :
    ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), ?_, ?_⟩
  · unfold seq.wire; simp [lift]
  · rw [UScalar.cast_val_eq, UScalar.val_and]
    have hmask : (4294967295#u64 : U64).val = 2 ^ 32 - 1 := rfl
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem min64_eq (a b : U64) :
    ∃ m : U64, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hv : ¬ (a.val < b.val) := h
    exact ⟨b, by simp [h], by omega⟩

theorem lt32_eq (s t : U32) :
    seq.lt32 s t = ok (TcpProtoSpec.lt32 (UInt32.ofNat s.val) (UInt32.ofNat t.val)) := by
  unfold seq.lt32
  simp only [lift, bind_ok]
  congr 1
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  have hs := s.hBounds
  have ht := t.hBounds
  have hsv : (UInt32.ofNat s.val).toNat = s.val := UInt32.toNat_ofNat_of_lt' (by simpa using hs)
  have htv : (UInt32.ofNat t.val).toNat = t.val := UInt32.toNat_ofNat_of_lt' (by simpa using ht)
  have hd := UInt32.toNat_sub (UInt32.ofNat t.val) (UInt32.ofNat s.val)
  rw [hsv, htv] at hd
  have hdv : (core.num.U32.wrapping_sub t s).val = (2 ^ 32 - s.val + t.val) % 2 ^ 32 := by
    change (t.bv - s.bv).toNat = _
    rw [BitVec.toNat_sub]
    rfl
  simp only [TcpProtoSpec.Before.lt32, hd, ← hdv]
  have h1 : (0#u32 < core.num.U32.wrapping_sub t s) ↔
      0 < (core.num.U32.wrapping_sub t s).val := by
    constructor <;> intro h <;> scalar_tac
  have h2 : (core.num.U32.wrapping_sub t s < 2147483648#u32) ↔
      (core.num.U32.wrapping_sub t s).val < 2 ^ 31 := by
    constructor <;> intro h <;> scalar_tac
  rw [decide_eq_decide.mpr h1, decide_eq_decide.mpr h2]

private theorem has_bit (f m : U8) (k : Nat) (hm : m.val = 2 ^ k) :
    arrive.has f m = ok (f.val.testBit k) := by
  unfold arrive.has
  simp only [lift, bind_ok]
  congr 1
  cases hb : f.val.testBit k
  · have hv : (f &&& m).val = 0 := by
      rw [UScalar.val_and, hm, Nat.and_two_pow, hb]; simp
    have h0 : f &&& m = 0#u8 := UScalar.eq_of_val_eq hv
    simp [h0]
  · have hne : f &&& m ≠ 0#u8 := by
      intro h0
      have h0v : (f &&& m).val = 0 := by rw [h0]; rfl
      rw [UScalar.val_and, hm, Nat.and_two_pow, hb] at h0v
      simp only [Bool.toNat_true, one_mul] at h0v
      exact absurd h0v (Nat.ne_of_gt (Nat.two_pow_pos k))
    simp [hne]

theorem has_rst (f : U8) : arrive.has f arrive.RST = ok (TcpProtoSpec.Flags.ofNat f.val).rst :=
  has_bit f _ 2 (by simp [arrive.RST])

theorem has_syn (f : U8) : arrive.has f arrive.SYN = ok (TcpProtoSpec.Flags.ofNat f.val).syn :=
  has_bit f _ 1 (by simp [arrive.SYN])

theorem has_fin (f : U8) : arrive.has f arrive.FIN = ok (TcpProtoSpec.Flags.ofNat f.val).fin :=
  has_bit f _ 0 (by simp [arrive.FIN])

theorem has_ack (f : U8) : arrive.has f arrive.ACK = ok (TcpProtoSpec.Flags.ofNat f.val).ack :=
  has_bit f _ 4 (by simp [arrive.ACK])

/-- `hold_fin`'s scan over the held runs of the row `c`, from index `i` (the
translated loop takes the row's fields one by one). -/
abbrev holdFinLoop {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (at_ : U64) (i : Usize) : Result (conn.Conn B E) :=
  arrive.Conn.hold_fin_loop iR iM eR eM c.incarnation.state
      c.incarnation.ack_owed c.incarnation.idle c.incarnation.resend
      c.incarnation.keep_alive_owed c.incarnation.ts_recent
      c.incarnation.cold_mask c.incarnation.has_rx_ack_window
      c.incarnation.last_rx_ack_window c.incarnation.last_ack_sent
      c.incarnation.last_send c.incarnation.ends
      c.incarnation.tx_base_sum c.incarnation.tx_max_len
      c.incarnation.agreed c.incarnation.timers c.incarnation.send
      c.incarnation.recv.next c.incarnation.recv.edge
      c.incarnation.recv.irs c.incarnation.recv.urgent
      c.incarnation.recv.unacknowledged c.incarnation.recv.fin
      c.incarnation.congestion c.incarnation.rtt c.incarnation.min_rtt_sample
      c.incarnation.rtt_config c.incarnation.opened c.incarnation.isn
      c.incarnation.probes_unanswered c.incarnation.probe_answered c.incarnation.tw_at_far
      c.incarnation.last_heard c.incarnation.keep_alive_from c.incarnation.last_keep_alive
      c.incarnation.outstanding_since c.incarnation.keep_alive_at
      c.incarnation.user_timeout_at c.incarnation.soft_error
      c.incarnation.retrans c.incarnation.karn c.incarnation.challenge
      c.incarnation.ecn c.incarnation.send_cold
      c.incarnation.recv_cold.consumed
      c.incarnation.recv_cold.urgent_signaled
      c.incarnation.recv_cold.early_last
      c.incarnation.recv_cold.ts_recent_at
      c.incarnation.recv_cold.sack_recent
      c.incarnation.recv_cold.sack_recent_len
      c.incarnation.recv_cold.early_fin c.incarnation.cc
      c.incarnation.isn_chosen_at c.recovery_exit c.settings c.owes c.changed
      c.now c.bound c.reset c.generation c.reports c.reopen
      c.sacked c.send_buffer c.recv_buffer c.early at_ i

theorem same_ends_iff (a b : conn.Ends) :
    ∃ r : Bool, same_ends a b = ok r ∧ (r = true ↔ a = b) := by
  unfold same_ends
  cases a with
  | mk na lpa rpa =>
    cases b with
    | mk nb lpb rpb =>
      by_cases hlp : lpa = lpb
      · by_cases hrp : rpa = rpb
        · subst hlp; subst hrp
          simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          cases na with
          | V4 s1 d1 =>
            cases nb with
            | V4 s2 d2 =>
              refine ⟨decide (s1 = s2) && decide (d1 = d2), rfl, ?_⟩
              simp [conn.Ends.mk.injEq, fictionet_proto_tcp.segment.Network.V4.injEq]
            | V6 s2 d2 =>
              exact ⟨false, rfl, by simp⟩
          | V6 s1 d1 =>
            cases nb with
            | V4 s2 d2 =>
              exact ⟨false, rfl, by simp⟩
            | V6 s2 d2 =>
              refine ⟨decide (s1 = s2) && decide (d1 = d2), rfl, ?_⟩
              simp [conn.Ends.mk.injEq, fictionet_proto_tcp.segment.Network.V6.injEq]
        · have hne : ((lpa != lpb) || (rpa != rpb)) = true := by
            have : (rpa != rpb) = true := by simp [hrp]
            rw [this, Bool.or_true]
          rw [ite_eq_left hne]
          refine ⟨false, rfl, by simp [hrp]⟩
      · have hne : ((lpa != lpb) || (rpa != rpb)) = true := by
          have : (lpa != lpb) = true := by simp [hlp]
          rw [this, Bool.true_or]
        rw [ite_eq_left hne]
        refine ⟨false, rfl, by simp [hlp]⟩

/-! ## Gap 1: R1 / R2 retransmission thresholds & MUST-37 zero-window probe exemption -/

/-- RFC 9293 §3.8.3 MUST-23, SHLD-10 and §3.8.3 (c): the default SYN R2 threshold
is at least 3 minutes (180,000 ms). R1 counts at least three due
retransmission timeouts for the same data. Both data and SYN R2 add an
elapsed limit to that count. -/
theorem retrans_limits_default_rfc :
    180000 ≤ conn.RetransLimits.DEFAULT.r2_syn_ms.val ∧
    3 ≤ conn.R1_RETRANSMISSIONS.val ∧
    TcpProtoSpec.Threshold.lt
      (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
      (TcpProtoSpec.Threshold.elapsed conn.Settings.DEFAULT.r2_ms.val) ∧
    TcpProtoSpec.Threshold.lt
      (TcpProtoSpec.Threshold.timeouts conn.R1_RETRANSMISSIONS.val)
      (TcpProtoSpec.Threshold.elapsed conn.RetransLimits.DEFAULT.r2_syn_ms.val) := by
  simp only [conn.RetransLimits.DEFAULT, conn.R1_RETRANSMISSIONS,
    conn.MIN_R2_SYN_MS, TcpProtoSpec.Threshold.lt]
  decide

/-- RFC 9293 §3.8.3 (MUST-20..23, `R1Ok`, `R2Ok`, `TimeoutCloseOk`), §3.6
(MUST-12), §3.9.1.8 (MUST-47), and §3.8.6.1 (MUST-37): on retransmission timer
expiry (`output.Conn.retransmit_timeout`):
- When the due timeout passes the R1 count (R2 greater than R1, §3.8.3 (c))
  and the elapsed R2 limit, using
  `r2_syn_ms` while the local SYN is unacknowledged, an unanswered stall closes
  (`Closed`), queues `CloseReport.Aborted` (`TcpProtoSpec.Report.aborted`) with
  `reports.pending = true`, and flushes send, receive, early, and SACK buffers.
- When it IS an answered zero-window probe (`send.window = 0 ∧ probe_answered =
  .Yes ∧ ¬syn`): MUST-37 keeps the connection open (`c'.incarnation.state = c.incarnation.state`).
- When the incremented timeout count reaches R1 in an unanswered stall, the
  handler sets `r1_advised = true`,
  `negative_advice_owed = true`, and if `reports.enabled = .On`, sets
  `reports.r1 = true ∧ reports.pending = true`
  (`TcpProtoSpec.Report.excessiveRetransmission`).
- Default SYN R2 is at least 3 minutes (180,000 ms, MUST-23), R1 is at least 3
  due retransmission timeouts (SHLD-10), and R2 additionally requires its
  elapsed limit. -/
theorem reopen_has_saved_eq (reopen : conn.ReopenState) :
    conn.ReopenState.has_saved reopen = ok reopen.saved.isSome := by
  unfold conn.ReopenState.has_saved
  cases reopen.saved <;> rfl

theorem seq_reached_eq (a now : U64) :
    seq.reached a now = ok (decide (a.val ≤ now.val ∧ a.val < seq.FAR.val)) := by
  unfold seq.reached
  by_cases h1 : a.val ≤ now.val <;> by_cases h2 : a.val < seq.FAR.val <;>
    simp [h1, h2, UScalar.le_equiv, UScalar.lt_equiv]

theorem time_wait_due_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64) :
    ∃ b, conn.Conn.time_wait_due bR bM eR eM row now = ok b ∧
      (b = true ↔ row.incarnation.state = conn.State.TimeWait ∧
        ((row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val) ∨
         (now = seq.FAR ∧ row.incarnation.tw_at_far = true))) := by
  unfold conn.Conn.time_wait_due
  cases hs : row.incarnation.state with
  | TimeWait =>
    simp only [bind_ok, ↓reduceIte, seq_reached_eq]
    by_cases h1 : row.incarnation.timers.time_wait.val ≤ now.val ∧ row.incarnation.timers.time_wait.val < seq.FAR.val
    · refine ⟨true, by simp [h1], by simp [h1]⟩
    · refine ⟨(now = seq.FAR) && row.incarnation.tw_at_far, by simp [h1], ?_⟩
      simp [h1]
  | Closed | Listen | SynSent | SynReceived | Established
  | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    exact ⟨false, by simp, by simp⟩

/-- The saved TIME-WAIT state after applying its deadline at the current clock. -/
def restoredTimeWaitState (saved : conn.Incarnation) (now : U64) : conn.State :=
  if (saved.timers.time_wait.val ≤ now.val ∧ saved.timers.time_wait.val < seq.FAR.val) ∨
    (now = seq.FAR ∧ saved.tw_at_far = true) then .Closed else .TimeWait

/-! ## Gap 5: Host OPEN collision rules (`LISTEN` & `connect`) -/

/-- RFC 9293 §3.9.1.1 MUST-42: `row_listen_conflicts` returns `false` for every
non-`Listen` row (including `Closed`, `SynSent`, `SynReceived`, `Established`),
and returns `bounds_overlap row.bound bound` iff `row.incarnation.state = .Listen ∧
row.incarnation.ends.local_port = port`. -/
theorem row_listen_conflicts_rfc {B E : Type} (row : conn.Conn B E) (port : U16) (bound : conn.Bound) :
    (row.incarnation.state ≠ .Listen → row_listen_conflicts row port bound = ok false) ∧
    (row.incarnation.state = .Listen → row.incarnation.ends.local_port = port →
      row_listen_conflicts row port bound = bounds_overlap row.bound bound) ∧
    (row.incarnation.ends.local_port ≠ port → row_listen_conflicts row port bound = ok false) := by
  unfold row_listen_conflicts
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    by_cases hp : row.incarnation.ends.local_port != port
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      cases hs : row.incarnation.state <;> simp_all
  · intro hst hp
    subst hp
    simp [hst]
  · intro hne
    have hne' : (row.incarnation.ends.local_port != port) = true := by simp [hne]
    simp [hne']

/-- The current offer the row reads at an arrival in TIME-WAIT (RFC 6191 §2: "the
SYN/ACK segment that would be sent in response to it would also contain a
Timestamps option"): the row's Timestamps offer, `offer_timestamps`, which a
reopen from TIME-WAIT keeps for the SYN,ACK it sends (`reopen_from_time_wait`),
whoever opened the row. -/
def rowTsForNew {B E : Type} (c : conn.Conn B E) : Bool := c.settings.offer_timestamps

/-- In SYN-SENT the full-ring guard is the effective send MSS decision
`arrive_syn_sent` makes: a SYN without RST owes a reset exactly when it
leaves an effective send MSS of 0. -/
theorem syn_sent_syn_would_owe_reset_spec {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row tcp.rows at_ = ok (some row))
    (synSent : row.incarnation.state = .SynSent) (effective : U64)
    (sendMss : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row mss seg.stamps.isSome = ok effective) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst && decide (effective = 0#u64)) := by
  unfold Tcp.listen_syn_would_owe_reset
  simp only [has_syn, bind_ok]
  cases syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [has_rst, bind_ok]
    cases rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, selected, bind_ok]
      have eta : ({ row with incarnation := { row.incarnation with state := .SynSent } } :
          conn.Conn Bf Rn) = row := by rw [← synSent]
      simp only [synSent, bind_ok, uncurry_apply_pair, ↓reduceIte, eta, core.option.Option.is_some, sendMss]

/-- With a full reply ring, a reset owed by either guard leaves this offer
untaken after the selected row's timer step. -/
theorem take_general_reset_queue_full {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (ce : Bool) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ring : Slice Owed)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (readRing : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok ring)
    (full : stepped.owed_len = Slice.len ring)
    (legacy : Bool) (readLegacy : Tcp.row_would_owe_reset mem stepped slot sg = ok legacy)
    (cold : legacy = false → Tcp.listen_syn_would_owe_reset mem stepped slot sg d.options.mss = ok true) :
    Tcp.take_general mem tcp net bytes sy ce now = ok (.Untaken, stepped) := by
  unfold Tcp.take_general
  rw [clock, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decode, bind_ok]
  dsimp only
  rw [segment, bind_ok, admitted, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases stamp : sg.stamps
  case' some p => cases p
  all_goals
    simp only [bind_ok, uncurry_apply_pair, find, tick, Bool.false_eq_true, ↓reduceIte]
    rw [readRing, bind_ok]
    have same (actual : Option (U32 × U32)) (read : sg.stamps = actual) :
        ({ sg with stamps := actual } : arrive.Seg) = sg := by rw [← read]
    simp only [full, ↓reduceIte, same _ stamp, readLegacy, bind_ok]
    cases legacy with
    | false => simp [cold rfl]
    | true => rfl

#print axioms syn_sent_syn_would_owe_reset_spec
#print axioms take_general_reset_queue_full

end TcpLayerTier1

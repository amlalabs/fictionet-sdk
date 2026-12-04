import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! # Phase 1 (`Handshake`) per-function `*_spec` lemmas for `tick`, `idle_due`, `retransmit_timeout`

Pure Aeneas `*_spec` lemmas (named projections only, zero `TcpTopRel` dependence) for
`SynSent` and `SynReceived` rows during `Tcp.tick_row_for_take` / `output.Conn.tick`:
* `congestion_timeout_spec` and `congestion_cubic_timeout_spec`
* `idle_due_syn_spec`
* `retransmit_timeout_syn_spec`
* `tick_syn_spec`

`retransmit_timeout` first clears the Limited Transmit mark (`limitedCleared`),
then counts the timeout (`synCount`): R1 is reached at `R1_RETRANSMISSIONS`
retransmissions (`synR1Fire`, the row `synR1Row`), and R2 closes only at a
later timeout, once the count is past R1 and the R2 time has elapsed
(`SynR2Due`). With nothing in flight the timer only backs off. `tick` takes
the ECN hold refresh only with nothing in flight and the hold set.
-/

/-! ## Local arithmetic and `bind` helpers -/

theorem bind_ok_congr {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (Std.bind x f) = r := by
  rw [hx, bind_ok, hf]

def isFast : congestion.Recovery → Bool
  | .Fast => true
  | _ => false

theorem far_val : seq.FAR.val = U64.max := by
  simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]

theorem u64_le_far (x : U64) : x.val ≤ seq.FAR.val := by
  rw [far_val]; scalar_tac

theorem sat_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) U64.max := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [hmax]
  change min U64.max (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) U64.max
  have hlt : min U64.max (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

theorem sub0_spec (a b : U64) :
    ∃ r : U64, seq.sub0 a b = ok r ∧ r.val = a.val - b.val := by
  unfold seq.sub0
  exact ⟨core.num.U64.saturating_sub a b, rfl, TcpLayerScoreboard.sat_val a b⟩

theorem unsent_exists {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ u : U64, conn.Conn.unsent bR bM eR eM c = ok u := by
  unfold conn.Conn.unsent
  obtain ⟨sent, hs, -⟩ := sub0_spec c.incarnation.send.next c.incarnation.send.una
  obtain ⟨u, hu, -⟩ := sub0_spec (UScalar.cast .U64 c.send_buffer.len) sent
  rw [hs, bind_ok]
  unfold lift
  rw [bind_ok, hu]
  exact ⟨u, rfl⟩

theorem reached_spec (deadline now : U64) :
    seq.reached deadline now = ok ((deadline != seq.FAR) && (deadline <= now)) := by
  unfold seq.reached
  congr 1
  have hfar := far_val
  have hle : deadline.val ≤ U64.max := by scalar_tac
  by_cases h1 : deadline = seq.FAR
  · subst h1; simp [hfar]
  · have hlt : deadline.val < seq.FAR.val := by
      have hne : deadline.val ≠ seq.FAR.val := fun hv => h1 (UScalar.eq_of_val_eq hv)
      omega
    have hlt' : deadline < seq.FAR := hlt
    simp [h1, hlt']

private theorem hand_val (a b : U8) : (a.val &&& b.val) = (a.bv &&& b.bv).toNat := by
  change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
  rw [BitVec.toNat_and]

theorem clear_deferred_iw_zero (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 := by
  rw [hand_val]
  change ((cm.bv &&& ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv)) &&& conn.COLD_DEFERRED.bv).toNat = 0
  rw [BitVec.and_assoc]
  have h0 : ~~~(conn.COLD_DEFERRED.bv ||| conn.COLD_IW.bv) &&& conn.COLD_DEFERRED.bv = 0#8 := by
    simp only [conn.COLD_DEFERRED, conn.COLD_IW]; decide
  rw [h0, BitVec.and_zero]; rfl

/-- Clearing the Limited Transmit bit keeps every bit `b` it does not touch. -/
private theorem and_not_limited (cm b : U8)
    (hb : ~~~conn.COLD_LIMITED.bv &&& b.bv = b.bv) :
    ((cm &&& ~~~conn.COLD_LIMITED).val &&& b.val) = (cm.val &&& b.val) := by
  rw [hand_val, hand_val]
  change ((cm.bv &&& ~~~conn.COLD_LIMITED.bv) &&& b.bv).toNat = (cm.bv &&& b.bv).toNat
  rw [BitVec.and_assoc, hb]

/-- Marking `COLD_RX` keeps every bit `b` it does not touch. -/
theorem or_rx_keep (cm b : U8)
    (hb : conn.COLD_RX.bv &&& b.bv = 0#8) :
    ((cm ||| conn.COLD_RX).val &&& b.val) = (cm.val &&& b.val) := by
  rw [hand_val, hand_val]
  change ((cm.bv ||| conn.COLD_RX.bv) &&& b.bv).toNat = (cm.bv &&& b.bv).toNat
  rw [BitVec.and_or_distrib_right, hb, BitVec.or_zero]

theorem or_rx_set (cm : U8) :
    ((cm ||| conn.COLD_RX).val &&& conn.COLD_RX.val) ≠ 0 := by
  have hor : (cm ||| conn.COLD_RX).val = cm.val ||| conn.COLD_RX.val := rfl
  have hrx : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
  rw [hor, hrx, Nat.and_or_distrib_right]
  have h22 : (2 &&& 2 : Nat) = 2 := by decide
  rw [h22]
  intro h
  have h1 : ((cm.val &&& 2) ||| 2).testBit 1 = true := by
    rw [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (by decide)
  rw [h] at h1
  exact absurd h1 (by decide)

/-! ## The rows `retransmit_timeout` builds on a SYN row -/

/-- The row `conn.Conn.clear_limited_transmit` leaves: the Limited Transmit
mark cleared, with its two counters, when the mark is set. -/
def limitedCleared {B E : Type} (c : conn.Conn B E) : conn.Conn B E :=
  if (c.incarnation.cold_mask &&& conn.COLD_LIMITED) != 0#u8 then
    { c with
      incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~conn.COLD_LIMITED,
      incarnation.send_cold := { c.incarnation.send_cold with limited_sent := 0#u64, limited_credit := 0#u8 } }
  else c

/-- The retransmission count after a timeout of a SYN row (no zero-window
probe there): one more when the SYN has a start time. -/
def synCount {B E : Type} (c : conn.Conn B E) : U8 :=
  if c.incarnation.retrans.retry_since < seq.FAR then
    core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8
  else c.incarnation.retrans.retransmissions

/-- R1 is reached: the SYN has a start time and the count is at `R1_RETRANSMISSIONS`. -/
def synR1Fire {B E : Type} (c : conn.Conn B E) : Bool :=
  (c.incarnation.retrans.retry_since < seq.FAR) && (synCount c >= conn.R1_RETRANSMISSIONS)

/-- R1 is reached for the first time for this SYN. -/
def synR1New {B E : Type} (c : conn.Conn B E) : Bool :=
  synR1Fire c && !c.incarnation.retrans.r1_advised

/-- R2 is due at this timeout of a SYN row: the count is past R1 and the R2
time since the SYN has elapsed. -/
def SynR2Due {B E : Type} (c : conn.Conn B E) (now : U64) : Prop :=
  c.incarnation.retrans.retry_since.val < seq.FAR.val ∧
  conn.R1_RETRANSMISSIONS.val < (synCount c).val ∧
  c.incarnation.retrans.r2_syn_ms.val < seq.FAR.val ∧
  c.incarnation.retrans.r2_syn_ms.val ≤ now.val - c.incarnation.retrans.retry_since.val

theorem clear_limited_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.clear_limited_transmit bR bM eR eM c = ok (limitedCleared c) := by
  unfold conn.Conn.clear_limited_transmit limitedCleared
  simp only [lift, bind_ok]
  split <;> rename_i h <;> simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem limitedCleared_facts {B E : Type} (c : conn.Conn B E) :
    ∃ (m : U8) (ls : U64) (lc : U8),
      limitedCleared c = { c with
        incarnation.cold_mask := m,
        incarnation.send_cold := { c.incarnation.send_cold with limited_sent := ls, limited_credit := lc } } ∧
      (m.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (m.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
      (m.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) := by
  unfold limitedCleared
  split
  · refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · exact and_not_limited _ _ (by simp only [conn.COLD_LIMITED, conn.COLD_DEFERRED]; decide)
    · exact and_not_limited _ _ (by simp only [conn.COLD_LIMITED, conn.COLD_TX]; decide)
    · exact and_not_limited _ _ (by simp only [conn.COLD_LIMITED, conn.COLD_RX]; decide)
  · exact ⟨c.incarnation.cold_mask, c.incarnation.send_cold.limited_sent,
      c.incarnation.send_cold.limited_credit, rfl, rfl, rfl, rfl⟩

/-! ## `alive.Conn.idle_due` on `SynSent` / `SynReceived` -/

/-- Exact user-timeout firing predicate on `SynSent`/`SynReceived` matching
2H `alive.Conn.idle_due` (including the `now = seq.FAR` saturating-deadline case). -/
def UtDueSyn {B E : Type} (c : conn.Conn B E) (now : U64) : Prop :=
  (c.user_timeout_at ≠ seq.FAR ∧ c.user_timeout_at.val ≤ now.val) ∨
  (now = seq.FAR ∧ c.user_timeout_ms.val < seq.FAR.val ∧
   c.send.una.val < c.send.max.val ∧ c.user_timeout_ms.val ≤ now.val - c.outstanding_since.val)

theorem idle_due_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64)
    (hsyn : c.state = .SynSent ∨ c.state = .SynReceived)
    (huna_eq : c.send.una = c.send.iss)
    (hrst : c.reset = .None) :
    ∃ (b : Bool) (c' : conn.Conn B E),
      alive.Conn.idle_due bR bM eR eM c now = ok (b, c') ∧
      (UtDueSyn c now →
        b = true ∧
        ∃ rs : conn.ReopenState,
          rs.from_tw = false ∧ rs.saved = none ∧
          c' = { c with
            incarnation.state := .Closed, owes := false, incarnation.ack_owed := false, changed := true,
            incarnation.keep_alive_owed := conn.KeepAlive.No,
            incarnation.cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
            incarnation.timers := conn.Timers.NONE,
            incarnation.send := { c.send with fin := .None },
            incarnation.retrans.first_handoff := .None,
            send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
            recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
            early := { c.early with len := 0#usize, dropped := 0#u64 },
            incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
            incarnation.tw_at_far := false,
            reports := { c.reports with
              close := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
              pending := true },
            reopen := rs,
            sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }) ∧
      (¬ UtDueSyn c now →
        (c.timers.idle = seq.FAR ∨ now.val < c.timers.idle.val → b = false ∧ c' = c) ∧
        (c.timers.idle ≠ seq.FAR ∧ c.timers.idle.val ≤ now.val →
          b = false ∧
          ∃ ka ut idle1 w : U64,
            c' = { c with
              incarnation.keep_alive_from :=
                if (c.keep_alive_at != seq.FAR) && (c.keep_alive_at <= now) then now else c.keep_alive_from,
              incarnation.timers := { c.timers with idle := idle1, wake := w },
              incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
            ka = seq.FAR ∧ ut.val = userTimeoutDeadline c' ∧ idle1 = ut ∧
            w.val = min c.timers.retransmit.val (min c.timers.persist.val
              (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))))) := by
  have hsyn' : c.incarnation.state = .SynSent ∨ c.incarnation.state = .SynReceived := hsyn
  have huna' : c.incarnation.send.una = c.incarnation.send.iss := huna_eq
  let pa_b : Bool := match c.incarnation.probe_answered with | .No => false | .Yes => true
  obtain ⟨el, hel, helv⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec now c.incarnation.outstanding_since)
  have hnot_gt : ¬ (c.incarnation.send.una > c.incarnation.send.iss) := by
    rw [huna']; intro h; exact Nat.lt_irrefl _ h
  have hnot_gt_b : (decide (c.incarnation.send.una > c.incarnation.send.iss)) = false := decide_eq_false hnot_gt
  have hrow_id : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  have hcond_iff :
      (((c.incarnation.user_timeout_at != seq.FAR) && (c.incarnation.user_timeout_at <= now)) ||
        ((((((now = seq.FAR) && (c.settings.user_timeout_ms < seq.FAR)) && (¬ false)) &&
          (¬ (((c.incarnation.send.window = 0#u64) && pa_b) &&
            (c.incarnation.send.una > c.incarnation.send.iss)))) &&
          (c.incarnation.send.max > c.incarnation.send.una)) && (el >= c.settings.user_timeout_ms))) = true ↔
      UtDueSyn c now := by
    simp only [hnot_gt_b, Bool.and_false, Bool.false_eq_true, not_false_eq_true, decide_true,
      Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UtDueSyn]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2, h3, by rw [← helv]; exact h4⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨⟨⟨h1, h2⟩, h3⟩, by change c.settings.user_timeout_ms.val ≤ el.val; rw [helv]; exact h4⟩
  have hclose_eval :
      ∃ rs : conn.ReopenState,
        rs.from_tw = false ∧ rs.saved = none ∧
        (do
           let cr0 ← if c.incarnation.send.max > c.incarnation.send.una then ok conn.CloseReport.UserTimeout
             else ok conn.CloseReport.Aborted
           let r ← ring.Ring.clear bR bM c.send_buffer
           let r1 ← ring.Ring.clear bR bM c.recv_buffer
           let r2 ← assemble.Runs.clear eR eM c.early
           let r3 ← assemble.Runs.clear eR eM c.sacked
           let self1 ← arrive.Conn.close_row bR bM eR eM
             { c with
               incarnation.state := c.incarnation.state,
               reports := { c.reports with close := cr0, pending := true },
               sacked := r3, send_buffer := r, recv_buffer := r1, early := r2 }
           ok (true, self1)) =
         ok (true, { c with
           incarnation.state := .Closed, owes := false, incarnation.ack_owed := false, changed := true,
           incarnation.keep_alive_owed := conn.KeepAlive.No,
           incarnation.cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
           incarnation.timers := conn.Timers.NONE,
           incarnation.send := { c.send with fin := .None },
           incarnation.retrans.first_handoff := .None,
           send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
           recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
           early := { c.early with len := 0#usize, dropped := 0#u64 },
           incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
           incarnation.tw_at_far := false,
           reports := { c.reports with
             close := if c.send.max > c.send.una then conn.CloseReport.UserTimeout else conn.CloseReport.Aborted,
             pending := true },
           reopen := rs,
           sacked := { c.sacked with len := 0#usize, dropped := 0#u64 } }) := by
    obtain ⟨hrs_ft, hrs_act⟩ := reopenState_none_full_spec
    refine ⟨conn.ReopenState.NONE, hrs_ft, hrs_act, ?_⟩
    apply bind_ok_congr (a := if c.send.max > c.send.una then conn.CloseReport.UserTimeout
      else conn.CloseReport.Aborted)
    · split <;> rfl
    · unfold ring.Ring.clear assemble.Runs.clear arrive.Conn.close_row
      have hrst' : c.reset = conn.Reset.None := hrst
      simp only [lift, bind_ok]
      rw [hrst']
      simp [bind_ok]
  have h_unfold : ∀ (R : Result (Bool × conn.Conn B E)),
      (let b2 := (c.incarnation.user_timeout_at != seq.FAR) && (c.incarnation.user_timeout_at <= now)
       let b3 := (c.incarnation.timers.idle != seq.FAR) && (c.incarnation.timers.idle <= now)
       let utFar := ((((((now = seq.FAR) && (c.settings.user_timeout_ms < seq.FAR)) && (¬ false)) &&
         (¬ (((c.incarnation.send.window = 0#u64) && pa_b) && (c.incarnation.send.una > c.incarnation.send.iss)))) &&
         (c.incarnation.send.max > c.incarnation.send.una)) && (el >= c.settings.user_timeout_ms))
       (if b3 = true then
          if (b2 || utFar) = true then
            if (((c.incarnation.send.window = 0#u64) && pa_b) && (c.incarnation.send.una > c.incarnation.send.iss)) = true then
              do
                let b4 ← seq.reached c.incarnation.keep_alive_at now
                let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with incarnation.state := c.incarnation.state, incarnation.outstanding_since := now } now
                  else ok { c with incarnation.state := c.incarnation.state, incarnation.outstanding_since := now }
                let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                ok (false, self2)
            else
              do
                let cr ← if c.incarnation.send.max > c.incarnation.send.una then ok conn.CloseReport.UserTimeout
                  else ok conn.CloseReport.Aborted
                let r ← ring.Ring.clear bR bM c.send_buffer
                let r1 ← ring.Ring.clear bR bM c.recv_buffer
                let r2 ← assemble.Runs.clear eR eM c.early
                let r3 ← assemble.Runs.clear eR eM c.sacked
                let self1 ← arrive.Conn.close_row bR bM eR eM
                  { c with
                    incarnation.state := c.incarnation.state,
                    reports := { c.reports with close := cr, pending := true },
                    sacked := r3, send_buffer := r, recv_buffer := r1, early := r2 }
                ok (true, self1)
          else
            do
              let b4 ← seq.reached c.incarnation.keep_alive_at now
              let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with incarnation.state := c.incarnation.state } now
                else ok { c with incarnation.state := c.incarnation.state }
              let self2 ← alive.Conn.arm_idle bR bM eR eM self1
              ok (false, self2)
        else
          if (b2 || utFar) = true then
            if (b2 || utFar) = true then
              if (((c.incarnation.send.window = 0#u64) && pa_b) && (c.incarnation.send.una > c.incarnation.send.iss)) = true then
                do
                  let b4 ← seq.reached c.incarnation.keep_alive_at now
                  let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with incarnation.state := c.incarnation.state, incarnation.outstanding_since := now } now
                    else ok { c with incarnation.state := c.incarnation.state, incarnation.outstanding_since := now }
                  let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                  ok (false, self2)
              else
                do
                  let cr ← if c.incarnation.send.max > c.incarnation.send.una then ok conn.CloseReport.UserTimeout
                    else ok conn.CloseReport.Aborted
                  let r ← ring.Ring.clear bR bM c.send_buffer
                  let r1 ← ring.Ring.clear bR bM c.recv_buffer
                  let r2 ← assemble.Runs.clear eR eM c.early
                  let r3 ← assemble.Runs.clear eR eM c.sacked
                  let self1 ← arrive.Conn.close_row bR bM eR eM
                    { c with
                      incarnation.state := c.incarnation.state,
                      reports := { c.reports with close := cr, pending := true },
                      sacked := r3, send_buffer := r, recv_buffer := r1, early := r2 }
                  ok (true, self1)
            else
              do
                let b4 ← seq.reached c.incarnation.keep_alive_at now
                let self1 ← if b4 = true then alive.Conn.keep_alive_due bR bM eR eM { c with incarnation.state := c.incarnation.state } now
                  else ok { c with incarnation.state := c.incarnation.state }
                let self2 ← alive.Conn.arm_idle bR bM eR eM self1
                ok (false, self2)
          else ok (false, { c with incarnation.state := c.incarnation.state })) = R) →
      alive.Conn.idle_due bR bM eR eM c now = R := by
    intro R hR
    unfold alive.Conn.idle_due
    apply bind_ok_congr (a := pa_b)
    · dsimp only [pa_b]; cases c.incarnation.probe_answered <;> rfl
    · apply bind_ok_congr (a := (c.incarnation.state, false))
      · rcases hsyn' with h | h <;> rw [h]
      · simp only [uncurry_apply_pair]
        rw [hel, bind_ok, reached_spec, bind_ok, reached_spec, bind_ok]
        exact hR
  by_cases hut : UtDueSyn c now
  · have hcb :
        (((c.incarnation.user_timeout_at != seq.FAR) && (c.incarnation.user_timeout_at <= now)) ||
          ((((((now = seq.FAR) && (c.settings.user_timeout_ms < seq.FAR)) && (¬ false)) &&
            (¬ (((c.incarnation.send.window = 0#u64) && pa_b) &&
              (c.incarnation.send.una > c.incarnation.send.iss)))) &&
            (c.incarnation.send.max > c.incarnation.send.una)) && (el >= c.settings.user_timeout_ms))) = true :=
      hcond_iff.mpr hut
    obtain ⟨rs, hrs_ft, hrs_act, hcl_eq⟩ := hclose_eval
    refine ⟨true, _, h_unfold _ ?_, (fun _ => ⟨rfl, rs, hrs_ft, hrs_act, rfl⟩), (fun hn => absurd hut hn)⟩
    dsimp only
    cases hi : ((c.incarnation.timers.idle != seq.FAR) && (c.incarnation.timers.idle <= now)) <;> (
      rw [hcb]
      simp only [hi, hnot_gt_b, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hcl_eq)
  · have hcb :
        (((c.incarnation.user_timeout_at != seq.FAR) && (c.incarnation.user_timeout_at <= now)) ||
          ((((((now = seq.FAR) && (c.settings.user_timeout_ms < seq.FAR)) && (¬ false)) &&
            (¬ (((c.incarnation.send.window = 0#u64) && pa_b) &&
              (c.incarnation.send.una > c.incarnation.send.iss)))) &&
            (c.incarnation.send.max > c.incarnation.send.una)) && (el >= c.settings.user_timeout_ms))) = false :=
      Bool.eq_false_iff.mpr (fun h => hut (hcond_iff.mp h))
    by_cases hi : ((c.incarnation.timers.idle != seq.FAR) && (c.incarnation.timers.idle <= now)) = true
    · have hi_p : c.incarnation.timers.idle ≠ seq.FAR ∧ c.incarnation.timers.idle.val ≤ now.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hi; exact ⟨hi.1, hi.2⟩
      let c1 : conn.Conn B E :=
        { c with incarnation.keep_alive_from :=
            if (c.incarnation.keep_alive_at != seq.FAR) && (c.incarnation.keep_alive_at <= now) then now
            else c.incarnation.keep_alive_from }
      have hka_due : (if ((c.incarnation.keep_alive_at != seq.FAR) && (c.incarnation.keep_alive_at <= now)) = true
          then alive.Conn.keep_alive_due bR bM eR eM c now
          else ok c) = ok c1 := by
        by_cases hkb : ((c.incarnation.keep_alive_at != seq.FAR) && (c.incarnation.keep_alive_at <= now)) = true
        · simp only [hkb, ↓reduceIte, c1]
          unfold alive.Conn.keep_alive_due
          rcases hsyn' with h | h <;> simp [h, bind_ok]
        · have hkb_f : ((c.incarnation.keep_alive_at != seq.FAR) && (c.incarnation.keep_alive_at <= now)) = false :=
            Bool.eq_false_iff.mpr hkb
          simp only [hkb_f, Bool.false_eq_true, ↓reduceIte, c1]
      obtain ⟨ka, ut, idle1, w, harm, hid_eq, hw_eq, -, hka_dl, hut_dl⟩ := arm_idle_spec bR bM eR eM c1
      have hka_far : ka = seq.FAR := by
        apply UScalar.eq_of_val_eq
        rw [hka_dl]; unfold keepAliveDeadline
        rcases hsyn' with h | h <;> simp [c1, h]
      have hid_ut : idle1 = ut := by
        apply UScalar.eq_of_val_eq
        rw [hid_eq, hka_far, far_val]
        have hle : ut.val ≤ U64.max := by scalar_tac
        omega
      refine ⟨false, _, h_unfold _ ?_, (fun h => absurd h hut),
        fun _ => ⟨fun hbad => by
          rcases hbad with h1 | h2
          · exact absurd h1 hi_p.1
          · have h3 := hi_p.2
            change now.val < c.incarnation.timers.idle.val at h2
            omega,
          fun _ => ⟨rfl, ka, ut, idle1, w, rfl, hka_far, ?_, hid_ut, hw_eq⟩⟩⟩
      · dsimp only
        rw [hcb]
        simp only [hi, Bool.false_eq_true, ↓reduceIte]
        rw [reached_spec, bind_ok, hrow_id, hka_due, bind_ok, harm, bind_ok]
      · rw [hut_dl (fun _ => by dsimp only [c1]; rw [huna'])]
        unfold userTimeoutDeadline
        rfl
    · have hi_f : c.incarnation.timers.idle = seq.FAR ∨ now.val < c.incarnation.timers.idle.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hi
        by_cases h1 : c.incarnation.timers.idle = seq.FAR
        · exact Or.inl h1
        · right; have hle : ¬ (c.incarnation.timers.idle.val ≤ now.val) := hi h1; omega
      refine ⟨false, c, h_unfold _ ?_, (fun h => absurd h hut),
        fun _ => ⟨fun _ => ⟨rfl, rfl⟩,
          fun hbad => by
            rcases hi_f with h1 | h2
            · exact absurd h1 hbad.1
            · have h3 := hbad.2
              change c.incarnation.timers.idle.val ≤ now.val at h3
              omega⟩⟩
      dsimp only
      rw [hcb]
      simp only [hi, Bool.false_eq_true, ↓reduceIte, hrow_id]

set_option hygiene false in
/-- The steps of `retransmit_timeout` before the R2 test, on a SYN row: the
Limited Transmit clear, the start time, the R2 time, the count and the R1
bookkeeping. Uses `hcl`, `hel`, `huna'`, `pab`, `cm1`, `b1`, `b2`, `rep1`. -/
local macro "rto_prefix" : tactic => `(tactic| (
  unfold output.Conn.retransmit_timeout
  rw [hcl, bind_ok]
  apply bind_ok_congr (a := c.incarnation.retrans.retry_since)
  · simp [huna']
  try simp only [uncurry_apply_pair]
  rw [hel, bind_ok]
  apply bind_ok_congr (a := (c.settings, c.incarnation.retrans.r2_syn_ms))
  · simp [huna']
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := pab)
  · simp only [pab]; cases c.incarnation.probe_answered <;> rfl
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := synCount c)
  · by_cases hus : c.incarnation.retrans.retry_since < seq.FAR <;> simp [synCount, hus, huna']
  try simp only [uncurry_apply_pair]
  apply bind_ok_congr (a := (cm1, b1, b2, c.settings, rep1))
  · split
    · rename_i hcond
      have hf : synR1Fire c = true := by
        simp only [synR1Fire]; simp only [Bool.and_eq_true] at hcond ⊢; exact hcond.1
      cases ha : c.incarnation.retrans.r1_advised
      · have hn : synR1New c = true := by simp only [synR1New, hf, ha]; rfl
        cases hrep : c.settings.reports
        · have ho : synR1On c = false := by simp only [synR1On, hn, hrep, repOn]; rfl
          simp only [ha, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, cm1, b1, b2, rep1, hf, hn,
            synR1Reports, ho] <;> rfl
        · have ho : synR1On c = true := by simp only [synR1On, hn, hrep, repOn]; rfl
          simp only [ha, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, cm1, b1, b2, rep1, hf, hn,
            synR1Reports, ho] <;> rfl
      · have hn : synR1New c = false := by simp only [synR1New, hf, ha]; rfl
        have ho : synR1On c = false := by simp only [synR1On, hn]; rfl
        simp only [ha, ↓reduceIte, bind_ok, cm1, b1, b2, rep1, hf, hn, synR1Reports, ho] <;> rfl
    · rename_i hcond
      have hf : synR1Fire c = false := by
        cases hf : synR1Fire c
        · rfl
        · exfalso; apply hcond
          simp only [synR1Fire, Bool.and_eq_true] at hf
          simp only [Bool.and_eq_true]
          exact ⟨hf, by simp [huna']⟩
      have hn : synR1New c = false := by simp only [synR1New, hf]; rfl
      have ho : synR1On c = false := by simp only [synR1On, hn]; rfl
      simp only [cm1, b1, b2, rep1, hf, hn, synR1Reports, ho, Bool.false_eq_true, ↓reduceIte] <;> rfl
  try simp only [uncurry_apply_pair]))

theorem synR2Due_congr {B E : Type} (c d : conn.Conn B E) (now : U64)
    (hrt : d.incarnation.retrans = c.incarnation.retrans) :
    SynR2Due d now ↔ SynR2Due c now := by
  have hcount : synCount d = synCount c := by simp only [synCount, hrt]
  simp only [SynR2Due, hcount, hrt]

/-- Bind through a successful step, keeping a fact about its value. -/
theorem syn_bind_cont {α β : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
    ∃ b, Std.bind m f = ok b ∧ Q b := by
  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa

/-- `syn_bind_cont` with a second witness for the result. -/
theorem syn_bind_cont2 {α β γ : Type} {m : Result α} {f : α → Result β}
    {P : α → Prop} {Q : β → γ → Prop}
    (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b o, f a = ok b ∧ Q b o) :
    ∃ b o, Std.bind m f = ok b ∧ Q b o := by
  obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa

/-- Structured outcome of `output.Conn.tick` on a `SynSent`/`SynReceived` row with `now ≥ c.now`. -/
inductive TickSynOutcome {B E : Type} (c : conn.Conn B E) (now : U64) where
  | noTimerDue (hnot : c.timers.wake = seq.FAR ∨ now.val < c.timers.wake.val)
  | idleClosed (hwake : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val)
      (hut : UtDueSyn c now)
  | r2Expired (hret : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val)
      (hfire : ¬ (c.send.max = c.send.una ∧ c.ecn.timer_hold = true))
      (hr2 : SynR2Due c now)
  | stayedLive (hwake : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val)
      (rtoFired : Bool)
      (hrto_iff : rtoFired = true ↔
        c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val ∧
          ¬ (c.send.max = c.send.una ∧ c.ecn.timer_hold = true))
      (hr2_not : rtoFired = true → ¬ SynR2Due c now)
  | heldDeferredRelease (hwake : c.timers.wake ≠ seq.FAR ∧ c.timers.wake.val ≤ now.val)
      (hret : c.timers.retransmit ≠ seq.FAR ∧ c.timers.retransmit.val ≤ now.val)
      (hhold : c.send.max = c.send.una ∧ c.ecn.timer_hold = true)
      (hpending : c.retrans.first_handoff = .Deferred)

theorem post_restore_tw_timers {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (s1_r1 c_tw s2 : conn.Conn B E) (now : U64) (saved : conn.Incarnation)
    (hsaved : s1_r1.reopen.saved = some saved)
    (hrtw : arrive.Conn.restore_time_wait bR bM eR eM s1_r1 = ok c_tw)
    (hpost : (do
      let b4 ← conn.Conn.time_wait_due bR bM eR eM c_tw now
      if b4 then
        arrive.Conn.close_row bR bM eR eM
          { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
      else ok c_tw) = ok s2) :
    s2.incarnation.timers.ack = seq.FAR ∧ s2.incarnation.timers.persist = seq.FAR ∧
    s2.incarnation.timers.wake.val = min s2.incarnation.timers.retransmit.val
      (min s2.incarnation.timers.persist.val
        (min s2.incarnation.timers.time_wait.val
          (min s2.incarnation.timers.ack.val s2.incarnation.timers.idle.val))) := by
  have htimers_none : conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.time_wait = seq.FAR ∧
      conn.Timers.NONE.idle = seq.FAR ∧ conn.Timers.NONE.wake = seq.FAR := by
    simp [conn.Timers.NONE]
  obtain ⟨mask, hrtw_spec, -⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM s1_r1 saved hsaved
  have hctw_eq := ok_inj (hrtw.symm.trans hrtw_spec)
  obtain ⟨b4, hb4, -⟩ := time_wait_due_spec bR bM eR eM c_tw now
  rw [hb4, bind_ok] at hpost
  cases b4 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpost
    have hs2_eq := (ok_inj hpost).symm.trans hctw_eq
    rw [hs2_eq]
    have hfar := far_val
    have hle : saved.timers.time_wait.val ≤ U64.max := by scalar_tac
    simp only [TcpLayerTopTimersTickRto.timeWaitRestoreRow, htimers_none.1, htimers_none.2.1,
      htimers_none.2.2.1, htimers_none.2.2.2.2.1, hfar, true_and]
    omega
  | true =>
    simp only [↓reduceIte] at hpost
    obtain ⟨_, row', -, hcl, hrow', -, -, -, -⟩ := close_row_spec bR bM eR eM
      { c_tw with reports := { c_tw.reports with close := conn.CloseReport.Normal, pending := true } }
    have hs2_eq := (ok_inj (hpost.symm.trans hcl)).trans hrow'
    rw [hs2_eq]
    refine ⟨htimers_none.1, htimers_none.2.1, ?_⟩
    simp [htimers_none.1, htimers_none.2.1, htimers_none.2.2.1,
      htimers_none.2.2.2.1, htimers_none.2.2.2.2.1, htimers_none.2.2.2.2.2]

/-- The ACK and persist steps at the end of `tick`, on any row `s2` that kept the
ACK timer, the owed ACK and the persist timer of `c`. -/
theorem tail_ack_persist {B E : Type} (c s2 : conn.Conn B E) (now w : U64)
    (hack2 : s2.incarnation.timers.ack = c.incarnation.timers.ack)
    (hao2 : s2.incarnation.ack_owed = c.incarnation.ack_owed)
    (hper2 : s2.incarnation.timers.persist = c.incarnation.timers.persist ∨
      s2.incarnation.timers.persist = seq.FAR) :
    let ackDue := (s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now)
    let b4 := if ackDue then true else s2.incarnation.ack_owed
    let i1 := if ackDue then seq.FAR else s2.incarnation.timers.ack
    let perDue := (s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now)
    let i3 := if perDue then seq.FAR else s2.incarnation.timers.persist
    let c_out : conn.Conn B E := { s2 with
      incarnation.ack_owed := b4,
      incarnation.timers := { s2.incarnation.timers with persist := i3, ack := i1, wake := w } }
    (c.timers.ack ≠ seq.FAR ∧ c.timers.ack.val ≤ now.val → c_out.ack_owed = true ∧ c_out.timers.ack = seq.FAR) ∧
    (c.timers.ack = seq.FAR ∨ now.val < c.timers.ack.val →
      c_out.ack_owed = c.ack_owed ∧ c_out.timers.ack = c.timers.ack) ∧
    (c.timers.persist ≠ seq.FAR ∧ c.timers.persist.val ≤ now.val → c_out.timers.persist = seq.FAR) ∧
    (c.timers.persist = seq.FAR ∨ now.val < c.timers.persist.val →
      c_out.timers.persist = c.timers.persist ∨ c_out.timers.persist = seq.FAR) := by
  intro ackDue b4 i1 perDue i3 c_out
  have hack_eq : ackDue = ((c.incarnation.timers.ack != seq.FAR) && (c.incarnation.timers.ack <= now)) := by
    simp only [ackDue, hack2]
  refine ⟨fun ha => ?_, fun ha => ?_, fun hp => ?_, fun hp => ?_⟩
  · have ht : ackDue = true := by
      rw [hack_eq]; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨ha.1, ha.2⟩
    show b4 = true ∧ i1 = seq.FAR
    simp only [b4, i1, ht, ↓reduceIte, and_self]
  · have hf : ackDue = false := by
      rw [hack_eq]; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
      rcases ha with h1 | h2
      · left; exact h1
      · right; intro hle
        change c.incarnation.timers.ack.val ≤ now.val at hle
        change now.val < c.incarnation.timers.ack.val at h2
        omega
    show b4 = c.incarnation.ack_owed ∧ i1 = c.incarnation.timers.ack
    simp only [b4, i1, hf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hao2, hack2⟩
  · show i3 = seq.FAR
    rcases hper2 with same | far
    · have ht : perDue = true := by
        simp only [perDue, same, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; exact ⟨hp.1, hp.2⟩
      simp only [i3, ht, ↓reduceIte]
    · simp only [i3]; split <;> first | rfl | exact far
  · show i3 = c.incarnation.timers.persist ∨ i3 = seq.FAR
    rcases hper2 with same | far
    · have hf : perDue = false := by
        simp only [perDue, same, Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]
        rcases hp with h1 | h2
        · left; exact h1
        · right; intro hle
          change c.incarnation.timers.persist.val ≤ now.val at hle
          change now.val < c.incarnation.timers.persist.val at h2
          omega
      left
      simp only [i3, hf, Bool.false_eq_true, ↓reduceIte]
      exact same
    · right
      simp only [i3]; split <;> first | rfl | exact far

end TcpLayerTopHandshakeTickSpecs

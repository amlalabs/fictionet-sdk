import TcpLayer.Lemmas.NoHangs.Prepare.Tick.Idle
import TcpLayer.Lemmas.NoHangs.Prepare.Tick.Tail
import TcpLayer.Lemmas.NoHangs.Prepare.Tick.Retrans
import TcpLayer.Effect.Conn.ReopenNone

/-! # `tick` does not raise a row's weight

`tick_weight`: `tick` at `now` on a row that is not CLOSED leaves its weight
at `now` no higher. A row it closes (TIME-WAIT ended, an orphaned FIN-WAIT-2
deleted, a user timeout or keep-alive limit) weighs its probe and reset bits
only, at most 4 more than before against the 8 of its live bit; otherwise the
idle, retransmission and tail stages each lower it
(`idle_due_false_weight`, `tick_retrans_weight`, `tick_tail_weight`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- A keep-alive limit closes the row: CLOSED, its timers stopped, its probe
bit no higher. -/
theorem keep_alive_due_true_shape {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row closed : conn.Conn B E)
    (h : alive.Conn.keep_alive_due iR iM eR eM row now = ok (true, closed)) :
    closed.incarnation.state = .Closed ∧ closed.incarnation.timers = conn.Timers.NONE ∧
      probeAnsBit closed ≤ probeAnsBit row := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now (true, closed)).mp h with
  | abort _ _ _ queue delete =>
    obtain ⟨_, _, queued, closed', rs, hq0, hd0, hrs0, _, _, _, hcl⟩ :=
      TcpLayerTopTimersTickRow.keep_alive_abort_row_spec iR iM eR eM row
    obtain rfl := ok_inj (queue.symm.trans hq0)
    obtain rfl := ok_inj (delete.symm.trans hd0)
    rw [hcl]
    refine ⟨rfl, rfl, ?_⟩
    have hftw : rs.from_tw = false := by rw [← hrs0, conn.ReopenState.NONE_eq]
    unfold probeAnsBit
    simp only [hftw, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    cases row.reopen.from_tw <;> simp

/-- `idle_due` that closes a row that was not CLOSED does not raise its weight. -/
theorem idle_due_true_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (hlive : row.incarnation.state ≠ .Closed)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (true, row')) :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ row'.incarnation.state = .Closed := by
  have big := rowWeight_ge_live now.val hlive
  have shape : row'.incarnation.state = .Closed ∧ row'.incarnation.timers = conn.Timers.NONE ∧
      probeAnsBit row' ≤ probeAnsBit row := by
    cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp h with
    | rearm _ _ _ _ rearm =>
      cases rearm with
      | keepAliveClosed _ ka => have k := keep_alive_due_true_shape iR iM eR eM now _ row' ka; exact k
    | answered _ _ _ _ rearm =>
      cases rearm with
      | keepAliveClosed _ ka => have k := keep_alive_due_true_shape iR iM eR eM now _ row' ka; exact k
    | close _ _ _ _ _ _ _ _ closeRow =>
      obtain ⟨c1, _, _, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' closeRow
      exact ⟨c5, c6, c1⟩
  refine ⟨?_, shape.1⟩
  rw [rowWeight_closed now.val shape.1 shape.2.1]
  have := resetBit_le row'
  have := shape.2.2
  omega

/-- **`tick` does not raise a row's weight.** -/
theorem tick_weight {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E)
    (hlive : row.incarnation.state ≠ .Closed)
    (hka_le : row.incarnation.keep_alive_from.val ≤ now.val)
    (hidle : IdleDeadlineOk row)
    (hcfg : (RttProofs.config row.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp row.incarnation.rtt).Bounded)
    (hmin : 1000 ≤ row.incarnation.rtt_config.minimum.val)
    (hcap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (ordered : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    rowWeight now.val row' ≤ rowWeight now.val row ∧ (SeatReady row → SeatReady row') := by
  have floor := rowWeight_ge now.val row
  have closedSeat : row'.incarnation.state = .Closed → SeatReady row' := fun hc =>
    SeatReady.of_state ⟨(by rw [hc]; intro h; cases h), (by rw [hc]; intro h; cases h)⟩
  cases (TcpEffect.tick_effect iR iM eR eM row now row').mp h with
  | quiet => exact ⟨le_refl _, fun hs => hs.of_same rfl rfl rfl (Or.inr rfl)⟩
  | time_wait_close _ _ close =>
    obtain ⟨c1, _, c3, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' close
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    have c3' : resetBit row' = resetBit row := c3
    refine ⟨?_, fun _ => closedSeat c5⟩
    rw [rowWeight_closed now.val c5 c6]
    omega
  | fin_wait_2_deleted _ _ _ del =>
    obtain ⟨_, _, _, _, _, _, close⟩ :=
      (TcpEffect.flush_and_close_effect iR iM eR eM _ row').mp del
    obtain ⟨c1, _, c3, _, c5, c6⟩ := close_row_ticking_zero iR iM eR eM now _ row' close
    have c1' : probeAnsBit row' ≤ probeAnsBit row := c1
    have c3' : resetBit row' = resetBit row := c3
    refine ⟨?_, fun _ => closedSeat c5⟩
    rw [rowWeight_closed now.val c5 c6]
    omega
  | idle_closed _ _ _ idle =>
    obtain ⟨w, hc⟩ := idle_due_true_weight iR iM eR eM now (TcpEffect.tickOwedRow row now) row'
      hlive idle
    exact ⟨w, fun _ => closedSeat hc⟩
  | @timers self1 self2 _ _ _ _ idle retrans tail =>
    obtain ⟨core1, w1⟩ := idle_due_false_weight iR iM eR eM now (TcpEffect.tickOwedRow row now)
      self1 hka_le hidle idle
    obtain ⟨_, _, open_⟩ := idle_due_burst iR iM eR eM now (TcpEffect.tickOwedRow row now) self1
      false hka_le hidle idle
    obtain ⟨_, hrtt, hcfgEq, hmask, s1_st, _, _, _, _, _, _, cached⟩ := open_ rfl
    have hcap1 (cap : Nat)
        (configured : (RttProofs.config self1.rtt_config).maximum = some cap) :
        self1.rtt.rto.val ≤ cap := by
      change (RttProofs.config self1.incarnation.rtt_config).maximum = some cap at configured
      change self1.incarnation.rtt.rto.val ≤ cap
      rw [hcfgEq] at configured
      rw [hrtt]
      exact hcap cap configured
    obtain ⟨w2, seat2⟩ := tick_retrans_weight iR iM eR eM now self1 self2
      (by rw [hcfgEq]; exact hcfg) (by rw [hrtt]; exact hbnd) (by rw [hcfgEq]; exact hmin) hcap1
      (by rw [idle_due_send idle]; exact ordered) (.of_cached (by
        change HasFourTuple self1.incarnation.state →
          self1.incarnation.send.iss.val ≤ self1.incarnation.send.una.val
        rw [s1_st, idle_due_send idle]
        exact hidle.2.2.2.2) cached) (by rw [hmask]; exact hnodef) retrans
    obtain ⟨core3, _, w3⟩ := tick_tail_weight iR iM eR eM now self2 row' tail
    refine ⟨w3.trans (w2.trans w1), fun hs => ?_⟩
    have s1 : SeatReady self1 :=
      hs.of_same core1.isn core1.state core1.send (Or.inr core1.flight)
    exact (seat2 s1).of_same core3.isn core3.state core3.send (Or.inr core3.flight)

end TcpLayerNoHangs

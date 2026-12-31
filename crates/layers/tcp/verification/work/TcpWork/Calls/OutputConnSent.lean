import TcpWork.Calls.OutputConnSentFlight
import TcpWork.RunTree
import TcpWork.CountedParts
import TcpWork.Calls.OutputConnResendWaits
import TcpWork.Calls.OutputConnSkipSacked
import TcpWork.Calls.FlightFlightRetransmitted
import TcpWork.Calls.FlightFlightRepaired
import TcpWork.Calls.FlightFlightRecord
import FictionetLayerTcpCounted.output_Conn_fin_unsent
import FictionetLayerTcpCounted.output_Conn_tick
import FictionetLayerTcpCounted.output_Conn_waits
import FictionetLayerTcp.Groups.flight_Flight_has_retry
import FictionetLayerTcp.Groups.flight_Flight_repaired
import FictionetLayerTcp.Groups.flight_Flight_retransmitted
import FictionetLayerTcp.Groups.flight_Flight_retries_fin
import FictionetLayerTcp.Groups.output_Built
import FictionetLayerTcp.Groups.output_Conn_sent
import FictionetLayerTcpCounted.flight_Flight_has_retry
import FictionetLayerTcpCounted.flight_Flight_repaired
import FictionetLayerTcpCounted.flight_Flight_retransmitted
import FictionetLayerTcpCounted.flight_Flight_retries_fin
import FictionetLayerTcpCounted.output_Conn_sent

/-! # Work of `output.Conn.sent`

What a sent segment does to its row: a retransmission or repair recorded in
the flight table (`retransmitted` or `repaired`, linear in its groups), a
resend checked (`resend_waits`, a walk of the scoreboard), new text recorded
(`record`, on the flight table those left, at most five groups larger), SND.NXT moved past the runs there
(`skip_sacked`, a walk of the scoreboard), and the timers and state updated in a fixed number of steps.

The twin is too large for one declaration's budget: its rest after SND.NXT has moved
is named in parts (`counted_parts`), each bounded on its own. The run
is taken apart up to that rest: what each part counts, and how the tables
it hands on have grown. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_parts fictionet_layer_tcp.Counted.output.Conn.sent 14 16 17
counted_cost fictionet_layer_tcp.Counted.output.Conn.sent.after17
counted_cost fictionet_layer_tcp.Counted.output.Conn.sent.after16
counted_cost fictionet_layer_tcp.Counted.output.Conn.sent.after14

namespace fictionet_layer_tcp.Counted

theorem output.Conn.sent.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (built : output.Built) (now : Std.U64) :
    Bounded (output.Conn.sent i1 i2 i3 i4 self built now)
      (8000 + 44 * self.flight.len.val + 5 * self.sacked.len.val) := by
  unfold Counted.Bounded
  intro r c h
  rw [output.Conn.sent.parts_eq] at h
  obtain ⟨_, c0, c1, h0, h_1, e1⟩ := Counted.run_bind_inv_explicit h
  clear h
  have k0 := Counted.Bounded.tick.run_le h0
  obtain ⟨data_end, c2, c3, h2, h_3, e3⟩ := Counted.run_bind_inv_explicit h_1
  clear h_1
  have k2 := (Counted.Bounded.lift _).run_le h2
  -- The retransmission or repair: the flight table `f` it leaves.
  obtain ⟨x, c4, c5, h4, h_5, e5⟩ := Counted.run_bind_inv_explicit h_3
  clear h_3
  have k4 : c4 ≤ 1500 + 29 * self.flight.len.val := Counted.Bounded.run_le (by clear h_5; bound_done) h4
  have f4 : x.2.2.2.1.len.val ≤ self.flight.len.val + 5 := by
    clear h_5
    have retransmitted := flight.Flight.retransmitted_len i3 i4
    have repaired := flight.Flight.repaired_len i3 i4
    generalize flight.Flight.retransmitted i3 i4 = RT at h4 retransmitted
    generalize flight.Flight.repaired i3 i4 = RP at h4 repaired
    generalize flight.Flight.has_retry (E := E) = HR at h4
    generalize flight.Flight.retries_fin (E := E) = RF at h4
    generalize seq.min64 = MIN at h4
    run_tree h4
    all_goals run_leaf h4
  obtain ⟨resend, agreed, congestion, f, repairs_fin⟩ := x
  dsimp only at f4
  obtain ⟨b, c6, c7, h6, h_7, e7⟩ := Counted.run_bind_inv_explicit h_5
  clear h_5
  have k6 : c6 ≤ 0 := Counted.Bounded.run_le (by clear h_7; bound_done) h6
  -- A resend checked and recorded.
  obtain ⟨self1, c8, c9, h8, h_9, e9⟩ := Counted.run_bind_inv_explicit h_7
  clear h_7
  have k8 : c8 ≤ 500 + 3 * self.sacked.len.val := Counted.Bounded.run_le (by clear h_9; bound_done) h8
  have f8 : self1.flight.len.val ≤ f.len.val ∧ self1.sacked.len.val = self.sacked.len.val := by
    clear h_9
    have resent := output.Conn.resent_tables i1 i2 i3 i4
    generalize output.Conn.resent i1 i2 i3 i4 = RS at h8 resent
    generalize output.Conn.resend_waits i1 i2 i3 i4 = RW at h8
    run_tree h8
    all_goals run_leaf h8
  obtain ⟨i, c10, c11, h10, h_11, e11⟩ := Counted.run_bind_inv_explicit h_9
  clear h_9
  have k10 := (Counted.Bounded.lift _).run_le h10
  obtain ⟨syn_fin, c12, c13, h12, h_13, e13⟩ := Counted.run_bind_inv_explicit h_11
  clear h_11
  have k12 := (Counted.Bounded.lift _).run_le h12
  obtain ⟨idle, c14, c15, h14, h_15, e15⟩ := Counted.run_bind_inv_explicit h_13
  clear h_13
  have k14 : c14 ≤ 200 := Counted.Bounded.run_le (by clear h_15; bound_done) h14
  -- The idle state left.
  obtain ⟨self2, c16, c17, h16, h_17, e17⟩ := Counted.run_bind_inv_explicit h_15
  clear h_15
  have k16 : c16 ≤ 300 := Counted.Bounded.run_le (by clear h_17; bound_done) h16
  have f16 : self2.flight.len.val ≤ self1.flight.len.val ∧ self2.sacked.len.val = self1.sacked.len.val := by
    clear h_17
    have idle_sent := alive.Conn.idle_sent_tables i1 i2 i3 i4
    generalize alive.Conn.idle_sent i1 i2 i3 i4 = IS at h16 idle_sent
    run_tree h16
    all_goals run_leaf h16
  -- A FIN recorded.
  obtain ⟨y, c18, c19, h18, h_19, e19⟩ := Counted.run_bind_inv_explicit h_17
  clear h_17
  have k18 : c18 ≤ 600 := Counted.Bounded.run_le (by clear h_19; bound_done) h18
  have f18 : y.1.flight.len.val ≤ self2.flight.len.val ∧ y.1.sacked.len.val = self2.sacked.len.val := by
    clear h_19
    have fin_recorded := flight.Flight.record_fin_len i3 i4
    have after_fin := output.Conn.after_fin_sent_tables i1 i2 i3 i4
    generalize flight.Flight.record_fin i3 i4 = RF at h18 fin_recorded
    generalize output.Conn.after_fin_sent i1 i2 i3 i4 = AF at h18 after_fin
    run_tree h18
    all_goals run_leaf h18
  obtain ⟨self3, «end»⟩ := y
  dsimp only at f18
  -- Karn's rule.
  obtain ⟨self4, c20, c21, h20, h_21, e21⟩ := Counted.run_bind_inv_explicit h_19
  clear h_19
  have k20 : c20 ≤ 300 := Counted.Bounded.run_le (by clear h_21; bound_done) h20
  have f20 : self4.flight.len.val ≤ self3.flight.len.val ∧ self4.sacked.len.val = self3.sacked.len.val := by
    clear h_21
    have karn := output.Conn.sent_karn_tables i1 i2 i3 i4
    generalize output.Conn.sent_karn i1 i2 i3 i4 = SK at h20 karn
    run_tree h20
    all_goals run_leaf h20
  obtain ⟨next, c22, c23, h22, h_23, e23⟩ := Counted.run_bind_inv_explicit h_21
  clear h_21
  have k22 : c22 ≤ 0 := Counted.Bounded.run_le (by clear h_23; bound_done) h22
  -- The new text recorded in the flight table.
  obtain ⟨⟨max, f1⟩, c24, c25, h24, h_25, e25⟩ := Counted.run_bind_inv_explicit h_23
  clear h_23
  have k24 : c24 ≤ 500 + 15 * self4.flight.len.val := Counted.Bounded.run_le (by clear h_25; bound_done) h24
  -- SND.NXT past the runs there.
  obtain ⟨self5, c26, c27, h26, h_27, e27⟩ := Counted.run_bind_inv_explicit h_25
  clear h_25
  have k26 : c26 ≤ 4 + 2 * self4.sacked.len.val := Counted.Bounded.run_le (by clear h_27; bound_done) h26
  -- The timers and state.
  have k27 : c27 ≤ 3500 := Counted.Bounded.run_le (by bound_done) h_27
  omega

end fictionet_layer_tcp.Counted

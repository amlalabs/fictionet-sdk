import TcpWork.Calls.OutputConnSentFlight
import TcpWork.RunTree
import TcpWork.Calls.OutputConnResendWaits
import TcpWork.Calls.FlightFlightRetransmitted
import TcpWork.Calls.FlightFlightRepaired
import TcpWork.Calls.FlightFlightRecord
import FictionetLayerTcpCounted.output_Conn_fin_unsent

/-! # Work of `output.Conn.sent`

What a sent segment does to its row: a retransmission or repair recorded in
the flight table (`retransmitted` or `repaired`, linear in its groups), a
resend checked (`resend_waits`, a walk of the scoreboard), new text recorded
(`record` or `record_packet`, on the flight table those left, at most five
groups larger), and the timers and state updated in a fixed number of steps.

The run is taken apart up to the recording: what each part counts, and how
the flight table it hands on has grown. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem scratch_S1 {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (built : output.Built) (now : Std.U64) :
    Bounded (output.Conn.sent i1 i2 i3 i4 self built now)
      (8000 + 30 * self.flight.len.val + 3 * self.sacked.len.val) := by
  unfold Counted.Bounded
  intro r c h
  unfold output.Conn.sent at h
  obtain ⟨_, c0, c1, h0, h_1, e1⟩ := Counted.run_bind_inv_explicit h
  clear h
  have k0 := Counted.Bounded.tick.run_le h0
  obtain ⟨data_end, c2, c3, h2, h_3, e3⟩ := Counted.run_bind_inv_explicit h_1
  clear h_1
  have k2 := (Counted.Bounded.lift _).run_le h2
  -- The retransmission or repair: the flight table `f` it leaves.
  obtain ⟨x, c4, c5, h4, h_5, e5⟩ := Counted.run_bind_inv_explicit h_3
  clear h_3
  have k4 : c4 ≤ 1500 + 25 * self.flight.len.val := Counted.Bounded.run_le (by clear h_5; bound_done) h4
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
  have f8 : self1.flight.len.val ≤ f.len.val := by
    clear h_9
    have resent := output.Conn.resent_flight i1 i2 i3 i4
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
  have f16 : self2.flight.len.val ≤ self1.flight.len.val := by
    clear h_17
    have idle_sent := alive.Conn.idle_sent_flight i1 i2 i3 i4
    generalize alive.Conn.idle_sent i1 i2 i3 i4 = IS at h16 idle_sent
    run_tree h16
    all_goals run_leaf h16
  -- A FIN recorded.
  obtain ⟨y, c18, c19, h18, h_19, e19⟩ := Counted.run_bind_inv_explicit h_17
  clear h_17
  have k18 : c18 ≤ 600 := Counted.Bounded.run_le (by clear h_19; bound_done) h18
  have f18 : y.1.flight.len.val ≤ self2.flight.len.val := by
    clear h_19
    have fin_recorded := flight.Flight.record_fin_len i3 i4
    have after_fin := output.Conn.after_fin_sent_flight i1 i2 i3 i4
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
  have f20 : self4.flight.len.val ≤ self3.flight.len.val := by
    clear h_21
    have karn := output.Conn.sent_karn_flight i1 i2 i3 i4
    generalize output.Conn.sent_karn i1 i2 i3 i4 = SK at h20 karn
    run_tree h20
    all_goals run_leaf h20
  -- The new text recorded in the flight table, the timers and state.
  have k21 : c21 ≤ 4000 + 3 * self.flight.len.val := sorry
  omega


theorem scratch_S2 {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (built : output.Built) (now : Std.U64) :
    Bounded (output.Conn.sent i1 i2 i3 i4 self built now)
      (8000 + 30 * self.flight.len.val + 3 * self.sacked.len.val) := by
  unfold Counted.Bounded
  intro r c h
  unfold output.Conn.sent at h
  obtain ⟨_, c0, c1, h0, h_1, e1⟩ := Counted.run_bind_inv_explicit h
  clear h
  have k0 := Counted.Bounded.tick.run_le h0
  obtain ⟨data_end, c2, c3, h2, h_3, e3⟩ := Counted.run_bind_inv_explicit h_1
  clear h_1
  have k2 := (Counted.Bounded.lift _).run_le h2
  -- The retransmission or repair: the flight table `f` it leaves.
  obtain ⟨x, c4, c5, h4, h_5, e5⟩ := Counted.run_bind_inv_explicit h_3
  clear h_3
  have k4 : c4 ≤ 1500 + 25 * self.flight.len.val := sorry
  have f4 : x.2.2.2.1.len.val ≤ self.flight.len.val + 5 := sorry
  obtain ⟨resend, agreed, congestion, f, repairs_fin⟩ := x
  dsimp only at f4
  obtain ⟨b, c6, c7, h6, h_7, e7⟩ := Counted.run_bind_inv_explicit h_5
  clear h_5
  have k6 : c6 ≤ 0 := sorry
  -- A resend checked and recorded.
  obtain ⟨self1, c8, c9, h8, h_9, e9⟩ := Counted.run_bind_inv_explicit h_7
  clear h_7
  have k8 : c8 ≤ 500 + 3 * self.sacked.len.val := sorry
  have f8 : self1.flight.len.val ≤ f.len.val := sorry
  obtain ⟨i, c10, c11, h10, h_11, e11⟩ := Counted.run_bind_inv_explicit h_9
  clear h_9
  have k10 := (Counted.Bounded.lift _).run_le h10
  obtain ⟨syn_fin, c12, c13, h12, h_13, e13⟩ := Counted.run_bind_inv_explicit h_11
  clear h_11
  have k12 := (Counted.Bounded.lift _).run_le h12
  obtain ⟨idle, c14, c15, h14, h_15, e15⟩ := Counted.run_bind_inv_explicit h_13
  clear h_13
  have k14 : c14 ≤ 200 := sorry
  -- The idle state left.
  obtain ⟨self2, c16, c17, h16, h_17, e17⟩ := Counted.run_bind_inv_explicit h_15
  clear h_15
  have k16 : c16 ≤ 300 := sorry
  have f16 : self2.flight.len.val ≤ self1.flight.len.val := sorry
  -- A FIN recorded.
  obtain ⟨y, c18, c19, h18, h_19, e19⟩ := Counted.run_bind_inv_explicit h_17
  clear h_17
  have k18 : c18 ≤ 600 := sorry
  have f18 : y.1.flight.len.val ≤ self2.flight.len.val := sorry
  obtain ⟨self3, «end»⟩ := y
  dsimp only at f18
  -- Karn's rule.
  obtain ⟨self4, c20, c21, h20, h_21, e21⟩ := Counted.run_bind_inv_explicit h_19
  clear h_19
  have k20 : c20 ≤ 300 := sorry
  have f20 : self4.flight.len.val ≤ self3.flight.len.val := sorry
  -- The new text recorded in the flight table, the timers and state.
  have k21 : c21 ≤ 4000 + 3 * self.flight.len.val := Counted.Bounded.run_le (by bound_done) h_21
  omega


end fictionet_layer_tcp.Counted

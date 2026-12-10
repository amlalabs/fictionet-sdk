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

theorem scratch_Q1 {B : Type _} {E : Type _}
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
  obtain ⟨i1, c22, c23, h22, h_23, e23⟩ := Counted.run_bind_inv_explicit h_21
  clear h_21
  have k22 : c22 ≤ 0 := Counted.Bounded.run_le (by clear h_23; bound_done) h22
  obtain ⟨z, c24, c25, h24, h_25, e25⟩ := Counted.run_bind_inv_explicit h_23
  clear h_23
  have k24 : c24 ≤ 300 + 3 * self.flight.len.val := Counted.Bounded.run_le (by clear h_25; bound_done) h24
  obtain ⟨i2, f1⟩ := z
  sorry

theorem scratch_Q2 {B : Type _} {E : Type _}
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
  obtain ⟨i1, c22, c23, h22, h_23, e23⟩ := Counted.run_bind_inv_explicit h_21
  clear h_21
  have k22 : c22 ≤ 0 := Counted.Bounded.run_le (by clear h_23; bound_done) h22
  obtain ⟨z, c24, c25, h24, h_25, e25⟩ := Counted.run_bind_inv_explicit h_23
  clear h_23
  have k24 : c24 ≤ 300 + 3 * self.flight.len.val := Counted.Bounded.run_le (by clear h_25; bound_done) h24
  obtain ⟨i2, f1⟩ := z
  obtain ⟨i3, c26, c27, h26, h_27, e27⟩ := Counted.run_bind_inv_explicit h_25
  clear h_25
  have k26 := (Counted.Bounded.lift _).run_le h26
  obtain ⟨w, c28, c29, h28, h_29, e29⟩ := Counted.run_bind_inv_explicit h_27
  clear h_27
  have k28 : c28 ≤ 1000 := Counted.Bounded.run_le (by clear h_29; bound_done) h28
  obtain ⟨self5, timer_changed⟩ := w
  obtain ⟨t, c30, c31, h30, h_31, e31⟩ := Counted.run_bind_inv_explicit h_29
  clear h_29
  have k30 : c30 ≤ 1000 := Counted.Bounded.run_le (by clear h_31; bound_done) h30
  sorry

theorem scratch_Q3 {B : Type _} {E : Type _}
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
  obtain ⟨i1, c22, c23, h22, h_23, e23⟩ := Counted.run_bind_inv_explicit h_21
  clear h_21
  have k22 : c22 ≤ 0 := Counted.Bounded.run_le (by clear h_23; bound_done) h22
  obtain ⟨z, c24, c25, h24, h_25, e25⟩ := Counted.run_bind_inv_explicit h_23
  clear h_23
  have k24 : c24 ≤ 300 + 3 * self.flight.len.val := Counted.Bounded.run_le (by clear h_25; bound_done) h24
  obtain ⟨i2, f1⟩ := z
  obtain ⟨i3, c26, c27, h26, h_27, e27⟩ := Counted.run_bind_inv_explicit h_25
  clear h_25
  have k26 := (Counted.Bounded.lift _).run_le h26
  obtain ⟨w, c28, c29, h28, h_29, e29⟩ := Counted.run_bind_inv_explicit h_27
  clear h_27
  have k28 : c28 ≤ 1000 := Counted.Bounded.run_le (by clear h_29; bound_done) h28
  obtain ⟨self5, timer_changed⟩ := w
  obtain ⟨t, c30, c31, h30, h_31, e31⟩ := Counted.run_bind_inv_explicit h_29
  clear h_29
  have k30 : c30 ≤ 1000 := Counted.Bounded.run_le (by clear h_31; bound_done) h30
  have k31 : c31 ≤ 1600 := Counted.Bounded.run_le (by bound_done) h_31
  sorry

end fictionet_layer_tcp.Counted

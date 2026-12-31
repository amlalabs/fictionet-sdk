import TcpLayer.Lemmas.Flight.Replace
import TcpLayer.Lemmas.Flight.FinHistory
import TcpLayer.Lemmas.Flight.Groups
import TcpLayer.CoreProofs.SentFlight
import TcpLayer.Effect.Flight.ReplacePacket
import TcpLayer.Effect.Flight.Repaired
import TcpLayer.Effect.Flight.Retransmitted
import TcpLayer.Effect.Flight.Record
import TcpLayer.Effect.Flight.DropSmall
import Library
import TcpLayer.Lemmas.Flight.Repair
import TcpLayer.Lemmas.Flight.Retransmit

/-! # What the flight writers do to the retry cursor

The retry fields (`retry_at`, `retry_end`, `retry_fin`) across
`replace_groups`, `replace_packet`, `repaired`, `retransmitted` and `record`,
and the repair work a sent path retry uses up. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

private theorem discard_acked_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f f1 : flight.Flight E} {una : U64}
    (h : flight.Flight.discard_acked_groups eR eM f una = ok f1) :
    FlightRetryFields f f1 := by
  cases (flight_discard_acked_groups_effect eR eM f una f1).mp h with
  | clear _ hcl =>
    rw [flight_clear_groups_eq, Result.ok.injEq] at hcl
    rw [← hcl]; exact ⟨rfl, rfl, rfl⟩
  | no_arena => exact ⟨rfl, rfl, rfl⟩
  | trim => exact ⟨rfl, rfl, rfl⟩

theorem flight_replace_groups_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {first after_ : Usize} {parts : Slice flight.PacketRun}
    (h : flight.Flight.replace_groups eR eM f first after_ parts = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = f.retry_at) ∨ out.retry_end = 0#u64 := by
  obtain ⟨_, _, _, _, free, _, _, more, _, _, _, written⟩ :=
    (flight_replace_groups_effect eR eM f first after_ parts out).mp h
  have kept := free.retry_fields.trans more.retry_fields
  cases written with
  | overflow => exact Or.inr rfl
  | no_arena => exact Or.inl ⟨kept.upper, kept.cursor⟩
  | written _ _ _ _ _ _ _ reload => cases reload <;> exact Or.inl ⟨kept.upper, kept.cursor⟩

theorem flight_replace_packet_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {offset : Usize} {group : flight.PacketRun}
    {packet repaired : assemble.Run} {una : U64}
    (h : flight.Flight.replace_packet eR eM f offset group packet repaired una = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = f.retry_at) ∨ out.retry_end = 0#u64 := by
  match (flight_replace_packet_effect eR eM f offset group packet repaired una out).mp h with
  | .mk (replace_ok := hrep) .. => exact flight_replace_groups_retry_fields hrep

theorem flight_repaired_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {una start «end» mss : U64}
    (h : flight.Flight.repaired eR eM f una start «end» mss = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = «end») ∨ out.retry_end = 0#u64 := by
  have hupd : ∀ {off f1}, RepairedUpdate eR eM f una start «end» off f1 →
      (f1.retry_end = f.retry_end ∧ f1.retry_at = «end») ∨ f1.retry_end = 0#u64 := by
    intro off f1 hu
    match hu with
    | .past_end .. => exact Or.inl ⟨rfl, rfl⟩
    | .outside_packet .. => exact Or.inl ⟨rfl, rfl⟩
    | .replaced (replace_ok := hrep) .. => exact flight_replace_packet_retry_fields hrep
  match (flight_repaired_effect eR eM f una start «end» mss out).mp h with
  | .done (cancel_ok := hcan) .. =>
    rw [flight_cancel_retry_eq, Result.ok.injEq] at hcan
    rw [← hcan]; exact Or.inr rfl
  | .more (update := hu) .. | .fin (update := hu) .. => exact hupd hu

theorem sent_path_retry_native_repair {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val)
    (sent : SentRepairRun eR eM row plan tracked) :
    ∃ end_, plan.seq + plan.text = ok end_ ∧
      flight.Flight.repaired eR eM row.flight row.send.una plan.seq end_ row.agreed.send_mss = ok tracked := by
  obtain ⟨_, _, _, _, withinMax, _⟩ := plan_path_retry_some_pure chosen
  obtain ⟨active, _, _, _, _, _, window, notFast, _⟩ :=
    plan_path_retry_retry_bounds chosen positive
  have belowNext : plan.seq < row.incarnation.send.next := by
    change plan.seq.val < row.incarnation.send.next.val
    omega
  have beforeMax : plan.seq < row.incarnation.send.max := belowNext.trans_le nextMax
  have hasText : plan.text > 0#u64 := positive
  have repairSelected : sentRepairCond row plan = true := by
    cases recovery : row.incarnation.congestion.recovery <;>
      simp_all [sentRepairCond, sentRepairReady, bne_iff_ne.mpr active]
  match sent with
  | .repaired (repEnd := repairedEnd) (end_ok := endOk) (repaired_ok := repair) .. =>
    exact ⟨repairedEnd, endOk, repair⟩
  | .retransmitted (no_repair := ordinary) .. =>
    rw [repairSelected] at ordinary
    cases ordinary
  | .skip (no_retx := skipped) => exact (skipped ⟨beforeMax, hasText⟩).elim

/-- Sending a selected path-MTU repair consumes part of the pending interval,
even when the repair completes or the flight store cancels it. -/
theorem sent_path_retry_consumes_range {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val)
    (sent : SentRepairRun eR eM row plan tracked) :
    tracked.retry_end.val - tracked.retry_at.val < row.flight.retry_end.val - row.flight.retry_at.val := by
  obtain ⟨_, afterCursor, _, _, withinRetry, _, _, _, _⟩ := plan_path_retry_retry_bounds chosen positive
  obtain ⟨end_, endOk, repair⟩ := sent_path_retry_native_repair nextMax noResend chosen positive sent
  have endValue : end_.val = plan.seq.val + plan.text.val := Library.add_val endOk
  rcases flight_repaired_retry_fields repair with ⟨keptEnd, nextCursor⟩ | cancelled
  · rw [keptEnd, nextCursor, endValue]
    omega
  · rw [cancelled]
    change 0 - _ < _
    omega

/-- The real repair of a selected data plan returns the aligned packet origins. -/
theorem sent_path_retry_packet_origin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    {textBound : Nat}
    (wf : FlightWf law row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (maxInRange : row.send.max.val < seq.LIMIT.val)
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) (sent : SentRepairRun eR eM row plan tracked) :
    PacketReplacementOrigin law row.flight tracked plan.seq.val (plan.seq.val + plan.text.val) := by
  obtain ⟨end_, endOk, repair⟩ := sent_path_retry_native_repair nextMax noResend chosen positive sent
  have endValue : end_.val = plan.seq.val + plan.text.val := Library.add_val endOk
  have selected := plan_path_retry_data_in_packet wf maxInRange chosen positive
  rw [← endValue] at selected ⊢
  exact flight_repaired_packet_origin wf maxInRange (by omega) selected repair

/-- A payload repair removes byte positions ahead of any pending FIN. -/
theorem sent_path_retry_consumes_work {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (noResend : row.incarnation.resend = .No)
    (chosen : output.Conn.plan_path_retry bR bM eR eM row = ok (some plan))
    (positive : 0 < plan.text.val) (sent : SentRepairRun eR eM row plan tracked) :
    flightRetryWork tracked < flightRetryWork row.flight := by
  have bytes := sent_path_retry_consumes_range nextMax noResend chosen positive sent
  cases oldFin : row.flight.retry_fin <;> cases newFin : tracked.retry_fin <;>
    simp only [flightRetryWork_data_eq, flightRetryWork_with_fin_eq, oldFin, newFin] <;> omega

/-- What a resend from the cursor or before it sent is not sent again by the path repair. -/
theorem flight_retransmitted_retry_past {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una : U64}
    (h : flight.Flight.retransmitted eR eM f start «end» una = ok out)
    (text : start < «end») (from_cursor : start ≤ f.retry_at) :
    out.retry_end = 0#u64 ∨ «end» ≤ out.retry_at := by
  cases (flight_retransmitted_effect eR eM f start «end» una out).mp h with
  | empty none => exact (Nat.not_lt_of_le none text).elim
  | zero_cap _ _ _ _ hcan =>
    rw [flight_cancel_retry_eq, Result.ok.injEq] at hcan
    rw [← hcan]; exact Or.inl rfl
  | replaced _ hc _ hd _ _ _ _ _ _ hrep =>
    rcases flight_replace_groups_retry_fields hrep with ⟨_, cursor⟩ | ended
    · right
      change «end».val ≤ out.retry_at.val
      rw [cursor, retransRetryAt_val, (discard_acked_retry_fields hd).cursor, hc.retry_fields.cursor,
        ite_eq_left from_cursor]
      omega
    · exact Or.inl ended

private theorem drop_small_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f : flight.Flight E} {count first after_ : Usize} {small : U64}
    {out : Usize × flight.Flight E}
    (h : flight.Flight.drop_small eR eM f count first after_ small = ok out) :
    FlightRetryFields f out.2 := by
  cases (flight_drop_small_effect eR eM f count first after_ small out).mp h <;> exact ⟨rfl, rfl, rfl⟩

theorem flight_record_retry_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una sentAt : U64}
    (h : flight.Flight.record eR eM f start «end» una sentAt = ok out) :
    FlightRetryFields f out := by
  have room {g g' : flight.Flight E} {packet : flight.PacketRun} {small : U64}
      (run : MakeRoom eR eM g packet small g') : FlightRetryFields g g' := by
    cases run with
    | drop _ dropped => exact drop_small_retry_fields dropped
    | keep => exact ⟨rfl, rfl, rfl⟩
  cases (flight_record_effect eR eM f start «end» una sentAt out).mp h with
  | extend => exact ⟨rfl, rfl, rfl⟩
  | append _ _ appended =>
    cases (flight_append_group_effect eR eM f _ una out).mp appended with
    | full capacity discard made more | added capacity discard made more =>
      have kept := ((capacity.retry_fields.trans (discard_acked_retry_fields discard)).trans
        (room made)).trans (room more)
      exact ⟨kept.upper, kept.cursor, kept.fin⟩

/-- The data history written after a send keeps the path repair work. -/
theorem sent_flight_record_keeps_work {B E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row midway : conn.Conn B E} {plan : output.Plan} {dataEnd endSeq now : U64}
    {f : flight.Flight E} (run : SentFlightRecordRun eR eM row midway plan dataEnd endSeq now f) :
    flightRetryWork f = flightRetryWork midway.flight := by
  have reads : FlightRetryFields midway.flight f := by
    match run with
    | .kept .. => exact ⟨rfl, rfl, rfl⟩
    | .recorded (rec_ok := record) .. => exact flight_record_retry_fields record
  exact flightRetryWork_congr reads.upper reads.cursor reads.fin

end TcpLayerFlight

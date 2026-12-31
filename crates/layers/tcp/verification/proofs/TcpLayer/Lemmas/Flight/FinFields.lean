import TcpLayer.Effect.Flight.ReplacePacket
import TcpLayer.Effect.Flight.ReplaceGroups
import TcpLayer.Effect.Flight.CancelRetry
import TcpLayer.Effect.Flight.ClearGroups
import TcpLayer.Effect.Flight.DiscardAckedGroups
import TcpLayer.Effect.Flight.AppendGroup
import TcpLayer.Effect.Flight.DropSmall
import TcpLayer.Effect.Flight.InitializeCapacity
import TcpLayer.Effect.Flight.Repaired
import TcpLayer.Effect.Flight.Retransmitted
import TcpLayer.Effect.Flight.Record
import TcpLayer.CoreProofs.SentFlight
import Library

/-! # What the data writers do to the FIN fields

`Flight::repaired`, `Flight::retransmitted` and `Flight::record` write data groups.
None of them changes the stored length or send time of the last FIN packet, and none
of them makes a FIN repair pending: they keep `retry_fin` or cancel the retry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The FIN fields across a data write: the stored FIN packet's length and whether it went again are kept,
and a FIN repair pending afterwards was pending before. -/
structure FlightFinFields (before after : flight.Flight E) : Prop where
  length : after.fin_packet_len = before.fin_packet_len
  resent : after.fin_resent = before.fin_resent
  pending : after.retry_fin = true → before.retry_fin = true

theorem FlightFinFields.refl (table : flight.Flight E) : FlightFinFields table table :=
  ⟨rfl, rfl, id⟩

theorem FlightFinFields.trans {before middle after : flight.Flight E}
    (first : FlightFinFields before middle) (last : FlightFinFields middle after) :
    FlightFinFields before after :=
  ⟨last.length.trans first.length, last.resent.trans first.resent,
    fun pending => first.pending (last.pending pending)⟩

/-- A cancelled retry has no FIN repair pending. -/
theorem FlightFinFields.cancelled (table : flight.Flight E) :
    FlightFinFields table (flightCancelled table) :=
  ⟨rfl, rfl, fun pending => nomatch pending⟩

private theorem ensure_fin_fields {before after : flight.Flight E}
    (run : EnsureCapacity eR eM before after) : FlightFinFields before after := by
  cases run with
  | ready => exact .refl _
  | init _ resolved =>
    cases (flight_initialize_capacity_effect eR eM _ _).mp resolved <;> exact ⟨rfl, rfl, id⟩

theorem flight_discard_fin_fields {before after : flight.Flight E} {una : U64}
    (run : flight.Flight.discard_acked_groups eR eM before una = ok after) :
    FlightFinFields before after := by
  cases (flight_discard_acked_groups_effect eR eM before una after).mp run with
  | clear _ cleared =>
    rw [flight_clear_groups_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    exact ⟨rfl, rfl, id⟩
  | no_arena => exact ⟨rfl, rfl, id⟩
  | trim => exact ⟨rfl, rfl, id⟩

private theorem free_fin_fields {before after : flight.Flight E} {first size first1 : Usize}
    {after_ : Result Usize} {small : U64}
    (free : FreeRoom eR eM before first after_ size small (after, first1)) :
    FlightFinFields before after := by
  cases free with
  | drop _ _ _ dropped =>
    cases (flight_drop_small_effect eR eM before _ first _ small _).mp dropped <;>
      exact ⟨rfl, rfl, id⟩
  | keep => exact .refl _

theorem flight_replace_groups_fin_fields {before after : flight.Flight E} {first after_ : Usize}
    {parts : Slice flight.PacketRun}
    (run : flight.Flight.replace_groups eR eM before first after_ parts = ok after) :
    FlightFinFields before after := by
  obtain ⟨_, _, _, _, free, _, _, more, _, _, _, written⟩ :=
    (flight_replace_groups_effect eR eM before first after_ parts after).mp run
  refine ((free_fin_fields free).trans (free_fin_fields more)).trans ?_
  cases written with
  | overflow => exact ⟨rfl, rfl, fun pending => nomatch pending⟩
  | no_arena => exact .refl _
  | written _ _ _ _ _ _ _ reload => cases reload <;> exact ⟨rfl, rfl, id⟩

theorem flight_replace_packet_fin_fields {before after : flight.Flight E} {offset : Usize}
    {group : flight.PacketRun} {packet repaired : assemble.Run} {una : U64}
    (run : flight.Flight.replace_packet eR eM before offset group packet repaired una = ok after) :
    FlightFinFields before after := by
  match (flight_replace_packet_effect eR eM before offset group packet repaired una after).mp run with
  | .mk (replace_ok := replaced) .. => exact flight_replace_groups_fin_fields replaced

/-- `Flight::repaired` keeps the FIN fields or cancels the retry. -/
theorem flight_repaired_fin_fields {before after : flight.Flight E} {una start finish mss : U64}
    (run : flight.Flight.repaired eR eM before una start finish mss = ok after) :
    FlightFinFields before after := by
  have updated : ∀ {offset middle}, RepairedUpdate eR eM before una start finish offset middle →
      FlightFinFields before middle := by
    intro offset middle update
    match update with
    | .past_end .. => exact ⟨rfl, rfl, id⟩
    | .outside_packet .. => exact ⟨rfl, rfl, id⟩
    | .replaced (replace_ok := replaced) .. =>
      have step := flight_replace_packet_fin_fields replaced
      exact ⟨step.length, step.resent, step.pending⟩
  match (flight_repaired_effect eR eM before una start finish mss after).mp run with
  | .done (update := update) (cancel_ok := cancelled) .. =>
    rw [flight_cancel_retry_eq] at cancelled
    obtain rfl := Library.ok_inj cancelled
    exact (updated update).trans (.cancelled _)
  | .more (update := update) .. => exact updated update
  | .fin (update := update) .. => exact updated update

/-- `Flight::retransmitted` keeps the FIN fields or cancels the retry. -/
theorem flight_retransmitted_fin_fields {before after : flight.Flight E} {start finish una : U64}
    (run : flight.Flight.retransmitted eR eM before start finish una = ok after) :
    FlightFinFields before after := by
  match (flight_retransmitted_effect eR eM before start finish una after).mp run with
  | .empty .. => exact .refl _
  | .zero_cap (cap_step := capacity) (clear_ok := cleared) (cancel_ok := cancelled) .. =>
    rw [flight_clear_groups_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    rw [flight_cancel_retry_eq] at cancelled
    obtain rfl := Library.ok_inj cancelled
    exact (ensure_fin_fields capacity).trans ⟨rfl, rfl, fun pending => nomatch pending⟩
  | .replaced (cap_step := capacity) (discard_ok := discard) (replace_ok := replaced) .. =>
    have step := flight_replace_groups_fin_fields replaced
    exact ((ensure_fin_fields capacity).trans (flight_discard_fin_fields discard)).trans
      ⟨step.length, step.resent, step.pending⟩

/-- `Flight::record` keeps the FIN fields. -/
theorem flight_record_fin_fields {before after : flight.Flight E} {start finish una sentAt : U64}
    (run : flight.Flight.record eR eM before start finish una sentAt = ok after) :
    FlightFinFields before after := by
  cases (flight_record_effect eR eM before start finish una sentAt after).mp run with
  | extend => exact ⟨rfl, rfl, id⟩
  | append _ _ appended =>
    have grown {middle final : flight.Flight E} {packet : flight.PacketRun}
        {small : U64} (room : MakeRoom eR eM middle packet small final) : FlightFinFields middle final := by
      cases room with
      | drop _ dropped =>
        cases (flight_drop_small_effect eR eM middle _ _ _ _ _).mp dropped <;> exact ⟨rfl, rfl, id⟩
      | keep => exact .refl _
    cases (flight_append_group_effect eR eM before _ una after).mp appended with
    | full capacity discard room more =>
      exact ((ensure_fin_fields capacity).trans (flight_discard_fin_fields discard)).trans
        ((grown room).trans (grown more))
    | added capacity discard room more =>
      have kept := ((ensure_fin_fields capacity).trans (flight_discard_fin_fields discard)).trans
        ((grown room).trans (grown more))
      exact ⟨kept.length, kept.resent, kept.pending⟩

/-- The repair or resend stage of `Conn::sent` keeps the FIN fields. -/
theorem sent_repair_fin_fields {B : Type} {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {plan : output.Plan} {tracked : flight.Flight E}
    (run : SentRepairRun eR eM row plan tracked) : FlightFinFields row.flight tracked := by
  match run with
  | .repaired (repaired_ok := repaired) .. => exact flight_repaired_fin_fields repaired
  | .retransmitted (retrans_ok := resent) .. => exact flight_retransmitted_fin_fields resent
  | .skip .. => exact .refl _

/-- The record stage of `Conn::sent` keeps the FIN fields. -/
theorem sent_record_fin_fields {B : Type} {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row midway : conn.Conn B E} {plan : output.Plan} {dataEnd endSeq now : U64}
    {tracked : flight.Flight E}
    (run : SentFlightRecordRun eR eM row midway plan dataEnd endSeq now tracked) :
    FlightFinFields midway.flight tracked := by
  cases run with
  | kept => exact .refl _
  | recorded _ _ recorded => exact flight_record_fin_fields recorded

end TcpLayerFlight

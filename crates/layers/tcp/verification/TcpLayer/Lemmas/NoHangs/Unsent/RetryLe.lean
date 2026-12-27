import TcpLayer.Lemmas.Flight.RetryFields

/-! # The flight writers never reopen a path repair

`RetryLe f f'`: the table `f'` ends the path repair of `f` (`retry_end = 0`),
or keeps its end, moves its cursor `retry_at` on or keeps it, and owes the
FIN only if `f` did. `replace_groups`, `replace_packet`, `retransmitted`,
`record_fin`, `record` and `record_packet` keep the repair or end it;
`repaired` moves the cursor to the end of the repaired octets
(`crates/layers/tcp/src/flight.rs`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv TcpLayerFlight

set_option autoImplicit false

namespace TcpLayerNoHangs

/-- `f'` keeps or ends the path repair of `f`, its cursor moved on. -/
def RetryLe {E : Type _} (f f' : flight.Flight E) : Prop :=
  f'.retry_end = 0#u64 ∨
    (f'.retry_end = f.retry_end ∧ f.retry_at.val ≤ f'.retry_at.val ∧
      (f'.retry_fin = true → f.retry_fin = true))

theorem RetryLe.refl {E : Type _} (f : flight.Flight E) : RetryLe f f :=
  Or.inr ⟨rfl, le_refl _, id⟩

theorem RetryLe.trans {E : Type _} {f g h : flight.Flight E} (a : RetryLe f g) (b : RetryLe g h) :
    RetryLe f h := by
  rcases b with b0 | ⟨be, ba, bf⟩
  · exact Or.inl b0
  · rcases a with a0 | ⟨ae, aa, af⟩
    · exact Or.inl (be.trans a0)
    · exact Or.inr ⟨be.trans ae, le_trans aa ba, fun x => af (bf x)⟩

theorem RetryLe.of_fields {E : Type _} {f g : flight.Flight E} (h : FlightRetryFields f g) :
    RetryLe f g :=
  Or.inr ⟨h.upper, le_of_eq (congrArg UScalar.val h.cursor.symm), fun x => h.fin ▸ x⟩

/-- Fields kept, or the repair ended. -/
def RetryKept {E : Type _} (f f' : flight.Flight E) : Prop :=
  FlightRetryFields f f' ∨ f'.retry_end = 0#u64

theorem RetryKept.le {E : Type _} {f g : flight.Flight E} (h : RetryKept f g) : RetryLe f g := by
  rcases h with k | z
  · exact RetryLe.of_fields k
  · exact Or.inl z

private theorem cancel_end {E : Type _} {f out : flight.Flight E}
    (h : flight.Flight.cancel_retry f = ok out) : out.retry_end = 0#u64 := by
  rw [flight_cancel_retry_eq, Result.ok.injEq] at h
  rw [← h]

private theorem discard_acked_kept {E : Type _}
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

theorem replace_groups_kept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {first after_ : Usize} {parts : Slice flight.PacketRun} {una : U64}
    (h : flight.Flight.replace_groups eR eM f first after_ parts una = ok out) :
    RetryKept f out := by
  match (flight_replace_groups_effect eR eM f first after_ parts una out).mp h with
  | .overflow (cancel_ok := hcan) .. => exact Or.inr (cancel_end hcan)
  | .no_arena .. => exact Or.inl ⟨rfl, rfl, rfl⟩
  | .to_empty (clear_ok := hcl) .. =>
    rw [flight_clear_groups_eq, Result.ok.injEq] at hcl
    rw [← hcl]; exact Or.inl ⟨rfl, rfl, rfl⟩
  | .updated .. => exact Or.inl ⟨rfl, rfl, rfl⟩

theorem replace_packet_kept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {offset : Usize} {group : flight.PacketRun}
    {packet repaired : assemble.Run} {una : U64}
    (h : flight.Flight.replace_packet eR eM f offset group packet repaired una = ok out) :
    RetryKept f out := by
  match (flight_replace_packet_effect eR eM f offset group packet repaired una out).mp h with
  | .mk (replace_ok := hrep) .. => exact replace_groups_kept hrep

theorem retransmitted_kept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una : U64}
    (h : flight.Flight.retransmitted eR eM f start «end» una = ok out) :
    RetryKept f out := by
  match (flight_retransmitted_effect eR eM f start «end» una out).mp h with
  | .empty .. => exact Or.inl ⟨rfl, rfl, rfl⟩
  | .zero_cap (cancel_ok := hcan) .. => exact Or.inr (cancel_end hcan)
  | .replaced (cap_step := hc) (discard_ok := hd) (replace_ok := hrep) .. =>
    have k1 := hc.retry_fields.trans (discard_acked_kept hd)
    rcases replace_groups_kept hrep with k2 | z
    · exact Or.inl ⟨k2.upper.trans k1.upper, k2.cursor.trans k1.cursor, k2.fin.trans k1.fin⟩
    · exact Or.inr z

/-- `repaired` moves the cursor to `end`, keeping the end and the FIN, or ends the repair. -/
theorem repaired_fields {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {una start «end» mss : U64}
    (h : flight.Flight.repaired eR eM f una start «end» mss = ok out) :
    (out.retry_end = f.retry_end ∧ out.retry_at = «end» ∧
      (out.retry_fin = true → f.retry_fin = true)) ∨ out.retry_end = 0#u64 := by
  have hupd : ∀ {off f1}, RepairedUpdate eR eM f una start «end» off f1 →
      (f1.retry_end = f.retry_end ∧ f1.retry_at = «end» ∧ f1.retry_fin = f.retry_fin) ∨
        f1.retry_end = 0#u64 := by
    intro off f1 hu
    match hu with
    | .past_end .. => exact Or.inl ⟨rfl, rfl, rfl⟩
    | .outside_packet .. => exact Or.inl ⟨rfl, rfl, rfl⟩
    | .keep_groups .. => exact Or.inl ⟨rfl, rfl, rfl⟩
    | .replace_shifted (replace_ok := hrep) .. =>
      rcases replace_packet_kept hrep with k | z
      · exact Or.inl ⟨k.upper, k.cursor, k.fin⟩
      · exact Or.inr z
    | .replace_partial (replace_ok := hrep) .. =>
      rcases replace_packet_kept hrep with k | z
      · exact Or.inl ⟨k.upper, k.cursor, k.fin⟩
      · exact Or.inr z
    | .replace_small (replace_ok := hrep) .. =>
      rcases replace_packet_kept hrep with k | z
      · exact Or.inl ⟨k.upper, k.cursor, k.fin⟩
      · exact Or.inr z
  match (flight_repaired_effect eR eM f una start «end» mss out).mp h with
  | .done (cancel_ok := hcan) .. => exact Or.inr (cancel_end hcan)
  | .more (update := hu) (no_fin := nf) .. =>
    rcases hupd hu with ⟨e, a, _⟩ | z
    · exact Or.inl ⟨e, a, fun t => by rw [nf] at t; cases t⟩
    · exact Or.inr z
  | .fin (update := hu) .. =>
    rcases hupd hu with ⟨e, a, fn⟩ | z
    · exact Or.inl ⟨e, a, fun t => fn ▸ t⟩
    · exact Or.inr z

/-- `record_fin` keeps the repair, drops its FIN, or (finishing a repair) ends it. -/
theorem record_fin_le {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {packetLen : U64} {repaired : Bool}
    (h : flight.Flight.record_fin eR eM f packetLen repaired = ok out) :
    RetryLe f out ∧ (repaired = true → RetryKept f out) := by
  cases (flight_record_fin_effect eR eM f packetLen repaired out).mp h with
  | @mk ready capacity =>
    have k := capacity.retry_fields
    by_cases configured : ready.capacity = 0#usize
    · rw [flight_recorded_fin_without_capacity ready packetLen repaired configured]
      exact ⟨RetryLe.of_fields k, fun _ => Or.inl k⟩
    · cases repaired with
      | false =>
        rw [flight_recorded_fin_with_capacity ready packetLen configured]
        refine ⟨Or.inr ⟨k.upper, le_of_eq (congrArg UScalar.val k.cursor.symm), ?_⟩,
          fun hc => by cases hc⟩
        intro t; cases t
      | true =>
        rw [flight_recorded_fin_after_repair ready packetLen configured]
        have z : (flightCancelled { ready with fin_packet_len := packetLen }).retry_end = 0#u64 := rfl
        exact ⟨Or.inl z, fun _ => Or.inr z⟩

theorem record_packet_kept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una plen : U64}
    (h : flight.Flight.record_packet eR eM f start «end» una plen = ok out) :
    FlightRetryFields f out :=
  flight_record_packet_retry_fields h

theorem record_kept {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f out : flight.Flight E} {start «end» una : U64}
    (h : flight.Flight.record eR eM f start «end» una = ok out) :
    FlightRetryFields f out :=
  flight_record_retry_fields h

end TcpLayerNoHangs

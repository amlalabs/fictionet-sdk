import TcpLayer.Lemmas.Flight.Core

/-! # The packet table as a list of groups

`flightGroups` lists the groups of a table in order. `tail` is the last one; the arena
holds the others, so a write starts by storing `tail` at its place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

/-- The groups of a table, in order. -/
noncomputable def flightGroups (lw : PoolProofs.Lawful eR eM) (f : flight.Flight E) :
    List flight.PacketRun :=
  (List.range f.len.val).map (flightRunAt lw f)

@[simp] theorem flightGroups_length (f : flight.Flight E) :
    (flightGroups lw f).length = f.len.val := by
  simp [flightGroups]

theorem mem_flightGroups {f : flight.Flight E} {g : flight.PacketRun} :
    g ∈ flightGroups lw f ↔ ∃ i, i < f.len.val ∧ flightRunAt lw f i = g := by
  simp [flightGroups]

/-- Once `tail` is at its place in the arena, the ring lists the groups. -/
theorem flightGroups_spilled {f : flight.Flight E} {arena : E} (is_some : f.arena = some arena)
    (fits : f.len.val ≤ f.capacity.val) :
    flightGroups lw f = ((ringOf (lw.view arena) f.head.val f.capacity.val).set
      (f.len.val - 1) f.tail).take f.len.val := by
  apply List.ext_getElem (by simp [fits])
  intro i h1 h2
  have hi : i < f.len.val := by simpa using h1
  simp only [flightGroups, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_set, ringOf_getElem, flightRunAt, is_some]
  by_cases last : i + 1 = f.len.val
  · have : f.len.val - 1 = i := by omega
    simp only [last, this, ↓reduceIte]
  · have : f.len.val - 1 ≠ i := by omega
    simp only [last, this, ↓reduceIte]

/-- Groups that are all old ones, read as numbers. -/
theorem groupAt_of_run {before after : flight.Flight E}
    (runs : ∀ i, i < after.len.val → ∃ k, k < before.len.val ∧
      flightRunAt lw after i = flightRunAt lw before k) (i : Nat) (present : i < after.len.val) :
    ∃ k, k < before.len.val ∧ flightGroupAt lw after i = flightGroupAt lw before k := by
  obtain ⟨k, old, same⟩ := runs i present
  exact ⟨k, old, by simp only [flightGroupAt, same]⟩

/-- The clauses of `FlightWf` on groups, for every group of the list. -/
theorem _root_.TcpLayerTopInv.FlightWf.each {f : flight.Flight E}
    {iss una maxBound textBound : Nat} (h : FlightWf lw f iss una maxBound textBound)
    {g : flight.PacketRun} (present : g ∈ flightGroups lw f) :
    PacketGroupWf (g.start.val, g.end.val, g.packet_len.val) maxBound textBound ∧
      iss < g.start.val := by
  obtain ⟨i, hi, rfl⟩ := mem_flightGroups.mp present
  exact ⟨h.groups_wf i hi, h.groups_past_iss i hi⟩

theorem _root_.TcpLayerTopInv.FlightWf.ordered {f : flight.Flight E}
    {iss una maxBound textBound : Nat} (h : FlightWf lw f iss una maxBound textBound) :
    (flightGroups lw f).Pairwise fun a b => a.end.val ≤ b.start.val := by
  rw [flightGroups, List.pairwise_map]
  exact List.pairwise_lt_range.imp_of_mem fun _ hb lt =>
    h.groups_sorted _ _ lt (List.mem_range.mp hb)

/-- A table is well formed when its groups are, as a list. -/
theorem _root_.TcpLayerTopInv.FlightWf.of_groups {f : flight.Flight E}
    {iss una maxBound textBound : Nat} (cap : FlightCapWf lw f)
    (empty_tail : f.len.val = 0 → f.tail.packet_len.val = 0)
    (each : ∀ g ∈ flightGroups lw f,
      PacketGroupWf (g.start.val, g.end.val, g.packet_len.val) maxBound textBound ∧
        iss < g.start.val)
    (ordered : (flightGroups lw f).Pairwise fun a b => a.end.val ≤ b.start.val)
    (retry_end_le : f.retry_end.val ≤ maxBound)
    (retry_after_syn : f.retry_end.val ≠ 0 → iss < una)
    (fin_storage : f.fin_packet_len ≠ 0#u64 ∨ f.retry_fin = true → FlightStoresFin lw f) :
    FlightWf lw f iss una maxBound textBound where
  cap
  empty_tail
  groups_wf i hi := (each _ (mem_flightGroups.mpr ⟨i, hi, rfl⟩)).1
  groups_past_iss i hi := (each _ (mem_flightGroups.mpr ⟨i, hi, rfl⟩)).2
  groups_sorted i j lt hj := by
    have := List.pairwise_iff_getElem.mp ordered i j (by simp; omega) (by simpa using hj) lt
    simpa [flightGroups, flightGroupAt] using this
  retry_end_le
  retry_after_syn
  fin_storage

/-- The capacity clause of a table with a place for `len` groups. -/
theorem _root_.TcpLayerTopInv.FlightCapWf.of_room {f : flight.Flight E} {arena : E}
    (is_some : f.arena = some arena) (half : f.capacity.val = (lw.view arena).length / 2)
    (hhead : f.head.val < f.capacity.val) (fits : f.len.val ≤ f.capacity.val) :
    FlightCapWf lw f where
  cap_ok := by
    rw [is_some]
    exact Or.inr ⟨half, fun zero => by omega, fun _ => ⟨hhead, fits⟩⟩

end TcpLayerFlight

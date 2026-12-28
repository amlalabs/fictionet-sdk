import FictionetLayerTcp.Groups.flight_load
import FictionetLayerTcp.Groups.flight_store
import Library

/-! # `flight::load` and `flight::store`, the one place proofs read them

A packet group takes two runs of the arena: its range, then its packet length
and send time. `flightSlot` is the group at a place and `flightStored` the runs
after one is written. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The packet group at `place`. -/
def flightSlot (runs : List assemble.Run) (place : Nat) : flight.PacketRun :=
  let range := runs.getD (2 * place) { start := 0#u64, «end» := 0#u64 }
  let packets := runs.getD (2 * place + 1) { start := 0#u64, «end» := 0#u64 }
  { start := range.start, «end» := range.end, packet_len := packets.start, sent_at := packets.end }

/-- The runs with `group` at `place`. -/
def flightStored (runs : List assemble.Run) (place : Nat) (group : flight.PacketRun) :
    List assemble.Run :=
  (runs.set (2 * place) { start := group.start, «end» := group.end }).set (2 * place + 1)
    { start := group.packet_len, «end» := group.sent_at }

@[simp] theorem flightStored_length (runs : List assemble.Run) (place : Nat)
    (group : flight.PacketRun) : (flightStored runs place group).length = runs.length := by
  simp [flightStored]

theorem flightSlot_stored_self {runs : List assemble.Run} {place : Nat} (group : flight.PacketRun)
    (room : 2 * place + 1 < runs.length) :
    flightSlot (flightStored runs place group) place = group := by
  have before : 2 * place < runs.length := by omega
  simp [flightSlot, flightStored, List.getD_eq_getElem?_getD, room, before]

theorem flightSlot_stored_of_ne {runs : List assemble.Run} {place other : Nat}
    (group : flight.PacketRun) (ne : other ≠ place) :
    flightSlot (flightStored runs place group) other = flightSlot runs other := by
  have h1 : 2 * place ≠ 2 * other := by omega
  have h2 : 2 * place ≠ 2 * other + 1 := by omega
  have h3 : 2 * place + 1 ≠ 2 * other := by omega
  have h4 : 2 * place + 1 ≠ 2 * other + 1 := by omega
  simp [flightSlot, flightStored, List.getD_eq_getElem?_getD, h2, h3, ne.symm]

private theorem index_usize_eq_ok {s : Slice assemble.Run} {i : Usize} {x : assemble.Run} :
    Slice.index_usize s i = ok x ↔ i.val < s.length ∧ s.val[i.val]? = some x := by
  unfold Slice.index_usize
  cases h : s.val[i.val]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    simp
  | some y =>
    obtain ⟨room, _⟩ := List.getElem?_eq_some_iff.mp h
    simp [room]

private theorem update_eq_ok {s out : Slice assemble.Run} {i : Usize} {x : assemble.Run} :
    Slice.update s i x = ok out ↔ i.val < s.length ∧ out.val = s.val.set i.val x := by
  unfold Slice.update
  cases h : s.val[i.val]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    simp [Nat.not_lt.mpr this]
  | some y =>
    obtain ⟨room, _⟩ := List.getElem?_eq_some_iff.mp h
    simp only [Result.ok.injEq, Slice.eq_iff, Slice.from_val, Slice.length, room, true_and]
    exact eq_comm

private theorem update_ok_of_lt {s : Slice assemble.Run} {i : Usize} (x : assemble.Run)
    (room : i.val < s.length) : ∃ out, Slice.update s i x = ok out :=
  ⟨s.set i x, update_eq_ok.mpr ⟨room, by simp⟩⟩

private theorem places {groups : Slice assemble.Run} {place : Usize}
    (room : 2 * place.val + 1 < groups.length) :
    ∃ i j : Usize, 2#usize * place = ok i ∧ i.val = 2 * place.val ∧
      i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have fits : groups.length ≤ Usize.max := by scalar_tac
  obtain ⟨i, hi, vi⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := 2#usize) (y := place) (by scalar_tac))
  obtain ⟨j, hj, vj⟩ := Library.usize_add_ok i 1#usize (by scalar_tac)
  exact ⟨i, j, hi, by simpa using vi, hj, vj⟩

/-- The effect lemma of `flight::load`, the only proof that unfolds it. -/
theorem flight_load_effect (groups : Slice assemble.Run) (place : Usize)
    (out : flight.PacketRun) :
    flight.load groups place = ok out ↔
      2 * place.val + 1 < groups.length ∧ out = flightSlot groups.val place.val := by
  constructor
  · intro run
    unfold flight.load at run
    obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
    obtain ⟨range, hr, run⟩ := Library.bind_ok_inv run
    obtain ⟨j, hj, run⟩ := Library.bind_ok_inv run
    obtain ⟨packets, hp, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have vi : i.val = 2 * place.val := Library.mul_val hi
    have vj : j.val = i.val + 1 := Library.add_val hj
    obtain ⟨ri, er⟩ := index_usize_eq_ok.mp hr
    obtain ⟨rj, ep⟩ := index_usize_eq_ok.mp hp
    rw [vj, vi] at rj ep
    rw [vi] at er
    exact ⟨rj, by simp [flightSlot, List.getD_eq_getElem?_getD, er, ep]⟩
  · rintro ⟨room, rfl⟩
    obtain ⟨i, j, hi, vi, hj, vj⟩ := places room
    have r1 : i.val < groups.length := by omega
    have r2 : j.val < groups.length := by omega
    have h1 := index_usize_eq_ok.mpr ⟨r1, List.getElem?_eq_getElem r1⟩
    have h2 := index_usize_eq_ok.mpr ⟨r2, List.getElem?_eq_getElem r2⟩
    have r1' : 2 * place.val < groups.val.length := by rw [← vi]; exact r1
    have r2' : 2 * place.val + 1 < groups.val.length := room
    simp [flight.load, hi, hj, h1, h2, flightSlot, List.getD_eq_getElem?_getD, r1', r2', vi, vj]

/-- The effect lemma of `flight::store`, the only proof that unfolds it. -/
theorem flight_store_effect (groups : Slice assemble.Run) (place : Usize)
    (group : flight.PacketRun) (out : Slice assemble.Run) :
    flight.store groups place group = ok out ↔
      2 * place.val + 1 < groups.length ∧ out.val = flightStored groups.val place.val group := by
  constructor
  · intro run
    unfold flight.store at run
    obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, hr, run⟩ := Library.bind_ok_inv run
    obtain ⟨j, hj, run⟩ := Library.bind_ok_inv run
    have vi : i.val = 2 * place.val := Library.mul_val hi
    have vj : j.val = i.val + 1 := Library.add_val hj
    obtain ⟨_, em⟩ := update_eq_ok.mp hr
    obtain ⟨rj, eo⟩ := update_eq_ok.mp run
    rw [vj, vi] at rj eo
    rw [vi] at em
    refine ⟨?_, by rw [eo, em]; rfl⟩
    simpa [Slice.length, em] using rj
  · rintro ⟨room, same⟩
    obtain ⟨i, j, hi, vi, hj, vj⟩ := places room
    obtain ⟨mid, hm⟩ := update_ok_of_lt (s := groups) (i := i)
      { start := group.start, «end» := group.end } (by omega)
    obtain ⟨_, em⟩ := update_eq_ok.mp hm
    have second : Slice.update mid j { start := group.packet_len, «end» := group.sent_at } = ok out :=
      update_eq_ok.mpr ⟨by simpa [Slice.length, em, vj, vi] using room, by
        rw [same, em, vj, vi]; rfl⟩
    simp only [flight.store, hi, bind_ok, hm, hj, second]

/-- A group is stored wherever its two runs are. -/
theorem flight_store_total {groups : Slice assemble.Run} {place : Usize} (group : flight.PacketRun)
    (room : 2 * place.val + 1 < groups.length) : ∃ out, flight.store groups place group = ok out := by
  obtain ⟨i, j, _, vi, _, vj⟩ := places room
  exact ⟨(groups.set i { start := group.start, «end» := group.end }).set j
      { start := group.packet_len, «end» := group.sent_at },
    (flight_store_effect groups place group _).mpr ⟨room, by simp [flightStored, vi, vj]⟩⟩

end TcpEffect

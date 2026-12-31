import TcpLayer.Lemmas.Flight.Table
import TcpLayer.Effect.Flight.MoveTo

/-! # `Flight::move_to` keeps the packets

The groups, the last one, and the marks of a path retry are the same after a move; only the place
they are stored at is another. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

/-- `after` holds the packets of `before`, maybe at another place. -/
structure Moved (lw : PoolProofs.Lawful eR eM) (before after : flight.Flight E) : Prop where
  cap : FlightCapWf lw after
  runs : ∀ i, i < before.len.val → flightRunAt lw after i = flightRunAt lw before i
  fin_storage : FlightStoresFin lw before → FlightStoresFin lw after
  marks : after = { before with
    arena := after.arena, capacity := after.capacity, head := after.head }

theorem Moved.refl {f : flight.Flight E} (cap : FlightCapWf lw f) : Moved lw f f :=
  ⟨cap, fun _ _ => rfl, id, rfl⟩

/-- A moved table is as well formed as it was. -/
theorem Moved.wf {before after : flight.Flight E} (moved : Moved lw before after)
    {iss una maxBound textBound : Nat} (wf : FlightWf lw before iss una maxBound textBound) :
    FlightWf lw after iss una maxBound textBound := by
  have len : after.len = before.len := by rw [moved.marks]
  have tail : after.tail = before.tail := by rw [moved.marks]
  have retry : after.retry_end = before.retry_end := by rw [moved.marks]
  have fin : after.fin_packet_len = before.fin_packet_len ∧ after.retry_fin = before.retry_fin := by
    rw [moved.marks]; exact ⟨rfl, rfl⟩
  refine wf.of_groups_from moved.cap (by rw [len, tail]; exact wf.empty_tail) id
    (fun i hi => by rwa [len] at hi) (fun _ _ lt _ => lt) (fun i hi => ?_)
    (by rw [retry]; exact wf.retry_end_le) (by rw [retry]; exact wf.retry_after_syn)
    (by rw [fin.1, fin.2]; exact fun tracked => moved.fin_storage (wf.fin_storage tracked))
  rw [len] at hi
  simp only [flightGroupAt, moved.runs i hi, id]

/-- The copy puts the first groups of the ring at the first places. -/
private theorem copies {capacity head len : Usize} {groups places : Slice assemble.Run}
    (hhead : len.val ≠ 0 → head.val < capacity.val) (fits : len.val ≤ capacity.val)
    (stored : 2 * capacity.val ≤ groups.length) (room : 2 * len.val ≤ places.length) :
    ∀ (d : Nat) (at_ : Usize) (now : Slice assemble.Run), len.val - at_.val ≤ d →
      at_.val ≤ len.val → now.length = places.length →
      (∀ i, i < at_.val → flightSlot now.val i = flightSlot groups.val ((head.val + i) % capacity.val)) →
      ∃ out, Loop.LoopFold len (MoveGroup capacity head groups) at_ now out ∧
        out.length = places.length ∧
        ∀ i, i < len.val → flightSlot out.val i = flightSlot groups.val ((head.val + i) % capacity.val) := by
  intro d
  induction d with
  | zero =>
    intro at_ now hd le same done
    have ended : at_.val = len.val := by omega
    exact ⟨now, .done (Nat.not_lt.mpr (by omega)), same, by rwa [ended] at done⟩
  | succ d ih =>
    intro at_ now hd le same done
    by_cases more : at_ < len
    · have lt : at_.val < len.val := more
      have bound := usize_le_max len
      obtain ⟨place, hplace, hload⟩ := ring_load (runs := groups) (offset := at_)
        (hhead (by omega)) stored (by omega)
      rw [ringOf_getElem] at hload
      have free : 2 * at_.val + 1 < now.length := by omega
      obtain ⟨next, hstore⟩ := flight_store_total
        (flightSlot groups.val ((head.val + at_.val) % capacity.val)) free
      obtain ⟨_, written⟩ := (flight_store_effect _ _ _ _).mp hstore
      obtain ⟨at', hat, vat⟩ := Library.usize_add_ok at_ 1#usize (by simp; omega)
      have vat' : at'.val = at_.val + 1 := by simpa using vat
      obtain ⟨out, rounds, rest⟩ := ih at' next (by omega) (by omega)
        (by simp only [Slice.length, written, flightStored_length]; exact same) (by
          intro i hi
          rw [written]
          by_cases this : i = at_.val
          · rw [this, flightSlot_stored_self _ free]
          · rw [flightSlot_stored_of_ne _ this, done i (by omega)])
      exact ⟨out, .step more (.mk hplace hload hstore) hat rounds, rest⟩
    · have ended : at_.val = len.val := by change ¬ at_.val < len.val at more; omega
      exact ⟨now, .done more, same, by rwa [ended] at done⟩

/-- `Flight::move_to` answers, and moves the packets. -/
theorem flight_move_to_total {f : flight.Flight E} (cap : FlightCapWf lw f) (larger : E) :
    ∃ after, flight.Flight.move_to eR eM f larger = ok after ∧ Moved lw f after := by
  simp only [flight_move_to_effect]
  have href := lw.as_ref larger
  obtain ⟨capacity, hhalf, vhalf⟩ := UScalar.div_spec (x := (lw.view larger).len) (y := 2#usize)
    (by decide)
  have half : capacity.val = (lw.view larger).length / 2 := by simpa using vhalf
  by_cases small : capacity ≤ f.capacity
  · exact ⟨f, .no_more href hhalf small, .refl cap⟩
  cases ha : f.arena with
  | none => exact ⟨f, .no_arena href hhalf small ha, .refl cap⟩
  | some arena =>
    have more : f.capacity.val < capacity.val := Nat.lt_of_not_le small
    have ring := cap.cap_ok
    simp only [ha] at ring
    have ring' : f.capacity.val = (lw.view arena).length / 2 ∧
        (f.len.val ≠ 0 → f.head.val < f.capacity.val) ∧ f.len.val ≤ f.capacity.val := by
      rcases ring with ⟨lazy, _⟩ | ⟨size, empty, some_⟩
      · have := usize_le_max capacity
        rw [lazy] at more
        simp [core.num.Usize.MAX] at more
        scalar_tac
      · refine ⟨size, fun _ => ?_, cap.len_le_cap⟩
        by_cases zero : f.capacity.val = 0
        · have := empty zero; omega
        · exact (some_ (by omega)).1
    obtain ⟨size, hhead, fits⟩ := ring'
    obtain ⟨back, hmut, hback⟩ := lw.as_mut larger
    obtain ⟨places, rounds, same, copied⟩ := copies (head := f.head) (places := lw.view larger)
      hhead fits (groups := lw.view arena) (by omega) (by omega) f.len.val 0#usize (lw.view larger)
      (by simp) (by simp) rfl (fun i hi => by simp at hi)
    have view := hback places same
    refine ⟨_, .moved href hhalf small ha (lw.as_ref arena) hmut rounds,
      .of_room rfl (by rw [view, same]; exact half) (by simp; omega) (by dsimp only; omega),
      fun i hi => ?_, fun _ => ?_, rfl⟩
    · simp only [flightRunAt, ha, view]
      split
      · rfl
      · have place : ((0#usize).val + i) % capacity.val = i := by
          rw [show (0#usize).val = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        exact (congrArg _ place).trans (copied i hi)
    · simp only [FlightStoresFin, view, same]
      omega

end TcpLayerFlight

import TcpLayer.Lemmas.Flight.AlikeSent
import TcpLayer.Lemmas.Flight.Grown

/-! # A table that grows holds what the full one does, while the memory gives what is asked for

A connection on a heap starts with a small table of sent packets. Next to it stands the table of all the places its
send buffer can need, which a connection on fixed memory has from the start. `KeepsUp` says that the two hold the
same packets, with the same marks, and that the small one has the places for what the next segment adds. A segment and
the growth after it keep it (`KeepsUp.sent`), and so do an ACK and a retry for a smaller path, since neither adds a
group (`Alike.acknowledge_retry`, `Alike.begin_retry`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Storage
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

section
variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {one two : flight.Flight E} {size most : Nat}

/-- `one`, a table of `size` places that grows, has the packets of `two`, which has all `most` places, and room for
what a segment adds. -/
structure KeepsUp (lw : PoolProofs.Lawful eR eM) (size most : Nat) (one two : flight.Flight E) : Prop where
  alike : Alike lw size most 5 one two
  start : 5 ≤ size ∨ size = most
  le : size ≤ most

/-- Two tables just made keep up. -/
theorem KeepsUp.new {small full : E} (start : 5 ≤ (lw.view small).length / 2 ∨ (lw.view small).length = (lw.view full).length)
    (le : (lw.view small).length ≤ (lw.view full).length) :
    KeepsUp lw ((lw.view small).length / 2) ((lw.view full).length / 2) (flightNew (some small)) (flightNew (some full)) := by
  refine ⟨⟨.of_new lw _, .of_new lw _, fun i none_ => absurd none_ (Nat.not_lt_zero i), rfl, rfl, rfl, ?_⟩,
    start.imp_right fun same => by rw [same], Nat.div_le_div_right le⟩
  rcases start with some_ | same
  · exact .inr ⟨(Nat.zero_add 5).le.trans some_, (Nat.zero_add 5).le.trans (some_.trans (Nat.div_le_div_right le))⟩
  · exact .inl (by rw [same])

/-- A table counts its places, or it is empty and has not looked at its memory. -/
private theorem counted_or_empty {f : flight.Flight E} (cap : FlightCapWf lw f) :
    Counted lw f ∨ f.capacity = core.num.Usize.MAX ∧ f.len.val = 0 := by
  have wf := cap.cap_ok
  simp only [Counted, flightPlaces]
  cases is_some : f.arena with
  | none => rw [is_some] at wf; exact .inl wf.1
  | some arena => rw [is_some] at wf; exact wf.symm.imp (·.1) fun lazy => ⟨lazy.1, lazy.2.2⟩

/-- A larger table takes the packets, and its places count. -/
private theorem moved_places {f after : flight.Flight E} {larger : E} (cap : FlightCapWf lw f)
    (run : flight.Flight.move_to eR eM f larger = ok after) (more : f.capacity.val < (lw.view larger).length / 2)
    (counted : Counted lw f) (some_ : 0 < f.capacity.val) :
    Moved lw f after ∧ flightPlaces lw after = (lw.view larger).length / 2 := by
  obtain ⟨_, run', moved⟩ := flight_move_to_total (eR := eR) (eM := eM) cap larger
  cases Library.ok_inj (run'.symm.trans run)
  refine ⟨moved, ?_⟩
  have halved {runs : Slice assemble.Run} {capacity : Usize} (read : eR.as_ref larger = ok runs)
      (half_ok : runs.len / 2#usize = ok capacity) : capacity.val = (lw.view larger).length / 2 := by
    cases Library.ok_inj ((lw.as_ref larger).symm.trans read)
    obtain ⟨_, again, same⟩ := UScalar.div_spec (x := Slice.len (lw.view larger)) (y := 2#usize) (by decide)
    cases Library.ok_inj (again.symm.trans half_ok)
    simpa [Slice.len, Slice.length] using same
  cases (flight_move_to_effect ..).mp run with
  | no_more read half_ok small => have := halved read half_ok; exact absurd more (by scalar_tac)
  | no_arena _ _ _ none_ => simp only [Counted, flightPlaces, none_] at counted; omega
  | moved read half_ok =>
    have now := halved read half_ok
    rcases moved.cap.cap_ok with ⟨lazy, _⟩ | ⟨known, _⟩
    · dsimp only at lazy; rw [lazy] at now; scalar_tac
    · exact known.symm.trans now

end

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The memory gives every table of sent packets that is asked of it. -/
def GivesMore (laws : TcpStorageLaws mem) : Prop :=
  ∀ rows runs, ∃ larger rows', mem.more_sent rows runs = ok (some larger, rows') ∧
    ((runsLaw laws).view larger).length = runs.val

/-- **The table keeps up with the full one over a segment and the growth after it**, while the memory gives what is
asked of it. `row` sends the segment `s.built`, and `s` is the host with that done. -/
theorem KeepsUp.sent (laws : TcpStorageLaws mem) (gives : GivesMore laws) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row after after' : conn.Conn Bf Rn} {other : flight.Flight Rn} {now : U64} {size iss una maxBound textBound : Nat}
    {bytes : Usize}
    (wf : FlightWf (runsLaw laws) row.flight iss una maxBound textBound)
    (buffer : ring.Ring.capacity mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      after.send_buffer = ok bytes)
    (keeps : KeepsUp (runsLaw laws) size (bytes.val / 17 + 2) row.flight other)
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built now = ok after)
    (sent' : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst { row with flight := other }
      s.built now = ok after')
    (here : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some after))
    (grow : Tcp.grow_sent mem s (.Row at_) = ok s') :
    ∃ size' flight, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
        ok (some { after with flight }) ∧ KeepsUp (runsLaw laws) size' (bytes.val / 17 + 2) flight after'.flight := by
  have alike := Alike.sent keeps.alike wf sent sent'
  have cap := alike.cap
  have le := keeps.le
  -- What stands after the segment, when the table stays as it is.
  have stays (room : after.flight.len.val + 5 ≤ size ∨ size = bytes.val / 17 + 2) :
      KeepsUp (runsLaw laws) size (bytes.val / 17 + 2) after.flight after'.flight := by
    have alike : Alike (runsLaw laws) size (bytes.val / 17 + 2) 0 after.flight after'.flight := by
      split at alike <;> exact alike.weaken (by omega)
    exact ⟨{ alike with room := room.elim (fun free => .inr ⟨free, by omega⟩) (fun same => .inl same.symm) }, keeps.start, le⟩
  have unchanged (room : after.flight.len.val + 5 ≤ size ∨ size = bytes.val / 17 + 2) :
      ∃ size' flight, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
        ok (some { after with flight }) ∧ KeepsUp (runsLaw laws) size' (bytes.val / 17 + 2) flight after'.flight :=
    ⟨size, after.flight, here, stays room⟩
  rw [Tcp.grow_sent_eq] at grow
  split at grow
  · simp only [here, bind_ok, flight_is_short_eq cap.len_le_cap] at grow
    split at grow
    · next short =>
      have short : after.flight.capacity.val - after.flight.len.val < 5 := by simpa using short
      have counted : Counted (runsLaw laws) after.flight :=
        (counted_or_empty cap).resolve_right fun lazy => by rw [lazy.1, lazy.2] at short; scalar_tac
      have held : after.flight.capacity.val = size := counted.trans alike.places
      obtain ⟨most, most_ok, vmost⟩ := TcpTop.flight_runs_for_val bytes
      obtain ⟨_, more_ok, sizes⟩ := flight_more_runs_total mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst after.flight most
      simp only [Tcp.move_sent_eq, here, bind_ok, buffer, most_ok, more_ok] at grow
      rcases sizes with ⟨rfl, all⟩ | ⟨less, runs, rfl, vruns⟩
      · obtain rfl := Library.ok_inj grow
        exact unchanged (.inr (by omega))
      · obtain ⟨larger, rows, given, view⟩ := gives s.rows runs
        obtain ⟨_, rows', given', same⟩ := laws.more s.rows runs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (given.symm.trans given'))
        obtain ⟨found, put, read, edit⟩ := laws.read_row_mut rows at_
        obtain rfl := Library.ok_inj ((read.symm.trans (same.row at_)).trans here)
        simp only [given, bind_ok, uncurry_apply_pair, edit] at grow
        obtain ⟨flight, move, grow⟩ := Library.bind_ok_inv grow
        obtain rfl := Library.ok_inj grow
        have start := keeps.start
        have fits := cap.len_le_cap
        have larger_is : ((runsLaw laws).view larger).length / 2 =
            if most.val / 4 < size then bytes.val / 17 + 2 else 2 * size := by
          rw [view, vruns, held]; split <;> omega
        obtain ⟨moved, places⟩ := moved_places cap move (by rw [larger_is]; split <;> omega) counted (by omega)
        rw [larger_is] at places
        have len : flight.len = after.flight.len := by rw [moved.marks]
        have written := (laws.write_row_mut rows at_ after put edit { after with flight }).2 at_
        refine ⟨_, flight, by simpa using written, ⟨moved.cap, alike.cap', fun i inside => ?_, ?_, places, alike.places', ?_⟩, ?_, ?_⟩
        · rw [len] at inside
          rw [alike.runs i inside, moved.runs i inside]
        · rw [alike.marks, moved.marks]
        · rw [len]; split <;> omega
        · split <;> omega
        · split <;> omega
    · next free =>
      have free : 5 ≤ after.flight.capacity.val - after.flight.len.val := by simpa using free
      obtain rfl := Library.ok_inj grow
      rcases counted_or_empty cap with counted | lazy
      · have := counted.trans alike.places
        exact unchanged (.inl (by omega))
      · exact unchanged (keeps.start.imp_left fun _ => by omega)
  · next none_ =>
    obtain rfl := Library.ok_inj grow
    rw [ite_eq_left (UScalar.eq_of_val_eq (by simpa using none_))] at alike
    exact unchanged (alike.room.symm.imp (fun both => by omega) Eq.symm)

end TcpLayerFlight

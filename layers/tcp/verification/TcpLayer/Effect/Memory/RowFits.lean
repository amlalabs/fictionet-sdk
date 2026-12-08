import FictionetLayerTcp.Groups.memory_Layout
import Library
import TcpLayer.Effect.Memory.MaxHalf

/-! The effects of checking a row's receive and send capacities, receive
window scale, and run table capacities. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

structure RowFitsBounds (lay : memory.Layout) (rx tx : Usize) : Prop where
  recv_min : lay.receive_bytes ≤ rx
  recv_max : rx ≤ maxHalf
  send_min : lay.send_bytes ≤ tx
  send_max : tx ≤ maxHalf

private theorem rowFitsBounds_iff (lay : memory.Layout) (rx tx : Usize) :
    RowFitsBounds lay rx tx ↔
      ¬ ((((rx < lay.receive_bytes) || (rx > maxHalf)) || (tx < lay.send_bytes)) || (tx > maxHalf)) = true := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
  exact ⟨fun h => ⟨⟨⟨h.recv_min, h.recv_max⟩, h.send_min⟩, h.send_max⟩,
    fun ⟨⟨⟨recvMin, recvMax⟩, sendMin⟩, sendMax⟩ =>
      { recv_min := recvMin, recv_max := recvMax, send_min := sendMin, send_max := sendMax }⟩

structure RowFitsCapacities {B : Type} (bR : core.convert.AsRef B (Slice U8))
    (bM : core.convert.AsMut B (Slice U8)) {E : Type} (row : conn.Conn B E)
    (rx tx : Usize) : Prop where
  recv_read : ring.Ring.capacity bR bM row.recv_buffer = ok rx
  send_read : ring.Ring.capacity bR bM row.send_buffer = ok tx

structure RowFitsShifts (lay : memory.Layout) (rx : Usize) (actual requested : U8) : Prop where
  actual_read : output.shift_for rx = ok actual
  requested_read : output.shift_for lay.receive_bytes = ok requested

inductive RowFitsRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (lay : memory.Layout) : Bool → Prop
  | buffers {rx tx} (capacities : RowFitsCapacities bR bM row rx tx)
      (outside : ¬ RowFitsBounds lay rx tx) :
      RowFitsRun bR bM eR eM row lay false
  | scale {rx tx actual requested} (capacities : RowFitsCapacities bR bM row rx tx)
      (bounds : RowFitsBounds lay rx tx) (shifts : RowFitsShifts lay rx actual requested)
      (different : actual ≠ requested) :
      RowFitsRun bR bM eR eM row lay false
  | runs {rx tx scale early sacked out} (capacities : RowFitsCapacities bR bM row rx tx)
      (bounds : RowFitsBounds lay rx tx) (shifts : RowFitsShifts lay rx scale scale)
      (early_read : assemble.Runs.capacity eR eM row.early = ok early)
      (sacked_read : assemble.Runs.capacity eR eM row.sacked = ok sacked)
      (result : out = ((early ≥ lay.early) && (sacked ≥ lay.runs))) :
      RowFitsRun bR bM eR eM row lay out

theorem row_fits_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (lay : memory.Layout) (out : Bool) :
    memory.row_fits bR bM eR eM row lay = ok out ↔ RowFitsRun bR bM eR eM row lay out := by
  unfold memory.row_fits
  constructor
  · intro run
    obtain ⟨rx, recvRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨tx, sendRead, run⟩ := Library.bind_ok_inv run
    rw [max_half_eq, bind_ok] at run
    have capacities : RowFitsCapacities bR bM row rx tx :=
      { recv_read := recvRead, send_read := sendRead }
    split at run
    · rename_i bad
      cases Library.ok_inj run
      exact .buffers (capacities := capacities)
        (outside := fun good => (rowFitsBounds_iff lay rx tx).mp good bad)
    · rename_i good
      have bounds := (rowFitsBounds_iff lay rx tx).mpr good
      obtain ⟨actual, actualRead, run⟩ := Library.bind_ok_inv run
      obtain ⟨requested, requestedRead, run⟩ := Library.bind_ok_inv run
      have shifts : RowFitsShifts lay rx actual requested :=
        { actual_read := actualRead, requested_read := requestedRead }
      split at run
      · rename_i diff
        cases Library.ok_inj run
        exact .scale (capacities := capacities) (bounds := bounds) (shifts := shifts)
          (different := bne_iff_ne.mp diff)
      · rename_i same
        have equal : actual = requested := by simpa only [bne_iff_ne, not_not] using same
        subst requested
        obtain ⟨_, earlyRead, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, sackedRead, run⟩ := Library.bind_ok_inv run
        exact .runs (capacities := capacities) (bounds := bounds) (shifts := shifts)
          (early_read := earlyRead) (sacked_read := sackedRead) (result := (Library.ok_inj run).symm)
  · intro run
    match run with
    | .buffers (capacities := capacities) (outside := outside) =>
      rw [capacities.recv_read, bind_ok, capacities.send_read, bind_ok, max_half_eq, bind_ok]
      have bad := not_imp_not.mpr (rowFitsBounds_iff lay _ _).mpr outside
      simp only [not_not] at bad
      simp only [bad, ↓reduceIte]
    | .scale (capacities := capacities) (bounds := bounds) (shifts := shifts)
        (different := different) =>
      rw [capacities.recv_read, bind_ok, capacities.send_read, bind_ok, max_half_eq, bind_ok]
      simp only [(rowFitsBounds_iff lay _ _).mp bounds, ↓reduceIte, shifts.actual_read,
        shifts.requested_read, bind_ok, bne_iff_ne.mpr different, Bool.false_eq_true]
    | .runs (capacities := capacities) (bounds := bounds) (shifts := shifts)
        (early_read := earlyRead) (sacked_read := sackedRead) (result := result) =>
      rw [capacities.recv_read, bind_ok, capacities.send_read, bind_ok, max_half_eq, bind_ok]
      simp only [(rowFitsBounds_iff lay _ _).mp bounds, ↓reduceIte, shifts.actual_read,
        shifts.requested_read, bind_ok, bne_self_eq_false, Bool.false_eq_true, earlyRead, sackedRead, result]

end TcpEffect

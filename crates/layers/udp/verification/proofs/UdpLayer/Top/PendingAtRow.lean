import RfcFormUdp.ResolutionForm
import Library

/-! # The pending packets of one socket

A run keeps its pending packets in one list, each with the row of its socket (`pendingAtRow`). -/

open Aeneas Aeneas.Std Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

/-- The queue of one socket, in the order its datagrams entered UDP. -/
def pendingAtRow (i : Usize) (tagged : List (Usize × PendingSend)) : List PendingSend :=
  tagged.filterMap fun entry => if entry.1 = i then some entry.2 else none

/-- The occurrences of a socket's queue, each changed by `f`. -/
theorem pendingAtRow_map (i : Usize) (f : PendingSend → PendingSend)
    (tagged : List (Usize × PendingSend)) :
    pendingAtRow i (tagged.map (fun entry => (entry.1, f entry.2))) =
      (pendingAtRow i tagged).map f := by
  unfold pendingAtRow
  induction tagged with
  | nil => rfl
  | cons entry rest ih =>
    by_cases selected : entry.1 = i
    · simpa [selected] using congrArg (List.cons (f entry.2)) ih
    · simpa [selected] using ih

theorem mem_pendingAtRow {i : Usize} {tagged : List (Usize × PendingSend)} {packet : PendingSend} :
    packet ∈ pendingAtRow i tagged ↔ (i, packet) ∈ tagged := by
  simp [pendingAtRow, List.mem_filterMap]

theorem pendingAtRow_append (i : Usize) (earlier later : List (Usize × PendingSend)) :
    pendingAtRow i (earlier ++ later) = pendingAtRow i earlier ++ pendingAtRow i later :=
  List.filterMap_append

theorem pendingAtRow_cons (i j : Usize) (packet : PendingSend) (rest : List (Usize × PendingSend)) :
    pendingAtRow j ((i, packet) :: rest) = if j = i then packet :: pendingAtRow j rest else pendingAtRow j rest := by
  by_cases this_ : j = i
  · simp [pendingAtRow, this_]
  · simp [pendingAtRow, this_, Ne.symm this_]

/-- The packet at a place in a socket's queue comes from its occurrence in the
tagged history. Equal packets of other sockets cannot select that occurrence. -/
theorem pendingAtRow_split {i : Usize} {tagged : List (Usize × PendingSend)} {packet : PendingSend} {place : Nat}
    (here : (pendingAtRow i tagged)[place]? = some packet) :
    ∃ earlier later, tagged = earlier ++ (i, packet) :: later ∧ (pendingAtRow i earlier).length = place := by
  induction tagged generalizing place with
  | nil => cases here
  | cons entry rest ih =>
    obtain ⟨j, first⟩ := entry
    rw [pendingAtRow_cons] at here
    by_cases this_ : i = j
    · subst j
      rw [ite_eq_left rfl] at here
      cases place with
      | zero => exact ⟨[], rest, by rw [Option.some.inj here]; rfl, rfl⟩
      | succ place =>
        obtain ⟨earlier, later, split, length⟩ := ih here
        exact ⟨(i, first) :: earlier, later, by rw [split]; rfl, by simp [pendingAtRow_cons, length]⟩
    · rw [ite_eq_right this_] at here
      obtain ⟨earlier, later, split, length⟩ := ih here
      exact ⟨(j, first) :: earlier, later, by rw [split]; rfl, by simp [pendingAtRow_cons, this_, length]⟩

/-- Without that occurrence, the socket's queue is without the packet. -/
theorem pendingAtRow_erased {i : Usize} {earlier later : List (Usize × PendingSend)} (packet : PendingSend) (j : Usize) :
    pendingAtRow j (earlier ++ later) =
      if j = i then (pendingAtRow i (earlier ++ (i, packet) :: later)).eraseIdx (pendingAtRow i earlier).length
      else pendingAtRow j (earlier ++ (i, packet) :: later) := by
  by_cases this_ : j = i
  · subst j
    simp [pendingAtRow_append, pendingAtRow_cons, List.eraseIdx_append_of_length_le]
  · simp [pendingAtRow_append, pendingAtRow_cons, this_]

/-- With that occurrence changed, the socket's queue has the packet changed. -/
theorem pendingAtRow_modified {i : Usize} {earlier later : List (Usize × PendingSend)} (packet : PendingSend)
    (f : PendingSend → PendingSend) (j : Usize) :
    pendingAtRow j (earlier ++ (i, f packet) :: later) =
      if j = i then (pendingAtRow i (earlier ++ (i, packet) :: later)).modify (pendingAtRow i earlier).length f
      else pendingAtRow j (earlier ++ (i, packet) :: later) := by
  by_cases this_ : j = i
  · subst j
    simp only [pendingAtRow_append, pendingAtRow_cons, ↓reduceIte]
    induction pendingAtRow i earlier with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  · simp [pendingAtRow_append, pendingAtRow_cons, this_]

end UdpLayerTop
